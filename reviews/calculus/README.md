# Calculus II · Editorial review of the 216-page edition

The strongest teaching sequence begins with a simple question about the nearest point on a diagonal on page 2. Pages 17–19 return to it after deriving the method. The reader can then recognize the same square-completion argument in the best predictor on page 195. This should be the pattern throughout the book. Begin each chapter with a problem, develop the missing tools and close by solving a variation with a different hypothesis.

## Scope of the review

The physical PDF pages in this review refer to [the submitted edition at 3423ef3](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%202/Calculus_II_Lean4.pdf). The 216 entries include four opening pages, fifteen chapter openers, 194 mathematical items, two exercise indexes and a verification page. The 194 items comprise 61 theorems, 32 lemmas, 28 examples and 73 exercises. All 194 printed declaration labels match the corresponding entries in the recovered source inventory, in order. Ten source locations in the original inventory start at a supporting definition before the theorem. A link labeled “theorem” should land on the declaration itself.

The original [Verso module](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/MathBooks/Calculus.lean) contains 17 theorem declarations, several proving rational illustrations. The separate historical Course.lean source contains the 194 named results described on page 216. These are different bodies of work. The original PDF records Lean 4.28.0, while the repository at the reviewed commit pins 4.36.0. Matching names, comparing mathematical statements and compiling a particular version answer three different questions. This review covers the first two. Build reports for a revised edition should identify the exact sources checked.

## What to fix first

1. **Make the prerequisites visible.** Pages 5–12 use ideas from elimination, dimension and basis theory before establishing them. Add a short foundation on vector spaces, finite linear combinations, exchange and basis extension. Before p. 36, derive the determinant rules from a signed permutation sum. Before p. 74, supply the finite-dimensional compactness result or identify it explicitly as an assumption and give the missing maximizer calculation.
2. **State the scope of each formal claim on its own page.** On p. 72 the conclusion concerns eigenvalues, while the title suggests the entire spectrum. On p. 102 the geometric bound need not decay when the allowed ratio is at least one. On pp. 110, 142 and 143 the formal statements give coordinate derivatives. Linking these to a total differential needs a further argument. On p. 162 assume differentiability of the graph before identifying its tangent plane.
3. **Teach the transition from geometry to integration.** Pages 135–137, 141, 153, 155 and 160–169 often begin the formal calculation after selecting a path, tangent frame, density or normal. Show those choices in a drawing and label the exact expression that Lean receives. Page 152 concerns two orders of slicing on a rectangle, p. 167 a disk with prescribed integrands and p. 169 a vertical field in a box. A proof of a general integral theorem would require separate declarations and supporting theory.
4. **Separate probability models.** Finite additivity on a power set, convergence of a series of masses and an interval probability obtained from a density require distinct assumptions. State the transition on pp. 170, 182 and 185. On p. 184, for instance, stopping at the first two equal consecutive tosses gives the two third-toss endings HTT and THH. The displayed theorem checks the resulting polynomial bounds. It does not construct the experiment.
5. **Protect practice time.** The original two-page concordance links to 64 selected exercises. Add the other nine to a complete learning index and offer a choice of prompt, hint and solution for all 73. Keep original item numbers stable in links. Preserve the clickable contents and chapter return links already present. Place compact definitions and diagrams in unused space, reserving extra pages for arguments such as the spectral theorem that need a full derivation.

## Suggested acceptance checks

A reader should be able to reconstruct the proof from previously introduced material, identify each additional assumption and explain the purpose of each example before opening a Lean file. For each numbered item, compare the domains, quantifiers, supplied data, conclusion and equality cases with its formal type. Where geometry is reduced to an integral or an inequality to a polynomial, show who proves the reduction. Reserve a full-verification claim for the precise collection of results covered by a reproducible build and axiom audit.

The page entries distinguish optional teaching improvements from necessary mathematical corrections. Suggested cuts remove repetition or relocate prerequisites and provenance. Retain all attributions required for adapted material and library reuse.

## Page register

The page numbers below refer to the [original PDF](https://github.com/AItoBit/math-books/blob/3423ef3c82db3797e6fd0526381cb4e44d1a6f6c/Year%201/Semester%202/Calculus_II_Lean4.pdf). These are recommendations for the reviewed edition. A separate [verification index](https://aitobit.github.io/math-books/verification/Calculus/) covers the replacement.

### Page 1 · Cover and course promise

- **Add.** Give the course name, year, prerequisites and edition identifier so the reader can match the PDF with its source files.
- **Remove or move.** Move the long source description into a bibliographic note with the adaptation credits.
- **Revise.** Make Calculus II the main title. Use the existing subject title as the subtitle and describe the role of Lean precisely.

### Page 2 · Reading the diagonal example

- **Add.** Show how 17 − 10t + 2t² becomes 2(t − 5/2)² + 9/2. Ask where the extra square vanishes.
- **Remove or move.** Move the section numbering conventions beside the exercise concordance.
- **Revise.** Distinguish squared distance 9/2 from distance 3/√2. Keep the link to attainment on p. 19 and add the verification scope on p. 216.

### Page 3 · Contents and study paths

- **Add.** Offer a short route from projection through matrices to multivariable derivatives, and a second route through integration and probability. Mark the required bridge sections.
- **Remove or move.** Move the notation guide above Part 1 in the contents to match physical order.
- **Revise.** Make the final references navigable by mathematical subject as well as by external exercise number. Label the verification page with the edition it covers.

### Page 4 · First Lean declaration

- **Add.** Annotate a complete small example such as scalarZero on p. 6. Identify binders, type classes, proposition, proof term and the direction of each implication.
- **Remove or move.** Move tactic names used only later to a searchable glossary.
- **Revise.** Replace the bare Course.lean reference with the actual source location, imports, version and a tested command. Explain why a rational example does not settle a real theorem.

### Page 5 · Vector spaces and projection

- **Add.** State the scalar and vector operations, their laws and the meaning of a finite linear combination. Define the line ℝu and what the right-angle marker means.
- **Remove or move.** Move the technical definition of a basis next to span if the diagram otherwise interrupts the first example.
- **Revise.** Let the picture pose the chapter question. Introduce a competitor tu and preview the extra distance term proved on p. 18.

### Page 6 · 1.01 • Scalar cancellation

- **Add.** Derive 0x = (0 + 0)x = 0x + 0x, cancel once, and repeat for a0. This supplies both easy cases.
- **Remove or move.** Trim the reading note that repeats the direction of the implication.
- **Revise.** Label the two directions explicitly. In the converse split on a = 0 before introducing the reciprocal and explain why the scalar field matters.

### Page 7 · 1.02 • Equal evaluations

- **Add.** Define (f + g)(s) and (af)(s) once. Include an example such as t(t − 1) on the real line.
- **Remove or move.** Move the explanation of the Lean witness below the mathematical closure argument as an optional note.
- **Revise.** Say that 0 and 1 designate points which may coincide. In that case the subspace is the full function space, as allowed by the Lean assumptions.

### Page 8 · 1.03 • Odd functions

- **Add.** Start with t³ and contrast it with t². Substituting t = 0 shows every odd real function vanishes there.
- **Remove or move.** Cut the repeated description of the ambient function space once p. 7 has established its operations.
- **Revise.** Write out the reflected sum as (f + g)(−t) = −f(t) − g(t) = −(f + g)(t), keeping the quantified input visible.

### Page 9 · 1.04 • Span of a singleton

- **Add.** Define span as the intersection of all subspaces containing a given set. Give u = 0 as the degenerate example.
- **Remove or move.** Remove the unconditional suggestion in the title that the result is always a line.
- **Revise.** Name the set of multiples M. Prove span {u} ⊆ M by minimality and M ⊆ span {u} by closure under scalars.

### Page 10 · 1.05 • Testing independence

- **Add.** Display the two evaluations as a diagonal two-equation system in a and b. Ask why evaluating only at zero would leave a free parameter.
- **Remove or move.** Move the explanation of instantiating the universal hypothesis to the margin.
- **Revise.** Clearly distinguish two evaluations sufficing to force zero coefficients from two evaluations proving a function identity. Retain the real domain in the source linked to this example.

### Page 11 · 1.06 • Dimension bound

- **Add.** Supply the exchange argument. Insert independent vectors into a spanning list one at a time, replacing an old vector whose coefficient is nonzero.
- **Remove or move.** Remove the unproved pivot-counting shortcut if elimination has not yet been developed.
- **Revise.** Explain why each step must involve an old vector by independence. This proves the bound and supplies the basis-extension argument needed on p. 23.

### Page 12 · 1.07 • Basis coordinates

- **Add.** Take b₁ = (1,1), b₂ = (0,1) and x = (2,5). Then x = 2b₁ + 3b₂ although its usual coordinates are (2,5).
- **Remove or move.** Move the observation about vanishing coefficients into the example.
- **Revise.** Show how subtracting two expansions produces the zero relation with coefficients cᵢ − dᵢ. Connect each cᵢ to the corresponding entry of b.repr.

### Page 13 · 1.08 • Union of planes

- **Add.** Draw two intersecting planes, indicate the shared diagonal line and put one witness on each plane away from the intersection.
- **Remove or move.** Cut the closing qualification about inclusive disjunction once the set is written as a union.
- **Revise.** Use the sum (2,1,1) to test both defining equations separately. As a follow-up, explain why replacing “or” by “and” gives a subspace.

### Page 14 · 1.09 • Pythagoras

- **Add.** Define symmetry, bilinearity, positive definiteness, orthogonality and the induced norm. Start with the dot product on the plane.
- **Remove or move.** Move the reference to spaces of functions to a later worked example with a specified inner product.
- **Revise.** Display all four terms of the expansion. Underline the two terms killed by the hypothesis and point to their combined coefficient in norm_add_sq_real.

### Page 15 · 1.10 • Finite Parseval identity

- **Add.** Define an orthonormal basis by the conditions on pairs of basis vectors. Set x = y to recover the familiar sum of squared coordinates.
- **Remove or move.** Remove any ambiguity about infinite sums by including “finite” in the heading.
- **Revise.** Start from the reconstruction formula on p. 12. Show explicitly that taking the inner product with eᵢ leaves just cᵢ, then substitute this value.

### Page 16 · 1.11 • Parallelogram law

- **Add.** Sketch the diagonals x + y and x − y. Explain that in the complex case the two cross terms sum to twice a real part.
- **Remove or move.** Move the RCLike type-class explanation into a notation note near the first use of complex scalars.
- **Revise.** Print the two norm expansions one above the other, aligning opposite signs. This makes the cancellation visible without assuming a complex inner product is symmetric.

### Page 17 · 1.12 • Orthogonal residual

- **Add.** Derive c by imposing ⟨x − cu,u⟩ = 0. For x = (4,1), u = (1,1), the residual is (3/2,−3/2).
- **Remove or move.** Move normalization to a separate closing remark so it cannot be confused with forming the residual.
- **Revise.** Justify division by ⟨u,u⟩ = ‖u‖² > 0. State precisely when the residual vanishes before suggesting the next Gram–Schmidt step.

### Page 18 · 1.13 • Best approximation

- **Add.** Give the exact error difference (c − t)²‖u‖². Derive uniqueness from u ≠ 0 and include an equality criterion in the formal statement if claimed.
- **Remove or move.** Remove the phrase “exceeds” where the two squared distances may be equal.
- **Revise.** Cross-reference 1.12 for orthogonality and 1.09 for Pythagoras. Identify the present Lean conclusion as a non-strict inequality for every t.

### Page 19 · 1.14 • Projection onto the diagonal

- **Add.** Mark (4,1), its foot and the residual on the opening figure. Compute the distance as well as its square.
- **Remove or move.** Replace the repeated reader-guide calculation with a comparison of the geometric and algebraic methods.
- **Revise.** Explain how the conjunction supplies a lower bound and an exact equality criterion. Substitute t = 5/2 to prove the minimum actually occurs.

### Page 20 · Linear maps and matrices

- **Add.** Define injective, surjective and bijective, and distinguish range from codomain. Label the domain plane and target line in the figure.
- **Remove or move.** Move the rank-counting claim after the reader sees the fibres of the projection.
- **Revise.** Use the equation T(x,y) = x to ask why all sets of inputs with one fixed image are translates of the kernel. Return to this question on p. 33.

### Page 21 · 2.01 • Linear combinations

- **Add.** Show T(ax + by) = T(ax) + T(by) = aT(x) + bT(y). State what changes when the real scalars are replaced by an arbitrary field.
- **Remove or move.** Move the general spanning-family claim into a short corollary.
- **Revise.** Supply the finite-sum induction, beginning with T(0) = 0. Distinguish determination on a spanning family from assigning arbitrary values to dependent vectors.

### Page 22 · 2.02 • Equal images

- **Add.** Demonstrate the criterion on the chapter projection. Points (a,s) and (a,t) have difference (0,s − t) in the kernel.
- **Remove or move.** Cut the second definition of the kernel if it remains on the opener.
- **Revise.** Write the equivalences in a single chain from equal images through zero difference to kernel membership. Then specialize y = 0 to prepare the injectivity criterion.

### Page 23 · 2.03 • Rank and nullity

- **Add.** Prove that a basis of the kernel can be extended by adjoining vectors outside its span until the dimension bound stops the process.
- **Remove or move.** Move the discussion of inferred finite dimensionality beside the first conjunct in Lean.
- **Revise.** Label the extended basis u₁,…,uₖ,v₁,…,vᵣ. Show precisely why the T(vᵢ) span and why a dependence would violate uniqueness of coordinates.

### Page 24 · 2.04 • Computing nullity

- **Add.** Exhibit the projection from seven coordinates onto the first four and list the three remaining coordinate vectors as a basis of its kernel.
- **Remove or move.** Remove the unexplained quotient-space reference. Rank–nullity alone justifies the subtraction.
- **Revise.** Contrast the same projection followed by inclusion into a larger target. The rank remains four and the nullity remains three, illustrating the role of the domain.

### Page 25 · 2.05 • Squaring coordinates

- **Add.** Ask the reader to predict whether passing the zero-vector test suffices. Squaring passes it but fails doubling.
- **Remove or move.** Move the sentence about the formal proof next to the code.
- **Revise.** Put T(e₁ + e₁) = (4,0) alongside T(e₁) + T(e₁) = (2,0). Explain why a single failed universal condition settles the question.

### Page 26 · 2.06 • Fixed coordinate

- **Add.** Write the rule as a projection followed by translation by (0,1). Define an affine map and identify the translation as the obstruction.
- **Remove or move.** Cut the final comparison of how many images a test needs.
- **Revise.** Use this exercise before coordinate squaring to introduce the simplest necessary test. Then contrast the two examples to show why the zero test cannot prove linearity.

### Page 27 · 2.07 • Left inverse

- **Add.** Give the inclusion x ↦ (x,0) and projection (x,y) ↦ x. Compute both compositions to show why their order matters.
- **Remove or move.** Move the comment on nonlinear applications to the end of the example.
- **Revise.** Define injectivity as the implication from equal images to equal inputs. Match the universal recovery hypothesis to the two substitutions at x and y.

### Page 28 · 2.08 • Finite-dimensional endomorphisms

- **Add.** Give the shift p(t) ↦ tp(t) on real polynomials. It is injective but misses the constant 1, showing where finite dimension matters.
- **Remove or move.** Move the proof about proper subspaces to the basis-extension discussion on p. 23.
- **Revise.** Name both directions in the heading. Write the chain from zero kernel through full rank to range equal to the whole space.

### Page 29 · 2.09 • Dropping a coordinate

- **Add.** Describe the kernel as the third coordinate axis and the image as the horizontal plane. Check 1 + 2 = 3.
- **Remove or move.** Shorten the contradiction after the two distinct witnesses are visible.
- **Revise.** Distinguish the non-injectivity claim checked in Lean from the optional rank calculation. Use this example to return to the geometry of the chapter opener.

### Page 30 · 2.10 • Cumulative sums

- **Add.** Display the inverse S(u,v,w) = (u,v − u,w − v) and one explicit round trip such as (1,2,3) ↦ (1,3,6).
- **Remove or move.** Move the coordinate-solving explanation before any assertion of bijectivity.
- **Revise.** Interpret the Lean equivalence in both directions. The forward implication forces a unique candidate and the reverse proves that it works for every target.

### Page 31 · 2.11 • Iterating a map

- **Add.** Compute T²(i) = 3i and T²(j) = 3j. Linearity now predicts the second answer before any arithmetic with the given input.
- **Remove or move.** Move the larger-space observation after the independent check.
- **Revise.** State that T² denotes composition. Restrict the identity T² = 3I to the span of i and j, since values on other vectors are unspecified.

### Page 32 · 2.12 • Matrix multiplication

- **Add.** Define matrix entries by the images of basis vectors. Include the dimensions of x, Bx and A(Bx) and one rectangular example.
- **Remove or move.** Move the observation about empty index sets into an edge-case note.
- **Revise.** Display the two nested finite sums before and after the interchange. Highlight the sum over j giving (AB)ᵢₖ and explain why B acts first.

### Page 33 · 2.13 • Fibres of a linear map

- **Add.** Define the translate p + ker T as a set. Show how two different particular solutions determine the same translate.
- **Remove or move.** Remove the repeated definition of the equal-image criterion by citing 2.02.
- **Revise.** State the alternative for b outside the range, where no particular solution exists. Use p as the base point in the chapter diagram and identify the free displacement.

### Page 34 · 2.14 • A free parameter

- **Add.** Rewrite the answer as (−3,0,7) + t(2,1,−3). Verify directly that the second vector solves both homogeneous equations.
- **Remove or move.** Move the general sentence about restrictions after the substitution check.
- **Revise.** Identify the particular solution and kernel direction from 2.13. Explain why different values of t produce distinct points by inspecting their second coordinates.

### Page 35 · Determinants and systems

- **Add.** Define determinant by the signed permutation sum. Explain sign via inversion parity and compute ad − bc for two rows.
- **Remove or move.** Move the geometric analogy after the definition so the argument also makes sense over other fields.
- **Revise.** Use the shear drawing to predict 3.02, and distinguish signed area from its absolute value before introducing row operations.

### Page 36 · 3.01 • Repeated rows

- **Add.** Write the pairing as σ ↦ σ ∘ (i j). Applying it twice recovers σ and distinct columns prevent a fixed point.
- **Remove or move.** Remove any implication that opposite signs have to be distinct field elements.
- **Revise.** Spell out characteristic two. The two products then have equal signs, yet their sum is zero because 1 + 1 = 0.

### Page 37 · 3.02 • Row replacement

- **Add.** Show the determinant expansion as the original determinant plus c times a repeated-row determinant. Contrast i = j, which scales that row by 1 + c.
- **Remove or move.** Move the two-dimensional shear illustration alongside this formula.
- **Revise.** State the index restriction before the operation. Link to the general result over a field, clearly marking any two-by-two rational illustration as a special case.

### Page 38 · 3.03 • Vandermonde determinant

- **Add.** Display the original three rows and the reduced two-by-two determinant. Check the sign using nodes 0,1,2, which yield 2.
- **Remove or move.** Move the interpolation connection to a forward link to 15.03.
- **Revise.** Derive expansion along the first column by isolating permutations fixing the first index. Factor differences by polynomial identities without cancelling a possibly zero factor.

### Page 39 · 3.04 • Product law

- **Add.** Write row i of AB as the sum of Aᵢⱼ times row j of B. Give the two surviving choices when the size is two.
- **Remove or move.** Trim the compressed last sentence about summing signed products.
- **Revise.** Identify a choice of one row per index with a function. Repeated values give zero by 3.01. The injective choices are permutations, whose signs supply exactly det A.

### Page 40 · 3.05 • Reciprocal determinant

- **Add.** Apply the result to diagonal entries 2 and 3. The reciprocal product is 1/6 and can be checked directly.
- **Remove or move.** Remove the repeated assertion that computing BA is unnecessary once the proof displays its sole use of AB.
- **Revise.** Derive det A ≠ 0 from the impossibility of 0 = 1 before division. Distinguish an assumed inverse relation from constructing an inverse.

### Page 41 · 3.06 • Upper block triangles

- **Add.** Draw an m by m block and an n by n block with rectangular off-diagonal entries. Shade the forbidden lower-left choices.
- **Remove or move.** Move the formal index-type explanation beside Matrix.fromBlocks.
- **Revise.** Count the n lower rows and n available right-hand columns. Explain the sign factorization by observing that every selected upper column precedes every selected lower column.

### Page 42 · 3.07 • Failure of additivity

- **Add.** Expand the determinant of two summed rows to exhibit both mixed terms. Check the one-by-one case separately.
- **Remove or move.** Remove any suggestion that one counterexample rules out equality for every pair.
- **Revise.** Identify the universal claim being refuted. Explain why the two-by-two witness over the reals suffices and how rowwise linearity survives the counterexample.

### Page 43 · 3.08 • Determinant of a square

- **Add.** Extend the argument to det(Cⁿ) = det(C)ⁿ by induction, including n = 0. Mark the extension as a follow-up.
- **Remove or move.** Cut any temptation to expand the square entry by entry by introducing C immediately.
- **Revise.** Use separate parentheses for the matrix power and scalar power. Contrast this use of multiplicativity with the failed additive identity on the preceding page.

### Page 44 · 3.09 • Noncommuting matrices

- **Add.** Display the two matrix units explicitly and calculate AB = diag(1,0) and BA = diag(0,1).
- **Remove or move.** Move the description of their entries into the display, avoiding a switch between one-based and zero-based indices.
- **Revise.** Show the correct mixed term AB + BA first. Then compare its determinant with that of 2AB to locate the failed replacement.

### Page 45 · 3.10 • Missing cross terms

- **Add.** Put the matrices 4I₂ and 2I₂ alongside their determinants 16 and 4. Ask how the answer changes in size one.
- **Remove or move.** Cut the repeated construction of the identity matrices by referencing the witness on p. 42.
- **Revise.** Distinguish two mistakes. Commutation permits combining the mixed products into 2AB, whereas dropping that term requires a further justification.

### Page 46 · 3.11 • Three diagonal blocks

- **Add.** Display diag(A,B,C) with rectangular zero blocks. Give an example with diagonal block sizes one, two and one.
- **Remove or move.** Move the nested Lean constructors below the diagram as its direct translation.
- **Revise.** Mark the two applications of 3.06 with brackets around the first pair and then the whole matrix. This makes the product order and dimensions easy to follow.

### Page 47 · 3.12 • Transpose

- **Add.** Define the transpose entrywise. Reindex one three-cycle in full to show why the inverse permutation appears.
- **Remove or move.** Move the concluding reference to column operations into a corollary if those operations are used later.
- **Revise.** Justify sign preservation from sign(σ)sign(σ⁻¹) = 1. Deduce the column form of the repeated-row lemma for use in Cramer’s rule.

### Page 48 · 3.13 • Adjugate identity

- **Add.** Define a minor and its signed cofactor. Derive expansion along a row by grouping permutations by the chosen column.
- **Remove or move.** Move the two-by-two example before the general entry calculation to explain the transpose.
- **Revise.** Print (A adj A)ᵢⱼ as a sum. Separate i = j from i ≠ j and explain why deleting row j leaves its cofactors unchanged after replacement.

### Page 49 · 3.14 • Cramer numerators

- **Add.** For rows (a,b),(c,d) and target (u,v), display the numerator vector (du − bv,av − cu).
- **Remove or move.** Move the warning about division next to the statement so the singular case is visibly included.
- **Revise.** Use a fresh symbol for the target in the example. Identify the i-th component of adj(A) times the target using the column version of cofactor expansion.

### Page 50 · 3.15 • Cramer uniqueness

- **Add.** Prove uniqueness by replacing column i by Ax. Multilinearity kills all but the i-th summand, giving dᵢ = xᵢ det A.
- **Remove or move.** Remove the compressed appeal to dependence forcing zero determinant unless it has been proved separately.
- **Revise.** Separate the two directions of the equivalence. Use 3.14 to construct the candidate solution and the column expansion to force all its coordinates.

### Page 51 · Eigenvalues and similarity

- **Add.** Define eigenspace, similarity and diagonalization. Explain how the columns of a change-of-basis matrix encode the new basis.
- **Remove or move.** Move the monic-polynomial convention to the point where it becomes a test for eigenvalues, retaining a short preview.
- **Revise.** Label the two diagonal directions by explicit nonzero vectors. Ask why the origin belongs to both eigenspaces but cannot be an eigenvector.

### Page 52 · 4.01 • Unique eigenvalue

- **Add.** State the scalar cancellation lemma over an arbitrary field and note that its inverse-scalar proof on p. 6 still applies.
- **Remove or move.** Move the reminder excluding zero into the definition, then use zero as a counterexample to uniqueness.
- **Revise.** Display (a − b)v = av − bv = Tv − Tv = 0. Identify the nonzero-vector hypothesis inside both Lean eigenvector assumptions.

### Page 53 · 4.02 • Coordinate swap

- **Add.** Write the two families as s(1,1) and s(1,−1), with s ≠ 0. Mark them on the diagram on p. 51.
- **Remove or move.** Remove implicit division by x by making the preliminary nonzero argument explicit.
- **Revise.** Check the converse for each family by substitution. Make the formal equivalence over the reals distinct from a one-way implication over rational coordinates.

### Page 54 · 4.03 • Distinct eigenvalues

- **Add.** Write the minimal relation using a finite support F. After applying T − bI, the coefficient at a becomes (a − b)cₐ.
- **Remove or move.** Move the discussion of arbitrary sets after the finite relation is displayed.
- **Revise.** Explain why the transformed relation remains nontrivial. At least one index other than b survives, and its coefficient is a product of nonzero field elements.

### Page 55 · 4.04 • Scaling an operator

- **Add.** Illustrate with the swap map multiplied by −2. The two original directions acquire eigenvalues −2 and 2.
- **Remove or move.** Cut any suggestion that the zero vector could serve as a witness when c = 0.
- **Revise.** Unpack the existential content of “eigenvalue” before taking v. The hypothesis already supplies the nonzero vector needed even when the scaled operator vanishes.

### Page 56 · 4.05 • A common eigenvector

- **Add.** Give a pair sharing e₁, for example the matrices with rows (1,0),(0,0) and (1,1),(0,1). Compute their distinct products.
- **Remove or move.** Move the comment on commutation after this concrete check.
- **Revise.** Label the scalars attached to S and T and explicitly keep v ≠ 0 when ca + db vanishes. This clarifies why an eigenvector survives cancellation.

### Page 57 · 4.06 • Powers of an operator

- **Add.** Use the swap map to illustrate even and odd powers on the reversing direction. Include the identity power separately.
- **Remove or move.** Move the Lean shorthand h.pow_apply into an optional explanation of library reuse.
- **Revise.** Say that n is a natural number, and define the zeroth power as the multiplicative identity even for a = 0. Mark exactly where linearity enters the induction.

### Page 58 · 4.07 • Signed square root

- **Add.** Motivate w by factoring T² − a²I = (T + aI)(T − aI). Show why the second factor need not kill the chosen vector.
- **Remove or move.** Cut any implication that the original eigenvector must serve for both alternatives.
- **Revise.** Use the swap map and v = (1,0) as a check. Its square fixes v although v itself is not a swap eigenvector.

### Page 59 · 4.08 • Characteristic roots

- **Add.** Prove the missing implication. Independent columns form a basis, yielding an inverse whose determinant product is one. Hence zero determinant forces dependence.
- **Remove or move.** Remove the unexplained opening equivalence between a zero determinant and dependent columns.
- **Revise.** Apply the criterion to aI − A and identify the nonzero coefficient column. State that roots are sought in the given scalar field.

### Page 60 · 4.09 • Monic characteristic polynomial

- **Add.** Define degree, leading coefficient and monic. Compute det(tI − A) for a diagonal example, then explain the empty product convention.
- **Remove or move.** Move the zero-size case to a small boundary note after the main argument.
- **Revise.** Distinguish formal polynomials from their values, especially over finite fields. Specify why any moved index in a permutation prevents a degree-n term.

### Page 61 · 4.10 • Trace in dimension two

- **Add.** Use the coordinate swap to obtain t² − 1 and recover both eigenvalues from p. 53.
- **Remove or move.** Move the definition of trace before its first appearance in the question.
- **Revise.** Align the determinant expansion with the polynomial coefficients. Explain that Polynomial.C embeds a scalar as a constant polynomial and X denotes the indeterminate.

### Page 62 · 4.11 • The next coefficient

- **Add.** Show the n = 1 case directly and contrast the empty matrix, where n − 1 is not a valid exponent in ordinary notation.
- **Remove or move.** Move the explanation of the Lean Nonempty instance to the boundary note.
- **Revise.** Explain why moving just one index violates bijectivity. Then display the sum of the n ways of choosing one diagonal constant in the identity term.

### Page 63 · 4.12 • Cyclic trace

- **Add.** Revisit the matrices of 3.09. AB and BA differ while each has trace one, a direct check on the proof.
- **Remove or move.** Cut the general warning about unequal products after the concrete example has established it.
- **Revise.** Align the two double sums and explicitly name scalar commutativity. Deduce tr(ABC) = tr(CAB) by grouping, without implying arbitrary reordering.

### Page 64 · 4.13 • Similarity invariance

- **Add.** Show QP = I from PQ = I by applying 2.08 to Q. Introduce the change-of-coordinates interpretation of QAP.
- **Remove or move.** Move the alternative library route into the Lean annotation.
- **Revise.** Work over the polynomial ring with constant matrices P and Q. Prove the determinant identity there so the argument establishes polynomial equality even over finite fields.

### Page 65 · 4.14 • Diagonal form

- **Add.** Use a matrix with a repeated diagonal value and contrast the two-by-two Jordan block, whose repeated root has only one eigenvector direction.
- **Remove or move.** Move the repeated-root observation next to the example.
- **Revise.** Define diagonalizability through an eigenbasis and show how AP = P diag(dᵢ) arises. Explicitly avoid claiming that a split characteristic polynomial suffices for diagonalization.

### Page 66 · Symmetry and quadratic forms

- **Add.** Introduce the symmetric matrix for 3x² + 4xy + 3y² and explain why both off-diagonal entries are 2.
- **Remove or move.** Move the principal-axis claim after the definition of positive definiteness.
- **Revise.** Label the ellipse as a level set and its axes by eigenvectors. Introduce the complex inner-product convention before switching scalar fields.

### Page 67 · 5.01 • Rayleigh quotient

- **Add.** Evaluate the quotient at an eigenvector and at the vector (1,1) of diag(1,3), where it gives 2.
- **Remove or move.** Cut the repeated assurance that a complete eigenbasis is unnecessary.
- **Revise.** Explain why the quotient recovers an eigenvalue under the eigenvector hypothesis. Justify division using the squared norm.

### Page 68 · 5.02 • Scalar symmetry

- **Add.** Give the counterexample of multiplication by i on the complex line. At x = y = 1 the inner products are −i and i.
- **Remove or move.** Move the symmetry identity into the chapter glossary.
- **Revise.** Present the real calculation as one chain and identify which scalar would be conjugated in the complex analogue.

### Page 69 · 5.03 • Hermitian combinations

- **Add.** State conjugate linearity in the first variable as a formula. Show how each real coefficient embeds in the complex numbers.
- **Remove or move.** Remove “Take the case V = E”, since V has no independent meaning here.
- **Revise.** Specify that S and T are complex-linear endomorphisms on E. Mark the step using conjugation invariance of the coefficients.

### Page 70 · 5.04 • Products and order

- **Add.** Use a coordinate projection and the swap matrix as Hermitian factors whose product fails symmetry. Test on the coordinate vectors.
- **Remove or move.** Delete the unexplained reference to V = E.
- **Revise.** Define ST as composition with T applied first. Show the reversal from ST to TS explicitly and mark the use of commutation.

### Page 71 · 5.05 • A real quadratic value

- **Add.** Write z = ⟨Tx,x⟩ = a + ib. The Hermitian identity implies a + ib = a − ib, so 2b = 0.
- **Remove or move.** Move the conjugation explanation beside the equality it justifies.
- **Revise.** Connect the conclusion to the Lean projection .im and show why real need not mean positive, using T = −I.

### Page 72 · 5.06 • Real eigenvalues

- **Add.** Write the conclusion in words alongside the overline. Include the equivalent condition Im z = 0 so readers can recognize the small conjugation bar.
- **Remove or move.** Replace the broad spectrum heading, which suggests a claim about all spectral values in infinite dimensions.
- **Revise.** Call the result “Real eigenvalues of a Hermitian map”. The formal hypothesis supplies an eigenvector and cancellation uses its positive squared norm.

### Page 73 · 5.07 • Orthogonal eigenspaces

- **Add.** Give the diagonals of the swap as a worked example. Their spanning vectors have dot product 1 − 1 = 0.
- **Remove or move.** Cut the repeated symmetry reminder after the substitution.
- **Revise.** Present this as a theorem on vectors in distinct eigenspaces. Zero is permitted because the proof divides by a − b and never by a vector norm.

### Page 74 · 5.08 • Spectral theorem

- **Add.** State the compactness and extreme-value results used. Expand the normalized quadratic value with denominator 1 + t²‖v‖² to justify its derivative at zero.
- **Remove or move.** Move the library implementation note below the induction.
- **Revise.** For v perpendicular to u show ⟨Tv,u⟩ = ⟨v,Tu⟩ = 0. Check the restricted map is symmetric, the dimension drops by one and Antitone allows ties.

### Page 75 · 5.09 • Planar rotation

- **Add.** Connect c and s to cosine and sine of the same angle. Compute the determinant c² + s² to distinguish rotations from reflections.
- **Remove or move.** Move the quarter-turn remark beside c = 0, s = 1.
- **Revise.** Factor the sum as (c² + s²)(x² + y²). Identify norm preservation as the formal conclusion and orientation as an extra observation.

### Page 76 · 5.10 • Removing a cross term

- **Add.** Derive the new coordinates from the eigenvectors (1,1) and (1,−1) of the matrix with diagonal 3 and off-diagonal 2.
- **Remove or move.** Trim the mechanical expansion once the axes are identified.
- **Revise.** Show u² + v² = x² + y². This orthogonal change has determinant −1. Preserve the normalized real statement alongside any rational rescaling.

### Page 77 · 5.11 • Sharp circle bounds

- **Add.** List the extremizers explicitly. They are the two unit multiples of (1,−1) for the minimum and of (1,1) for the maximum.
- **Remove or move.** Cut the vague claim that both lines meet the circle once the points are given.
- **Revise.** Use 5.10 to predict the bounds. Retain the completed squares to prove both equality criteria without square roots.

### Page 78 · 5.12 • Eigenvalues of an isometry

- **Add.** Give the real quarter-turn as a map with no real eigenvector, illustrating why existence is absent from the conclusion.
- **Remove or move.** Move the matrix calculation into an example, since the theorem concerns arbitrary real normed spaces.
- **Revise.** Use one symbol T throughout. Show ‖x‖ = ‖Tx‖ = ∣a∣‖x‖, then identify the nonzero factor being cancelled.

### Page 79 · Linear differential equations

- **Add.** Define a solution on an interval and an initial value problem. State the product rule, chain rule and mean value theorem in a prerequisite box.
- **Remove or move.** Move the claim about initial conditions determining solutions to the precise linear setting.
- **Revise.** Mark the initial heights and ask why multiplication by the same exponential removes time dependence.

### Page 80 · 6.01 • Exponential mode

- **Add.** Differentiate the inner function s ↦ as at t and display the chain-rule product before commuting the factors. Check a = 0.
- **Remove or move.** Trim the final sentence on preferred factor order.
- **Revise.** Distinguish t from the bound variable s. Read HasDerivAt as asserting existence together with the value of the derivative.

### Page 81 · 6.02 • Integrating factor

- **Add.** Derive the factor from m′ = −am and set m = exp(−A). Give A(s) = as for constant a.
- **Remove or move.** Move any interval-wide integration formula to a corollary with continuity hypotheses.
- **Revise.** Distinguish pointwise derivative data from an equation on an interval. Highlight the product and chain rules as part of the full formal result.

### Page 82 · 6.03 • Zero derivative

- **Add.** Write f(t) − f(0) = t f′(ξ) for ξ between the endpoints. State the continuity and differentiability assumptions.
- **Remove or move.** Shorten the endpoint-ordering discussion after the signed formula.
- **Revise.** Explain why an interval matters by considering different constants on the two components of the punctured real line.

### Page 83 · 6.04 • Proportional growth

- **Add.** Verify separately that every function Ce^(at) solves the equation using 6.01. This supplies existence for the classification.
- **Remove or move.** Remove the impression that the formal implication alone proves both directions.
- **Revise.** Cite 6.02 and 6.03 at their uses. Preserve the zero solution by multiplying by the exponential instead of dividing by y.

### Page 84 · 6.05 • Doubling twice

- **Add.** Give a table for times 0,1,2 with values Y,2Y,4Y. Include net increases measured from the initial value.
- **Remove or move.** Cut the redundant restatement of the time origin.
- **Revise.** Explain that inferring exp(a) = 2 would require Y ≠ 0, whereas the requested conclusions still hold when Y = 0.

### Page 85 · 6.06 • Forced solutions

- **Add.** Name w = y − z and write w′ = ay + f − (az + f) = aw. Apply the previous growth result.
- **Remove or move.** Move the equal-initial-value case into a uniqueness corollary.
- **Revise.** Emphasize that two solutions are assumed. Existence for a given forcing remains a separate question, even though no continuity of f is needed for this conditional statement.

### Page 86 · 6.07 • Forced initial value

- **Add.** Show the derivative 3e^(3t) − 2e^(2t) and subtract 3y to recover e^(2t). Then evaluate y at zero.
- **Remove or move.** Move uniqueness after the existence check as a separate paragraph.
- **Revise.** Explain why adding any multiple of e^(3t) preserves the equation. Let the initial condition determine the coefficient and connect pointwise coincidence to function equality.

### Page 87 · 6.08 • Resonance

- **Add.** Compare forcing e^(bt) for b ≠ a, with particular solution e^(bt)/(b − a), to the special case b = a.
- **Remove or move.** Cut any suggestion that choosing t as a factor is an unmotivated guess.
- **Revise.** Set y = u exp(at) and deduce u′ = 1. The initial data give u(0) = 0. Lean verifies this candidate.

### Page 88 · 6.09 • Characteristic equation

- **Add.** State explicitly that u is twice differentiable and derive both derivatives before using the total derivative operator. Check the polynomial r² − 3r + 2.
- **Remove or move.** Move the general discussion of solving second-order equations after the exponential test.
- **Revise.** Separate necessity by evaluating at zero from sufficiency by substitution. Explain why this identifies only exponential solutions.

### Page 89 · 6.10 • Wronskian

- **Add.** Assume αu + βv = 0 identically and differentiate. The resulting two equations have determinant W(t), so both coefficients vanish.
- **Remove or move.** Move independence into a corollary after the nonvanishing calculation.
- **Revise.** Title the formal result “Nonvanishing Wronskian of two exponential modes”. It proves a determinant statement, with functional independence supplied by the extra argument.

### Page 90 · 6.11 • Product substitution

- **Add.** Write w = v′ and obtain uw′ + (2u′ + pu)w = 0. Dividing through requires an interval on which u stays nonzero.
- **Remove or move.** Move the list of scalar variables into a notation table.
- **Revise.** Mark the Lean result as the algebraic simplification of supplied data. Give the twice-differentiable function version separately and justify both uses of the product rule.

### Page 91 · 6.12 • Legendre polynomial

- **Add.** Insert at² + bt + c. The coefficients give b = 0 and a = −3c, then normalization fixes c = −1/2.
- **Remove or move.** Move the observation about the endpoints beside the original differential equation.
- **Revise.** Separate discovery from verification. Retain the derivative computation and specify that Lean checks this polynomial and its normalization, without asserting general uniqueness.

### Page 92 · Linear systems and iteration

- **Add.** Define a metric, Cauchy sequence, completeness and contraction. Compute the iterates 0,1,3/2,7/4 on the diagram.
- **Remove or move.** Move the fixed-point vocabulary beside 7.10 if the opener becomes crowded.
- **Revise.** Explain the connection through X(t) = X(0) + ∫₀ᵗ AX(s) ds for matrices, identifying it as motivation.

### Page 93 · 7.01 • Time change

- **Add.** Define o(∣h∣) by a vanishing norm quotient and O(∣h∣) by a uniform bound. Take g(t) = t² at zero as a check.
- **Remove or move.** Move the vector chain rule citation beside the formal line that uses it.
- **Revise.** Control the composed remainder by ε∣k∣ ≤ εC∣h∣, including k = 0. Avoid division when the time parameter is stationary.

### Page 94 · 7.02 • Constant vector curves

- **Add.** State the vector mean value inequality, including endpoint continuity. Explain why scalar mean value equality cannot simply be used for vectors.
- **Remove or move.** Move the equal-point case to the first line.
- **Revise.** Explain why each segment between interior points stays inside the interval. Identify connectedness as the feature used by the formal proof.

### Page 95 · 7.03 • Entrywise sum

- **Add.** Prove nonnegativity and definiteness by noting that a finite sum of nonnegative entries vanishes only when every entry vanishes. Give a two-by-two example.
- **Remove or move.** Remove the phrase “In this real case of the exercise”.
- **Revise.** Specify which norm axioms entryNorm actually checks. Distinguish the entrywise sum from the induced matrix one-norm, which takes a maximum of column sums.

### Page 96 · 7.04 • Superposition

- **Add.** Give A(x,y) = (y,0) and combine two solutions of the following example. Check the initial values also combine linearly.
- **Remove or move.** Cut the repeated description of w by writing its definition in one display.
- **Revise.** Separate the pointwise derivative result from the interval corollary. Stress that c is constant and the same linear map occurs in both equations.

### Page 97 · 7.05 • Shear trajectory

- **Add.** Draw the trajectory through (a,b), with velocity (b,0), and show the stationary case b = 0.
- **Remove or move.** Move the verification at time zero before the derivative calculation.
- **Revise.** Write the matrix with first row (0,1) and second row zero. Show its square vanishes, setting up the general flow construction on p. 99.

### Page 98 · 7.06 • Cayley–Hamilton

- **Add.** Define evaluation of a scalar polynomial at a matrix, including the constant times I. Demonstrate A² − tr(A)A + det(A)I = 0 in size two.
- **Remove or move.** Move the zero-size case to a boundary note.
- **Revise.** Explain why left evaluation is linear and need not preserve products of matrix polynomials. Expand the cancellation for each coefficient before identifying the scalar polynomial evaluation.

### Page 99 · 7.07 • Square-zero flow

- **Add.** Explain how the ansatz v + tw forces w = Av at time zero. Matching the linear coefficient requires A²v = 0.
- **Remove or move.** Move the flow label after the initial value and differential equation have both been checked.
- **Revise.** Link to the concrete shear on p. 97. The theorem constructs a solution, leaving uniqueness as a separate assertion.

### Page 100 · 7.08 • Flow composition

- **Add.** Write F₀ = I and specialize t to −s to recover the inverse. Compute the example with initial point (1,2) and times 1 and 2.
- **Remove or move.** Move the inverse claim into a corollary to the composition identity.
- **Revise.** Identify the vanishing term stA²v. Keep the general real-space theorem distinct from the original companion’s rational shear example.

### Page 101 · 7.09 • Exponential input

- **Add.** Interpret (aI − A)B = C as a linear system. For A = aI, distinguish C = 0 from C ≠ 0.
- **Remove or move.** Move the remark about resonance beside this solvability example.
- **Revise.** Clarify that the equivalence tests a proposed B. Failure of this ansatz does not preclude a solution, as p. 87 demonstrates.

### Page 102 · 7.10 • Successive-step bound

- **Add.** Compare q = 1 for a translation and q = 2 for doubling. Neither hypothesis alone guarantees shrinking successive gaps.
- **Remove or move.** Remove “decay” from the heading unless 0 ≤ q < 1 is imposed.
- **Revise.** Call the result “A geometric bound on successive steps”. Define F^[n] as iteration, state x₀ = x, and reserve the limiting conclusion for contractions.

### Page 103 · 7.11 • Uniqueness of a fixed point

- **Add.** Use F(x) = x/2 on (0,1) to show a strict contraction can lack a fixed point. Its missing candidate is zero.
- **Remove or move.** Move the completeness caveat alongside this example.
- **Revise.** State the conventional contraction assumption first, then explain that Lean uses only q < 1 because positivity of 1 − q suffices for uniqueness.

### Page 104 · 7.12 • Contraction theorem

- **Add.** Insert the sum of successive distances from k = n to m − 1 and bound it by d(x,Fx)qⁿ/(1 − q). Define the Cauchy criterion explicitly.
- **Remove or move.** Move the invocation of uniqueness to the last line after proving the limit is fixed.
- **Revise.** Distinguish uniqueness of sequence limits, which yields F(u) = u, from uniqueness of the fixed point, which follows from 7.11.

### Page 105 · Multivariable derivatives

- **Add.** Define open balls, continuity, bounded linear maps and the limit of the remainder divided by increment length. Introduce directional derivatives for arbitrary velocities.
- **Remove or move.** Move the Euclidean gradient interpretation after the general definition.
- **Revise.** Label the level set, base point and tangent direction. State the nonzero-gradient condition for a regular level curve and distinguish it from the velocity identity.

### Page 106 · 8.01 • Open unions

- **Add.** Give the metric definition of an open set. Illustrate (−2,1) ∪ (0,3) with a point belonging to both intervals.
- **Remove or move.** Remove the impression that a single radius must work throughout the union.
- **Revise.** Order the choices carefully. Fix the point, select one index, then choose its radius. Explain the vacuous case using the membership rule for an empty union.

### Page 107 · 8.02 • Finite intersections

- **Add.** Show that the intersection of (−1/n,1/n) over all positive n equals {0}, which contains no open ball about zero.
- **Remove or move.** Move the empty-family convention before the minimum-radius argument.
- **Revise.** Write δ as the minimum of the selected radii and prove the ball of radius δ lies in every set. This isolates the need for finiteness.

### Page 108 · 8.03 • Continuity of a quartic

- **Add.** Prove continuity of the projections from the coordinate bound by the distance between points. Give the continuity rules for sums and products.
- **Remove or move.** Cut the repeated statement about the domain after explicitly identifying it as the entire plane.
- **Revise.** Group the polynomial into the same subexpressions as the Lean proof. Explain why continuity remains valid at the origin without dividing by any coordinate.

### Page 109 · 8.04 • Derivative along a line

- **Add.** Write the difference quotient as ay + bx + tab for nonzero t and take the limit. Test the direction (0,0).
- **Remove or move.** Move the product-rule alternative below the elementary calculation.
- **Revise.** Distinguish a derivative with respect to the path parameter from the rate per unit distance. Doubling a nonzero direction doubles the parameter derivative.

### Page 110 · 8.05 • Gradient components

- **Add.** Show that the linear response to (h,k,l) is 2xh − 2yk + 4zl. Bound the exact quadratic remainder h² − k² + 2l².
- **Remove or move.** Move the repeated descriptions of holding variables fixed into one opening sentence.
- **Revise.** Label the Lean conclusion as three one-variable derivative statements. Supply the separate argument identifying the total derivative with the dot product against the gradient.

### Page 111 · 8.06 • Product remainder

- **Add.** Display the two inequalities −(h² + k²) ≤ 2hk ≤ h² + k². Give h = k to show the constant is sharp.
- **Remove or move.** Move the interpretation in terms of increment length next to the derivative proof on p. 112.
- **Revise.** Explain how the absolute-value bound follows from the pair and distinguish this uniform estimate from a calculation in a single direction.

### Page 112 · 8.07 • Total derivative

- **Add.** Divide the remainder bound by r = √(h² + k²) for r > 0. The quotient is at most r/2 and tends to zero.
- **Remove or move.** Move the product-rule citation after this direct verification to avoid relying on an unstated theorem.
- **Revise.** Explain that Lean’s product type uses the maximum norm. With m = max(∣h∣,∣k∣), the error is bounded by m² as well.

### Page 113 · 8.08 • All directions

- **Add.** Give the counterexample f(x,y) = x³/(x² + y²) off zero with f(0,0) = 0. The directional responses exist but fail additivity.
- **Remove or move.** Move the zero-direction case before dividing by a norm.
- **Revise.** Compare responses on the two coordinate vectors and their sum. State clearly why existence of every directional derivative alone cannot reverse the theorem.

### Page 114 · 8.09 • Constant product

- **Add.** Show the path (exp s,c exp(−s)) and its velocity at zero. Verify the velocity has zero dot product with (c,1).
- **Remove or move.** Move the tangent-line claim after the extra condition that the gradient is nonzero.
- **Revise.** Explain what happens at the origin when c = 0. The level set crosses itself and the derivative identity alone imposes no restriction there.

### Page 115 · 8.10 • Level-set tangency

- **Add.** Write the derivative as D(f ∘ γ)(t) = L(γ′(t)). Define ker L and connect it to the earlier kernel criterion.
- **Remove or move.** Move the chain rule on p. 117 before this application or give an explicit forward reference.
- **Revise.** Distinguish the assumed globally constant composition from the local condition that would suffice. Limit the gradient interpretation to inner product coordinates.

### Page 116 · 8.11 • Differentiability implies continuity

- **Add.** Define the operator norm and conclude ‖f(x+h) − f(x)‖ ≤ (‖L‖ + 1)‖h‖ for sufficiently small h.
- **Remove or move.** Cut the repeated verbal descriptions of both limits once the combined bound is shown.
- **Revise.** Choose δ as the smaller of the remainder radius and ε/(‖L‖ + 1). State the resulting pointwise continuity claim explicitly.

### Page 117 · 8.12 • Chain rule

- **Add.** Name the errors r and s. The composite error is Br(h) + s(Ah + r(h)), with the first term bounded by ‖B‖‖r(h)‖.
- **Remove or move.** Remove the compressed substitution step that hides the second estimate.
- **Revise.** Use ‖k‖ ≤ (‖A‖ + 1)‖h‖ for small h, including k = 0. Explain why the typed composition B.comp A fixes the order.

### Page 118 · Waves and optimization

- **Add.** Define a classical solution of a partial differential equation and a feasible set. Give the phase along a moving line as the link between topics.
- **Remove or move.** Move the basic partial derivative definition back to the first coordinate derivatives on p. 110.
- **Revise.** Mark the two times and the sign of c on the graphic. Explain how restricting to a curve can test a proposed extremum.

### Page 119 · 9.01 • Affine profile

- **Add.** Show one numerical case with a negative slope and give a = 0 separately. Define the phase variable ξ = at + b.
- **Remove or move.** Trim the sentence about commuting scalar factors once the product is displayed.
- **Revise.** Connect this lemma to the time-change rule of 7.01 by identifying the inner map and the point where the outer derivative is required.

### Page 120 · 9.02 • Transport equation

- **Add.** Compute u(x + ch,t + h) = u(x,t) directly. Contrast this phase identity for arbitrary profiles with the derivative equation requiring differentiability.
- **Remove or move.** Move the geometrical observation beside the chapter figure.
- **Revise.** Place the two slice derivatives on separate lines, labeling the fixed variable. Show that the full theorem concerns a pointwise partial differential equation.

### Page 121 · 9.03 • Product invariant

- **Add.** Mention that x² samples only nonnegative arguments. Give a second differentiable extension by adding s² for s < 0 and zero elsewhere.
- **Remove or move.** Move any uniqueness implication out of the problem, which asks for one solution.
- **Revise.** Separate the universal differential identity from the existence of a differentiable profile with prescribed diagonal data, matching the two Lean conjuncts.

### Page 122 · 9.04 • Traveling wave

- **Add.** Display uₜₜ = (−c)²g″(x − ct) and uₓₓ = g″(x − ct). Check c = 0 and a sinusoidal profile.
- **Remove or move.** Trim the repeated explanation of the first derivatives by citing 9.02.
- **Revise.** State that the assumptions give differentiability of g and g′ everywhere. Avoid presenting a single traveling profile as a classification of all wave solutions.

### Page 123 · 9.05 • Circle slope

- **Add.** Use the upper semicircle at (3/5,4/5) to compute the slope −3/4. Contrast a point with zero ordinate.
- **Remove or move.** Move the explanation of the neighborhood quantifier next to its first occurrence.
- **Revise.** State that a differentiable local graph is assumed. The calculation determines its slope and does not prove that the local graph exists.

### Page 124 · 9.06 • Saddle point

- **Add.** Compute the two zero partial derivatives at the origin and use f(0,0) = 0 as the comparison value.
- **Remove or move.** Move the observation that the origin is stationary before the diagonal tests.
- **Revise.** Explain how the scalar witness s yields both points. For a Euclidean ball of radius r, their length r/√2 also lies strictly inside.

### Page 125 · 9.07 • Positive quadratic form

- **Add.** Associate the form with the symmetric matrix whose rows are (a,b),(b,c). Give ac = b² as a boundary case where a nonzero vector can yield zero.
- **Remove or move.** Remove any suggestion that this is already a general second derivative test.
- **Revise.** Display the completed square after multiplication by a and explain why positivity transfers back. A Taylor remainder would be needed for general functions.

### Page 126 · 9.08 • A global minimum

- **Add.** Define stationary point and strict global minimum. Identify the function as the squared distance to (0,1).
- **Remove or move.** Cut the duplicate coordinate description once the gradient is displayed.
- **Revise.** Separate the derivative test identifying candidates from the square argument proving global minimality. Compare with the stationary saddle on p. 124.

### Page 127 · 9.09 • A constrained maximum

- **Add.** Parametrize the line by (t,1 − t) and complete the square to obtain 1/4 − (t − 1/2)².
- **Remove or move.** Move the witness for unboundedness to a separate second part.
- **Revise.** Name the three formal conclusions of an upper bound, attainment and failure of every lower bound. The uniqueness of the maximizing pair follows separately from the square.

### Page 128 · 9.10 • Tilted ellipse

- **Add.** Show that the constraint matrix has eigenvalues 8 and 2 along the two diagonals. Draw the four extremizing points.
- **Remove or move.** Move the distance conclusion after the bounds and witnesses for squared distance.
- **Revise.** Explain why taking square roots preserves the order on nonnegative numbers. The formal theorem bounds and attains squared radii, while the actual distances use this extra fact.

### Page 129 · 9.11 • Compact extrema

- **Add.** Define compactness by finite subcovers and supply the image-compactness proof by pulling back a cover. Explain boundedness and closedness of compact subsets of the real line.
- **Remove or move.** Remove the unexplained jump from a closed image to its endpoint membership.
- **Revise.** Use points within 1/n of the supremum and pass to their limit. Include the open interval (0,1) as a counterexample without compactness.

### Page 130 · 9.12 • Uniform continuity

- **Add.** Write the quantifiers for ordinary and uniform continuity side by side. Give f(x) = x² on a closed bounded interval as a check.
- **Remove or move.** Move the empty-set case before choosing the finite nonempty family of balls.
- **Revise.** If x belongs to the half-ball at aᵢ, show d(y,aᵢ) ≤ d(y,x) + d(x,aᵢ) < rᵢ. Then apply the two ε/2 estimates.

### Page 131 · Work and potentials

- **Add.** Define a piecewise smooth path, its orientation and the integral of a field along it. State the one-variable fundamental theorem with its hypotheses.
- **Remove or move.** Move the assertion about equal work after defining a potential.
- **Revise.** Use arrows on both paths from A to B. Explain that the return leg reverses one arrow, producing a closed loop whose work is the difference of the two totals.

### Page 132 · 10.01 • Reverse traversal

- **Add.** Write the substitution with both endpoint changes and the derivative −1. Check w(t) = 1 to fix the sign.
- **Remove or move.** Move the derivation of the reversed velocity into a preliminary path calculation.
- **Revise.** Separate the integrable physical interpretation from the Lean identity, which holds for totalized interval integrals even without a proof of integrability.

### Page 133 · 10.02 • Joining arcs

- **Add.** Give the example a = 0, b = 3, c = 1 and show explicitly how the interval from 1 to 3 cancels.
- **Remove or move.** Move the remark about a common endpoint to the ordinary ordered case.
- **Revise.** Distinguish integration of one density over adjacent intervals from concatenation of two differently parametrized curves. Explain how a piecewise density represents the latter.

### Page 134 · 10.03 • Power integrals

- **Add.** Derive the single power formula by differentiating its primitive, including k = 0. Check the exponents 0,1,2 needed on the next page.
- **Remove or move.** Trim the repeated mention of continuity once all three powers are covered.
- **Revise.** Explain the transition from natural exponents to real denominators and why k + 1 cannot vanish.

### Page 135 · 10.04 • Conservative segment

- **Add.** Show the dot product before collection. Verify that the gradient of x²y + yz has all three specified components and that its endpoint values are 40 and 0.
- **Remove or move.** Move the potential shortcut after direct integration.
- **Revise.** Separate the geometric setup from the integral checked by segmentOne. Cross-reference the endpoint formula on p. 139 to justify the independent calculation.

### Page 136 · 10.05 • Straight segment

- **Add.** Tabulate each force component beside its corresponding velocity. Show t + 4t + 16t² − 8t = 16t² − 3t.
- **Remove or move.** Move the comparison with the curved path to the following page after both answers are available.
- **Revise.** Specify 0 ≤ t ≤ 1 and verify the endpoints. State that Lean evaluates the scalar integral after substitution.

### Page 137 · 10.06 • Curved path

- **Add.** Compute the circulation along the straight path and back along the curve as 23/6 − 5/2 = 4/3.
- **Remove or move.** Cut the repeated verbal description of the endpoints once both parametrizations have been checked.
- **Revise.** Explain why these are genuinely different curves, then use 10.01 and 10.09 to rule out a potential. Mark this inference separately from the checked integral.

### Page 138 · 10.07 • Constant force

- **Add.** Give L(x,y) = 2x − y as a concrete force and evaluate it on a displacement. Introduce the unordered closed interval uIcc.
- **Remove or move.** Move the definition of continuous linear functional before applying the chain rule.
- **Revise.** Display the two steps from the integral to L(r(b)) − L(r(a)) and then to L(r(b) − r(a)). Specify the integrability hypothesis used by the fundamental theorem.

### Page 139 · 10.08 • Endpoint formula

- **Add.** Define an exact differential and show how D(r(t))[v(t)] becomes a dot product in Euclidean coordinates.
- **Remove or move.** Replace “closed path interval” with “closed parameter interval” so the endpoints of the curve need not agree.
- **Revise.** Map each Lean hypothesis to the chain rule or the fundamental theorem. Distinguish the analytic proof from the finite telescoping illustration in the original companion.

### Page 140 · 10.09 • Closed-path work

- **Add.** Give a self-intersecting closed path as a check and explain how splitting a piecewise smooth path produces cancelling endpoint values.
- **Remove or move.** Remove repeated endpoint notation after substituting r(b) = r(a).
- **Revise.** Explain that zero circulation here requires a single potential along the curve. A nonzero value on one closed loop rules it out, preparing the puncture example.

### Page 141 · 10.10 • Punctured plane

- **Add.** State the domain explicitly as the plane without the origin and draw the counterclockwise circle with one tangent arrow.
- **Remove or move.** Move the global nonexistence conclusion after an explanation of how the endpoint argument applies along this curve.
- **Revise.** Distinguish the checked integral and its positivity from deriving the pullback and excluding a potential. Show the denominator equals one along the entire loop.

### Page 142 · 10.11 • Radial potential

- **Add.** Explain why the integration constant can depend on y. The complete candidate is (x² + y²)/2 plus a constant.
- **Remove or move.** Move the two component checks next to their matching Lean conjuncts.
- **Revise.** Supply the total derivative as the functional (h,k) ↦ xh + yk. The extra remainder (h² + k²)/2 proves differentiability beyond the two partial checks.

### Page 143 · 10.12 • Polynomial potential

- **Add.** Show why integrating x³ in y first saves a step. Differentiate the resulting candidate in x to determine C′(x) = 0.
- **Remove or move.** Move the observation about axes into a domain note.
- **Revise.** Explain that polynomial differentiability makes the partials the gradient components. Use 10.08 to predict work from (0,0) to (1,2) as 2, separately from the formal partial checks.

### Page 144 · Multiple integrals

- **Add.** Define an iterated integral and state a precise Fubini theorem for continuous functions on compact rectangles. Introduce the Jacobian matrix before its determinant.
- **Remove or move.** Move the general change-of-variables claim after stating its regularity and injectivity conditions.
- **Revise.** Write both orders for the triangle in the picture. Label the horizontal slice x from y to 1 and the vertical slice y from zero to x.

### Page 145 · 11.01 • Constant rectangle

- **Add.** Compute the mass for k = 2 on [1,3] × [0,4], giving 16. Include one collapsed interval.
- **Remove or move.** Move the geometric interpretation after the two integrations.
- **Revise.** Explain that the mathematical area formula uses ordered endpoints, whereas the Lean expression permits reversed limits and then represents an oriented integral.

### Page 146 · 11.02 • Separable functions

- **Add.** State the continuous-rectangle Fubini result locally. Show the inner integral as f(x) multiplied by a number independent of x.
- **Remove or move.** Replace the unexplained external theorem pointer with the local statement and proof or a clear prerequisite.
- **Revise.** Differentiate the formal identity for totalized repeated integrals from existence of a two-dimensional integral. The displayed Lean type assumes no continuity.

### Page 147 · 11.03 • Square moments

- **Add.** Check (m,n) = (0,0) for area and (1,0) for a first moment. Derive the general value by 11.02 and the one-dimensional power rule.
- **Remove or move.** Trim the repeated positivity explanation after introducing natural exponents.
- **Revise.** Show the two factors before combining their denominators. Explain the casts in the Lean expression and use the result to predict the next integral.

### Page 148 · 11.04 • Symmetric integrand

- **Add.** Compute the moments with indices (2,1) and (1,2) from the previous result. Each contributes 1/6 by symmetry.
- **Remove or move.** Move direct integration to a second verification after the short moment argument.
- **Revise.** Justify splitting the integral by continuity and show why the symmetry survives swapping x and y on this particular domain.

### Page 149 · 11.05 • Shifted sine

- **Add.** Give the changed limits x and x + π/2 and evaluate the primitive −cos s. As a check, separate the sine addition formula into two products.
- **Remove or move.** Cut the vague sign check once a quantitative bound is available.
- **Revise.** Compare the result 2 with the area π²/4, using 0 ≤ sin(x + y) ≤ 1 throughout the square.

### Page 150 · 11.06 • Triangular area

- **Add.** Draw the triangle with vertices (0,0),(h,0),(h,h). Integrate horizontal lengths h − y to check the answer independently.
- **Remove or move.** Move the base-times-height calculation to a final check.
- **Revise.** Keep h ≥ 0 attached to the geometric region. The formal oriented integral formula holds also for negative h, where this region description no longer applies.

### Page 151 · 11.07 • First moment

- **Add.** Define moment about an axis and centroid as moment divided by total mass. Use horizontal slices to compute the same integral from y(1 − y).
- **Remove or move.** Move the centroid calculation into a clearly labeled consequence.
- **Revise.** Distinguish the formal value 1/6 from the derived centroid coordinate 1/3 and explain why the distance weight is y for the horizontal axis.

### Page 152 · 11.08 • Green on a rectangle

- **Add.** Draw the four oriented edges and match each sign to an endpoint difference. State why continuity permits splitting the two outer integrals into four edge integrals.
- **Remove or move.** Remove any suggestion that the code verifies arbitrary planar regions or exchanges the integration order.
- **Revise.** Identify the Lean hypotheses as slice derivatives and inner integrability. Its conclusion retains two outer integrals of differences, a narrower statement than a general boundary theorem.

### Page 153 · 11.09 • Polar determinant

- **Add.** Display the full Jacobian with radial and angular columns. Sketch the collapsed angular direction at radius zero.
- **Remove or move.** Move the discussion of the absolute determinant after computing the signed value.
- **Revise.** State that Lean simplifies the given trigonometric expression. Derivation of the columns and the area change theorem remain separate. Use the absolute value for unrestricted signed radii.

### Page 154 · 11.10 • Scaling a rectangle

- **Add.** Write each substitution with its new endpoints, first y = kv and then x = hu. Verify the constant-density case against 11.01.
- **Remove or move.** Move the determinant interpretation to the conclusion.
- **Revise.** Explain that positivity enters the formal substitution proof while continuity belongs to the ordinary integral interpretation. Avoid implying that axis scaling establishes the general Jacobian rule.

### Page 155 · 11.11 • Disk area

- **Add.** State why the polar parametrization covers the disk once apart from the seam and origin of zero area. Give the R = 0 case separately.
- **Remove or move.** Move the Jacobian justification before the radial integral, citing 11.09.
- **Revise.** Label polarArea as evaluation after substitution. A change-of-variables theorem is still needed to identify the resulting integral with the area of a disk.

### Page 156 · 11.12 • Ordered solid

- **Add.** Sketch a cross-section at fixed x. The triangle has area x²/2 by 11.06, and integrating these areas yields h³/6.
- **Remove or move.** Move the six-orderings observation into a second solution.
- **Revise.** Explain that coordinate ties occur on planes of zero volume. Keep h ≥ 0 for geometry, since the formal iterated identity also permits a negative upper bound.

### Page 157 · Surface area and flux

- **Add.** Define a regular parametrized patch by a nonzero cross product. Distinguish the unit normal from the area vector and specify the parameter domain.
- **Remove or move.** Replace “reversing the parameters” with a precise description of swapping their order.
- **Revise.** Explain why reversing both directions preserves orientation. Label the small rectangle by its side increments and identify the area scale on the tangent parallelogram.

### Page 158 · 12.01 • Normal vector

- **Add.** Print all three components of u × v before using cyclic notation. Write out one dot product to show the three cancelling pairs.
- **Remove or move.** Move the formal coordinate definitions into a shared chapter notation panel.
- **Revise.** Discuss parallel vectors. Orthogonality of the zero product holds algebraically, while a normal direction requires the extra regularity condition.

### Page 159 · 12.02 • Gram determinant

- **Add.** Display the two-by-two matrix of dot products. Group one representative pair of indices into a square before summing the other two.
- **Remove or move.** Cut the repeated definition of squared norm once ip is identified as the Euclidean dot product.
- **Revise.** Explain why ip u u supplies the intended squared Euclidean length on a tuple. Relate zero area to dependent tangent vectors.

### Page 160 · 12.03 • Parabolic patch

- **Add.** Display the derivatives of the three coordinate functions and evaluate the area scale at v = 0, where it equals 2.
- **Remove or move.** Move the remark about the formal inputs into a scope note next to the code.
- **Revise.** Use 12.02 as a check. The tangent vectors have zero dot product and squared lengths 2 and 2 + 64v², giving 4 + 128v².

### Page 161 · 12.04 • Cylinder

- **Add.** Prove the converse parametrization for a ≠ 0 by taking the unit circle coordinates y/a and z/a. Describe the degenerate axis at a = 0.
- **Remove or move.** Move the outward orientation discussion after the nonzero-radius condition.
- **Revise.** Identify the geometric radius as ∣a∣. Lean verifies the coordinate identity and the supplied cross product, leaving full coverage and regularity to the text.

### Page 162 · 12.05 • Graph area

- **Add.** Assume f differentiable near the point and derive its tangent vectors from r(x,y) = (x,y,f(x,y)). Give the normalized upward normal as a separate formula.
- **Remove or move.** Cut any suggestion that two existing partial derivatives alone guarantee a tangent plane.
- **Revise.** Make clear that graphNormal checks the algebra in p and q. Differentiability provides the missing geometric link.

### Page 163 · 12.06 • Sloping roof

- **Add.** Check the area independently using the edge vectors (3,0,6) and (0,2,4). Their cross product has length 18.
- **Remove or move.** Move the projected-area interpretation alongside a sketch of the roof and base.
- **Revise.** Label the formal step as integration of the supplied constant factor. The calculation of both slopes and construction of the area vector occur in the prose.

### Page 164 · 12.07 • Tangent coordinates

- **Add.** Show the determinant-zero case by taking equal rows in the coefficient matrix. The transformed tangent vectors then fail to span the plane.
- **Remove or move.** Move the orientation consequence after assuming the original cross product is nonzero.
- **Revise.** Derive the scalar area multiplier as ∣ad − bc∣ from the signed vector equation. Explain why a swap changes orientation but preserves scalar area.

### Page 165 · 12.08 • Projected flux

- **Add.** Draw the projected triangle with vertices (0,0),(1,0),(0,1). Obtain (1,1,1) by substituting the two slopes into 12.05.
- **Remove or move.** Cut the repeated phrase about the resulting integral.
- **Revise.** Explain why the area vector already includes the area scale, so normalizing it would change the integral. The Lean proof starts after the projection and orientation choices.

### Page 166 · 12.09 • Oblique flux

- **Add.** Derive u = (x + y)/2 and v = (x − y)/2. These inverse formulas justify coverage and uniqueness of the parametrization.
- **Remove or move.** Move the orientation correction beside the negative Jacobian determinant −2.
- **Revise.** Show why the upward vector doubles while the parameter triangle has half the projected area. Compare with 12.08 and distinguish the geometric setup from the integral verification.

### Page 167 · 12.10 • Stokes on a disk

- **Add.** Define curl before using it. Show that the upward normal gives the counterclockwise orientation when seen from above and derive the circular velocity.
- **Remove or move.** Move the general Stokes statement into a separate clearly scoped note.
- **Revise.** Mark diskStokes as equality of two already reduced parameter integrals. The value 2πR² and the restriction R > 0 have different roles in the geometric explanation.

### Page 168 · 12.11 • Rigid rotation

- **Add.** Display the three component formulas for curl in order and match them with the six one-variable derivatives in Lean.
- **Remove or move.** Replace the terse second and third subtractions with the relevant differentiated components.
- **Revise.** Set A = (0,0,1) to recover the field on the disk of 12.10. This exercise supplies the curl calculation used there and could precede it.

### Page 169 · 12.12 • Vertical box flux

- **Add.** Define divergence and give ordered endpoints for the box. Draw the outward top and bottom normals and explain why the four side contributions vanish.
- **Remove or move.** Move the geometry of the six faces ahead of the vertical integration.
- **Revise.** State that Lean assumes vertical derivatives and slice integrability. It proves an iterated integral of the top-minus-bottom difference for this vertical field, leaving the general divergence theorem outside scope.

### Page 170 · Events and probability

- **Add.** Define the sample space, full power set and a normalized finitely additive law. Give a finite model with unequal outcome weights.
- **Remove or move.** Move the discussion of countable sums to a transition before 13.12.
- **Revise.** Label all four disjoint regions of the two-event diagram. Explain why a proof of convergence for assigned masses is separate from countable additivity of a general law.

### Page 171 · 13.01 • Disjoint pieces

- **Add.** Show the two decompositions with separate colorings of the same diagram. Define disjointness by empty intersection and set difference by membership.
- **Remove or move.** Replace “partition” with “disjoint decomposition” if empty pieces are allowed.
- **Revise.** Identify the two union equalities and two disjointness claims in the four-part formal statement. Check the boundary cases A = B and B empty.

### Page 172 · 13.02 • Empty event

- **Add.** Use the normalization axiom to show a sample space carrying such a law cannot be empty. Explain the fields of the Lean structure.
- **Remove or move.** Move unnecessary assumptions out of the proof of zero mass while retaining them in the law definition.
- **Revise.** Write the cancellation P(∅) + P(∅) = P(∅) explicitly and identify finite additivity as the only axiom used.

### Page 173 · 13.03 • Difference of events

- **Add.** Take a six-sided die with A the even faces and B the faces above three. Compute P(A ∖ B) = 1/2 − 1/3 = 1/6.
- **Remove or move.** Cut the vague reference to the first exercise and name 13.01.
- **Revise.** Explain why simply subtracting P(B) fails when B contains outcomes outside A. Give the special case B ⊆ A.

### Page 174 · 13.04 • Inclusion–exclusion

- **Add.** Show the substitution P(A ∪ B) = P(A ∖ B) + P(B) = P(A) − P(A ∩ B) + P(B).
- **Remove or move.** Move the outcome-by-outcome explanation after the proof from additivity.
- **Revise.** Clarify that counting indicators is an intuition. The formal theorem applies to every specified finitely additive law, including nonuniform weights.

### Page 175 · 13.05 • Monotonicity

- **Add.** Give a two-outcome law with weights 1 and 0, and compare the weight-one singleton with the whole space.
- **Remove or move.** Move the equality caveat alongside this example.
- **Revise.** State the exact equality criterion P(B ∖ A) = 0. Deduce the useful bound P(A) ≤ 1 by applying the theorem to the full space.

### Page 176 · 13.06 • Bounds for a union

- **Add.** Add the corresponding bound using B and combine them to obtain max(P(A),P(B)) ≤ P(A ∪ B) ≤ min(1,P(A) + P(B)).
- **Remove or move.** Move the verbal explanation of dropping the overlap beside the final inequality.
- **Revise.** Name the hypotheses separately for each comparison. Explain that equality in the last step requires zero overlap mass and permits a nonempty overlap.

### Page 177 · 13.07 • Six event probabilities

- **Add.** Display the four disjoint region masses c, a − c, b − c and 1 − a − b + c. Derive their nonnegativity constraints.
- **Remove or move.** Replace the dense list of six answers with a table matching the requested order.
- **Revise.** Show both De Morgan transformations explicitly, especially why Aᶜ ∪ B is the complement of A ∩ Bᶜ.

### Page 178 · 13.08 • Survey overlap

- **Add.** Use a two-by-two count table with 200 in both, 200 only in A, 100 only in B and 500 in neither.
- **Remove or move.** Move the conversion to fractions after the count table has been checked against the sample size.
- **Revise.** Explain the uniform selection assumption. Lean begins from three supplied probabilities and verifies their consequences without constructing the survey.

### Page 179 · 13.09 • Conditioning orders

- **Add.** Reuse the survey to compute the two conditional probabilities 2/3 and 1/2. Multiplying by the appropriate marginal recovers 1/5 in both cases.
- **Remove or move.** Move the warning about total division beside the first denominator.
- **Revise.** Explain why nonzero is equivalent to positive for these event masses. The recovery equations apply in both directions although conditional probabilities typically differ.

### Page 180 · 13.10 • Bayes’ rule

- **Add.** Label the prior, likelihood, evidence and posterior using the survey. Check that (2/5)(1/2)/(3/10) = 2/3.
- **Remove or move.** Cut the abstract rescaling sentence if the numerical example already gives the interpretation.
- **Revise.** Derive Bayes’ rule directly from the two equal expressions in 13.09 and identify where positivity permits division by the evidence.

### Page 181 · 13.11 • Complement independence

- **Add.** Define independence before the exercise. Contrast two disjoint positive-mass events with independent events by testing the product formula.
- **Remove or move.** Move the endpoint-probability observation after the factorization.
- **Revise.** Show the complement identity using 13.07. As an extension, apply the same result with the event names exchanged to derive independence of both complements.

### Page 182 · 13.12 • First success

- **Add.** Derive the product mass from independence and show the partial sum through index N is 1 − (1 − p)^(N+1). Include p = 1.
- **Remove or move.** Move the geometric series formula after the finite calculation.
- **Revise.** Explain that Lean proves convergence and normalization of the specified sequence. Constructing independent trials and assigning these event probabilities are additional modeling steps.

### Page 183 · 13.13 • Two terminal families

- **Add.** Label the outcomes by a stage and a family. Factor q²pⁿ as q times the first-success mass with parameter q, then do the symmetric calculation.
- **Remove or move.** Cut the repeated geometric-series explanation by citing 13.12.
- **Revise.** Explain why termwise addition preserves the sum using convergence of each series. The model assigns masses directly and requires no hidden stopping rule.

### Page 184 · 13.14 • Third toss

- **Add.** Specify a stopping rule, for instance the first equal consecutive pair. The third-toss stopping strings HTT and THH give the two displayed terms under independence.
- **Remove or move.** Remove the unexplained probability interpretation if no rule is supplied.
- **Revise.** State that the Lean theorem checks bounds and explicit attaining values for a polynomial. Deriving its probabilistic meaning and uniqueness of the maximum requires the extra argument.

### Page 185 · Distributions and variability

- **Add.** Separate the finite law model, countable weighted sums and continuous densities. Define expectation and variance by explicit finite sums before computing them.
- **Remove or move.** Move the shaded-density example next to the definition of a density if the opener lacks room.
- **Revise.** Explain that interval probabilities obtained by integration require a model beyond finite additivity alone. Mark the support and total area on the graph.

### Page 186 · 14.01 • Interval endpoints

- **Add.** Write P(a < X ≤ b) = F(b) − F(a). Give an atom at a as a numerical check on the lower endpoint.
- **Remove or move.** Move the explanation of disjointness next to a number line using an open and a filled circle.
- **Revise.** Match the two events to A and B in Lean. Define an atom plainly as a point carrying positive probability.

### Page 187 · 14.02 • Distribution bounds

- **Add.** Draw the step function of a two-point law. Show how a positive jump agrees with nondecreasing behavior.
- **Remove or move.** Remove any suggestion that this describes all properties of a conventional cumulative distribution function.
- **Revise.** State that finite additivity yields monotonicity and the unit bounds. Derive these from 13.05 and distinguish further assertions such as right continuity, which need stronger hypotheses.

### Page 188 · 14.03 • Increasing affine change

- **Add.** Compute a simple threshold for Y = 2X + 3 and show the corresponding event explicitly. Give the constant case u = 0 separately.
- **Remove or move.** Move the observation about jumps beside a discrete example.
- **Revise.** Explain why the inequality reverses when u is negative and why a point mass at the threshold matters. Keep the theorem restricted to positive u.

### Page 189 · 14.04 • Uniform wait

- **Add.** Verify normalization by integrating 1/30 over the full interval. Compute the chance of waiting at least ten minutes as 2/3.
- **Remove or move.** Move the endpoint check immediately after establishing the density model.
- **Revise.** Distinguish the assumed uniform interpretation from the interval integral and bounds proved in Lean. Explain why one point has probability zero for this density.

### Page 190 · 14.05 • Rising density

- **Add.** Complete the distribution by giving zero for x < 0 and one for x > 1. Read the value 1/4 at x = 1/2 from the shaded triangle.
- **Remove or move.** Move the normalization check next to the support description.
- **Revise.** State that rising concerns the integral and bounds on the support. The extension to the entire real line is a separate step.

### Page 191 · 14.06 • Fair die

- **Add.** Write the six scores and squared deviations as a small table. Show the factors 2, 4 and 6 from pairing, half-integer squares and equal weighting.
- **Remove or move.** Move the zero-based indexing explanation next to the formal definition of X.
- **Revise.** Make explicit that this uses the population variance divided by six. Recheck the result using the second-moment identity on p. 193.

### Page 192 · 14.07 • Weighted linearity

- **Add.** Use weights 2 and −1 to illustrate linearity outside probability. Give a normalized nonnegative example alongside it.
- **Remove or move.** Move probability terminology into a special-case paragraph after the algebraic claim.
- **Revise.** Define the pointwise combination (aX + bY)ᵢ and mark where finiteness permits splitting the sum. No independence of observations is required.

### Page 193 · 14.08 • Second moment

- **Add.** For the fair die compute E(X²) = 91/6 and subtract 49/4, recovering 35/12. Show explicitly where the sum of weights equals one.
- **Remove or move.** Move the signed-weight warning next to the definition of variance.
- **Revise.** Explain that the algebraic identity also holds for signed weights of total one, while a nonnegative variance requires an additional argument or nonnegative weights.

### Page 194 · 14.09 • Rescaling data

- **Add.** Work through c = −2. The weighted mean changes sign and doubles in magnitude while the quadratic expression scales by four.
- **Remove or move.** Move the c = 0 case into a boundary check.
- **Revise.** Explain why no normalization assumption appears in scaled. Contrast multiplication with translation, where unchanged deviations would require the weights to sum to one.

### Page 195 · 14.10 • Best predictor

- **Add.** Compare the identity with projection onto a line in 1.13. Identify the centered data, whose weighted sum vanishes, and the constant direction.
- **Remove or move.** Replace “exceeds” with a non-strict comparison that allows equality at the mean.
- **Revise.** Point out both uses of normalization. Separate the true finite weighted statement from the two equally weighted rational observations of the earlier companion.

### Page 196 · 14.11 • Pointwise tail bound

- **Add.** Give a numeric check at d = c, where strict comparison leaves the indicator zero. Show both cases in a two-row display.
- **Remove or move.** Replace the informal payment metaphor with “A pointwise bound for a tail indicator”.
- **Revise.** Explain the translation between w times an indicator and Lean’s conditional expression. Identify the nonnegative weight as necessary for preserving the inequality.

### Page 197 · 14.12 • Countable Chebyshev bound

- **Add.** Name the selected mass sequence and prove its summability by comparison with p. Write the summed inequality before dividing by c².
- **Remove or move.** Move the discussion of arbitrary centers after the bound for the mean.
- **Revise.** Explain why the mean hypothesis locates the center but is unused in the inequality itself. Distinguish the strict tail tested here from the common non-strict version.

### Page 198 · Interpolation and quadrature

- **Add.** Define a node, interpolant, quadrature weight, monic polynomial and signed error. State whether each error measures estimate minus truth or the reverse.
- **Remove or move.** Move the secant-error conclusion after the picture poses a prediction question.
- **Revise.** Mark the interpolation nodes and the midpoint gap numerically. Introduce degree of exactness through the moments of 1, t and t².

### Page 199 · 15.01 • Two data points

- **Add.** Derive the slope by subtracting the endpoint equations. Give u = 1, v = 3, r = 2, s = 8 as a concrete check.
- **Remove or move.** Move the descending-node observation beside the distinctness requirement.
- **Revise.** Show that v − u is nonzero before cancellation. Distinguish verification of the two values from uniqueness of the affine function, proved next.

### Page 200 · 15.02 • Unique line

- **Add.** Show the pair of endpoint equations in parallel, subtract them and factor out u − v. Use a single repeated node to illustrate the loss of uniqueness.
- **Remove or move.** Trim the repeated phrase about equal slopes after substitution.
- **Revise.** Combine 15.01 and 15.02 explicitly to conclude existence and uniqueness for arbitrary two-point data at distinct nodes.

### Page 201 · 15.03 • Three samples

- **Add.** Tabulate each prescribed value beside the trial line and the correction. At x = 2 the gap is 7 − 6 = 1.
- **Remove or move.** Move the appeal to uniqueness of the trial line directly after naming 15.02.
- **Revise.** State that every lower-degree candidate is affine. The formal result checks the three values and exclusion of all affine candidates. The displayed leading coefficient establishes degree two.

### Page 202 · 15.04 • Four samples

- **Add.** Give a factor-theorem argument or explain directly why (x − 2)(x − 3) is a useful candidate. Verify its values at all four points.
- **Remove or move.** Move the lower-degree argument after the positive construction.
- **Revise.** Explain why the Lean impossibility result needs only the first three constraints. A function fitting all four would necessarily fit this inconsistent subset.

### Page 203 · 15.05 • Invisible perturbations

- **Add.** Use the previous four nodes and B = 1 to construct a different interpolating function. Evaluate away from the nodes to witness a change.
- **Remove or move.** Move the degree caveat into a concluding comparison with 15.02.
- **Revise.** Distinguish agreement for arbitrary functions from polynomial uniqueness. Show why repeated sample nodes still kill the product but provide fewer distinct constraints.

### Page 204 · 15.06 • Secant error

- **Add.** For u = −1, v = 1 obtain L(x) = 1 and error x² − 1. Mark its sign inside and outside the interval.
- **Remove or move.** Move the interpretation of the sign after stating the error convention explicitly.
- **Revise.** Show how the difference of squares cancels the slope denominator. Link the negative interior error to the positive gap used on the following page.

### Page 205 · 15.07 • Sharp midpoint bound

- **Add.** Prove the midpoint belongs to the interval and compute the gap there. Check both endpoints, where the error is zero.
- **Remove or move.** Move the phrase about the smallest uniform constant after the attainment argument.
- **Revise.** Label E = L − x² as the reverse of the previous signed error. The formal theorem proves midpoint attainment, with uniqueness following from the completed square.

### Page 206 · 15.08 • Second differences

- **Add.** Define Δₕ before using it twice. Calculate Δₕf(x) = 2ahx + ah² + bh, then difference again to obtain 2ah².
- **Remove or move.** Move the curvature interpretation after the restriction h ≠ 0 for division by h².
- **Revise.** Explain that the identity itself includes step zero. Compare the normalized second difference with f″ for this quadratic.

### Page 207 · 15.09 • Exponential differences

- **Add.** Show the first two iterations and isolate the factor aʰ − 1. Explain how real powers use the positive base assumption.
- **Remove or move.** Move the definition of Δₕ to p. 206 and retain a short reminder here.
- **Revise.** State the induction hypothesis for every x before taking the next difference. Check n = 0 when a = 1 to clarify the zeroth-power convention.

### Page 208 · 15.10 • Best monic quadratic

- **Add.** Tabulate candidate values at −1,0,1. The proposed minimizer alternates between 1/2 and −1/2, revealing the three critical tests.
- **Remove or move.** Move the lower-bound proof into its own paragraph after establishing feasibility.
- **Revise.** Explain that a uniform bound controls absolute values everywhere. Use the center and the endpoint average to prove optimality. Treat any uniqueness claim as an extra result.

### Page 209 · 15.11 • Integral of a cubic

- **Add.** Display the four basis monomials with their oriented moments. Check u = v and the effect of exchanging the endpoints.
- **Remove or move.** Move the discussion of numerical rules after the primitive has been differentiated and verified.
- **Revise.** Explicitly allow A = 0, so the formula covers all degrees through three. Group the endpoint powers to match the Lean equality.

### Page 210 · 15.12 • Trapezoid error

- **Add.** Show the factorization after taking denominator six. On [0,1] the estimate 1/2 exceeds the integral 1/3 by 1/6.
- **Remove or move.** Move the panel-halving remark into a separate comparison between local and total errors.
- **Revise.** Explain that two half-panels each have one eighth of the original error, producing one quarter in total for this quadratic. Reversed endpoints reverse the sign.

### Page 211 · 15.13 • Simpson’s rule

- **Add.** Derive the weights by imposing exactness for 1 and t² on a symmetric interval. Odd powers cancel by symmetry.
- **Remove or move.** Move the long coefficient expansion into an alternative direct check.
- **Revise.** Explain how a linear change of variable gives the general endpoints. The arbitrary coefficients include lower-degree polynomials, so this establishes degree of exactness at least three.

### Page 212 · 15.14 • Quartic counterexample

- **Add.** List the sampled values 1,0,1 and exhibit the primitive x⁵/5. Mark the positive sign of the error on a graph.
- **Remove or move.** Cut the repeated description of the failure once the nonzero discrepancy is visible.
- **Revise.** Combine the counterexample with 15.13 to conclude degree of exactness exactly three. Explain why one failure at degree four is sufficient.

### Page 213 · 15.15 • Two-node quadrature

- **Add.** Tabulate exact and sampled moments through degree three. Add t⁴ as a challenge, obtaining 2/9 versus the exact 2/5.
- **Remove or move.** Move the root selection directly after solving 2r² = 2/3.
- **Revise.** Display r = 1/√3 unambiguously. State that the same r works for every coefficient choice. Contrast this uniform existence with choosing nodes separately for each integrand.

### Page 214 · Exercise index • Chapters 1–8

- **Add.** Add a subject keyword and practice-page link for each entry. Include exercises without an external problem number in the learning index.
- **Remove or move.** Move the external exercise numbering into a separate provenance concordance, preserving necessary acknowledgments.
- **Revise.** Order the learning index by internal item number, so 6.05 precedes 6.07. Distinguish a prompt link from a solution link to protect independent practice.

### Page 215 · Exercise index • Chapters 9–15

- **Add.** Add pointers to the chapter workshops and mark which problems use an already computed parametrization or integral. Include the remaining original exercises.
- **Remove or move.** Move source-specific locators out of the main study route into the concordance.
- **Revise.** Place 11.02 before 11.04 and 12.03 before 12.04 in reading order. Give a complete searchable exercise list and keep the return link to the contents.

### Page 216 · Verification and scope

- **Add.** Provide a pinned source link, exact build commands, versioned axiom report and per-item mapping for the 194 printed declarations. Show one full proof and one reduced integral as contrasts.
- **Remove or move.** Move the section-coverage ratio into the source concordance, away from formal completion figures.
- **Revise.** Distinguish the historical Lean 4.28.0 record from the repository’s 4.36.0 build. The original Verso module at 3423ef3 contains 17 theorem declarations and cannot by itself reproduce this page’s claim.
