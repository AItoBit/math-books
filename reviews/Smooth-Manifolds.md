# Smooth Manifolds

## Editorial review of the 41-page edition

All page numbers refer to the [original PDF at fd23d63](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%204/Semester%202/SmoothManifolds.pdf). The [matching Lean source](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/SmoothManifolds.lean) fixes the meaning of the formal statements. This review records proposed edits against that edition. Reflowing the book changes the page numbers.

The strongest sequence connects the flow in Chapter 9 to the level sets in Chapter 19. Let readers follow one orbit from a point to its velocity, through a chart and into the orbit space. Use the same example to ask what survives a change of coordinates. Keep the distinction between an explicit construction and a general existence theorem visible throughout.

Three changes deserve priority.

1. Explain which steps require earlier mathematics. The compact embedding argument needs cutoffs, the dimension estimate needs Hausdorff measure, and global continuation uses local uniqueness. Supply each fact at its first use with the hypotheses needed here.
2. Give the reader an opportunity to work. Put questions before hints, distinguish hints from solutions, then connect each solution to a named Lean result. On a continuation page, restate the goal before its listing.
3. Identify the object that Lean actually checks. A calculation in one fiber does not construct a smooth field. Descent through a quotient does not construct the comparison isomorphism. Use the smaller statement as a step toward the geometric question.

## Getting started

| Page | What to add, change or remove |
|---:|---|
| 1 | Label the parameter value at the point of contact. Derive the caption in the first lesson by writing γ(1+h) − γ(1) = h(1,2) + (0,h²). Link the velocity to Chapter 3 and the vertical gap to Chapter 5. Tell readers that the orbits of Chapter 9 open to the right, whereas this graph opens upward. |
| 2 | Keep all 22 destinations and group them into coordinates, dynamics, forms and symmetry. Add a link to the reading routes on p. 3. Mark the six workshops in Chapters 4, 9, 13, 18, 20 and 22. Distinguish the declaration list from a subject index. |
| 3 | Replace the two isolated scope commands with a miniature worked example showing how to read a type. Give the input and output types of df at x and explain what the model I contributes. Add short prerequisite checks on continuity, kernels and the derivative of a composite, with answers. Start the symmetry route with the prerequisite on smooth maps. |

## Coordinates and dynamics

| Page | What to add, change or remove |
|---:|---|
| 4 | Write the transition as b ∘ a⁻¹ on a(U ∩ V) with image b(U ∩ V). Show which source hypothesis cancels each inverse. Introduce the exercise by comparing a chart with an arbitrary map that identifies two points. Explain why the two inverse laws here do not prove smooth compatibility of an atlas. |
| 5 | Display the intermediate chart twice in the coordinate expression for g ∘ f and cancel it on the common neighborhood. Use a scalar observation such as the second coordinate of γ(t) = (t,t²). Put the model variables in a short key beside the code. Check copying the Euclidean model symbol `𝓘` from the PDF into Lean. |
| 6 | Show that a change of chart carries equivalent velocities to equivalent velocities by the ordinary chain rule. Recover the converse using the inverse transition. Replace “smaller order” alone with the estimate k = Ah + o(‖h‖), hence ‖k‖ ≤ C‖h‖ locally. Explain why k = 0 causes no division problem. Link the killed-vector exercise to projection onto the first coordinate. |
| 7 | Draw V → W → V with composite identity. Test the reverse composite on (0,1) for the horizontal inclusion and projection. Separate the global embedding argument from this linear test and move the trailing `section CompactEmbedding` to p. 8. Explain why local injectivity of differentials alone cannot distinguish distant points. |
| 8 | Bring the compact embedding argument onto this page. Define support and state the cutoff lemma for nested chart neighborhoods. Display one block (ρ, ρψ) and justify smooth extension by zero using support contained in the chart. Prove closedness by sending each compact closed subset into Hausdorff space. Replace the repeated footer with the three conclusions attached to the same map e. |
| 9 | Separate algebraic cancellation, valid for arbitrary f, from smoothness of both charts, which uses smooth f. Calculate the new height of (2,5) over y = x². Correct the forward reference to Chapter 19 by exchanging the axes. There x = (c+y²)/2 is a graph over y. The label 2x−y² is twice the horizontal residual from the zero leaf. |
| 10 | Define the n-dimensional Hausdorff covering cost before using it. Explain why a bounded derivative gives a Lipschitz bound on a convex ball and why countably many balls cover the source. Illustrate the dimension gap by dividing an interval into N pieces whose image diameters are at most L/N, giving total squared cost at most L²/N. Move the dangling `omit` to its theorem. |
| 11 | Turn the listing into three explicit conclusions. Every nonempty open ball misses at least one image point, the range has zero target-dimensional Hausdorff measure, and in Cartesian coordinates it has volume zero. Explain that a dense complement need not be open. Specify the supremum norm on functions on `Fin n` used for the volume conversion. Test the failed strict inequality with the identity map. |
| 12 | Define diffeomorphism before the theorem. Write out L(a)⁻¹ = L(a⁻¹) and both cancellation identities. For the transport exercise choose two noncommuting permutations and verify that q p⁻¹ sends p to q. Remove any temptation to cancel on the wrong side by showing what p⁻¹q does to p. |
| 13 | Print the four terms in X(Y(fg)) and align them with the four terms from Y(X(fg)). Mark the mixed products that cancel. Compute the commutator of d/dt and t·d/dt on a test function. Explain that the operator proof assumes two Leibniz laws and does not construct the smooth vector field representing an arbitrary derivation. |
| 14 | Split the theorem into two statements. For existence give the order of quantifiers explicitly, one ε > 0 for every starting point. For periodicity start with an already global curve and the regularity of its autonomous field. Explain why uniqueness glues the restarted solutions. Include a stationary solution, which has every positive period and no least positive period. |
| 15 | Set the planar workshop beside `shearFlow`. Show the intermediate calculation (t² + 2st + s²)/2 in the first coordinate. At (0,0) compute the orbit (t²/2,t), its derivative (t,1) and the inverse time step −t. Replace the repeated existence note with the distinction between the explicit polynomial computation and the abstract continuation theorem. |

## Bundles, forms and integration

| Page | What to add, change or remove |
|---:|---|
| 16 | Distinguish a fiber vector in V from its coordinates in W. Draw the three transitions b ∘ a⁻¹, c ∘ b⁻¹ and c ∘ a⁻¹. Work the one-dimensional example a(v) = v, b(v) = 2v, c(v) = −v. Explain that all three frames are compared over one base point and that the smooth dependence on that point is a separate condition. |
| 17 | Place v, dfₓ(v) and φ at f(x) on the same line so each map has an explicit domain. Pull dy back along γ(t) = (t,t²) to obtain 2t dt. Define continuous linearity in the vector argument and explain that `CovectorField` imposes no continuity on the assignment across base points. |
| 18 | Restate the goal (g ∘ f)∗φ = f∗(g∗φ) beside the listing. Explain that equality first needs an arbitrary base point x, then an arbitrary vector v there. Evaluate both sides explicitly before invoking the chain rule. Add a row-vector example for `dual_comp` so the change from manifolds to linear maps has a purpose. |
| 19 | Show all four terms of B(u+v,u+v), identifying exactly where symmetry is used. Use the determinant pairing on the plane as a counterexample without symmetry. Its diagonal vanishes, but its value on the ordered coordinate vectors is one. Explain the final cancellation of two over the reals. |
| 20 | State the criterion using positivity on each nonzero vector, as in `pullback_positive_iff_injective`. Compute the squared length of (0,1) under projection to the first coordinate and compare it with inclusion of the horizontal axis. Separate this algebraic criterion from the smooth dependence required of a Riemannian metric. |
| 21 | Explain why `manifold_pullback_positive_iff` applies the linear result separately at each x. Require a smooth map when interpreting this as an immersion criterion. Work the gradient example g = (3,4), u = (3/5,4/5) and maximum 5. Treat g = 0 separately, since normalization is then unavailable and every existing unit vector attains zero. |
| 22 | Begin with the signed-area example of a two-form and explain why two repeated inputs give zero. In `FormField`, identify the list as a function from `Fin k` to a single tangent space. Explain that k = 0 leaves no vector slots. Restrict the stated smoothness of forms to settings that actually assume regularity over the base. |
| 23 | Divide the code page into composition, linearity and recovery. Mark `pullFormLinear` as a construction with proofs of addition and scalar laws. For recovery, distinguish a lift of the point from lifts of all vectors at this same point. Show loss of information for the inclusion of the horizontal axis, where dy pulls back to zero. |
| 24 | Draw the unit square and its image under the shear (x,y) ↦ (x+y,y). Check signed area on its two edges. Add a reflection with determinant −1 and a projection with determinant zero. Define orientation preservation for invertible coordinate changes and explain why the singular example fits neither sign. |
| 25 | Specify that Lean uses a path on the whole real line, differentiability of path and potential, and interval integrability of the scalar integrand. Define `unitVelocity` through the tangent-space identification. Write out d(u ∘ γ)ₜ(1) = (u ∘ γ)′(t). Break the longest integral expression at the binder and keep the endpoints visible. |
| 26 | Reuse the spare space after `exact_loop_integral` for u(x,y) = y and γ(t) = (t,t²). Compute the integral of 2t from −1 to 2, then reverse the endpoints to obtain −3. Explain that γ(−1) and γ(1) have equal potential but are different points, so a zero integral alone does not force the path to be a loop. |
| 27 | Draw A → B → C and define Z = ker d₁, B′ = Z ∩ im d₀. Prove that d₁ ∘ d₀ = 0 makes B′ = im d₀ as subspaces of B. Give the check d₀ = d₁ = id on ℝ, where the intersection is zero and the maps fail to form a complex. Label the actual quotient theorem with its weaker hypotheses. |
| 28 | Start by comparing two representatives z and z+b. Show that preservation of boundaries is exactly what makes their images define one class. For an example use ℝ² modulo the horizontal axis, with maps (x,y) ↦ (x,y) and (x,y) ↦ (x+y,y). Their outputs differ by (y,0), so they induce the same map. |
| 29 | Identify C in the code as the ambient vector space used for the quotient, specialized to cycles in the geometric reading. State the assumed Stokes identity beside the closedness assumption, then derive evaluation of a boundary in a single equation. Explain the step from vanishing to a well-defined functional on classes. Refer back to p. 26 for the exact path case. |
| 30 | Label the comparison isomorphism as an input. Give the linear example of a functional ax+by tested on the coordinate vectors. Show that testing only (1,0) misses the functional y. Distinguish the need for spanning from the use of injectivity to recover a class. Remove any suggestion that this calculation constructs the de Rham isomorphism. |

## Foliations and symmetry

| Page | What to add, change or remove |
|---:|---|
| 31 | Show three leaves 2x−y² = c for c = −2, 0, 2 with arrows toward increasing y. Recover the time between points of one leaf as q₂−p₂ and explain why it is unique, even though `same_leaf_iff` asks only for existence. Link both directions of the proof to the explicit polynomial flow on p. 15. |
| 32 | Add a heading to the isolated smoothness proof. Take p = (1,0) and t = 2, yielding q = (3,2). Their chart coordinates are (2,0) and (2,2). Establish that in (c,y) coordinates the flow is translation (c,y) ↦ (c,y+t). Derive this using the preserved label and the second component, then show how the inverse chart recovers q. |
| 33 | Write the exponential series with its constant term. For commuting inputs derive the coefficient of degree two and explain why regrouping by total degree is valid. Separate the real matrix argument from the general complete normed algebra hypothesis in Lean. Give a diagonal generator with entries 0 and 1, whose exponential at time t has entries 1 and exp(t). |
| 34 | Set D = diag(−2,−1/2), write C with entries a,b,c,d, and display the top-right equation −b/2 = −2b from CD = DC. Deduce b = 0 and a² = −2 before invoking order on ℝ. Close by explaining why the existence of exp(B/2) would contradict this. Point out that det D = 1, so determinant alone misses the obstruction. |
| 35 | Explain saturation using the identity π⁻¹(π(U)) = ⋃g gU. Work the translation action of ℤ on ℝ and lift a neighborhood of a class to a neighborhood of one representative. Clarify that second countability of the quotient uses a countable base of the source. Neither Hausdorffness nor smooth quotient charts follow from the two formal claims alone. |
| 36 | Name the role of each hypothesis in `discrete_normal_commutes`. Normality supplies the codomain H, the topological group laws give continuity, and preconnectedness plus discreteness force constancy. Explain that groups are nonempty. Test the need for connectedness with the alternating subgroup of the discrete symmetric group on three letters and a conjugating transposition. |
| 37 | Define the radical of a bilinear form. Show that every line in the signed-area plane is isotropic although the full pairing is nondegenerate. In the proof about restriction, explain exactly where a subtype element carries a membership proof. Reserve the word “symplectic” for the geometric setting with a closed nondegenerate two-form. |
| 38 | Separate the three conclusions about kernels, matrix preservation and determinant one. Display the block sign convention for `Matrix.J` and derive the transpose from evaluating on two transformed column vectors. Show why the converse to the kernel result fails for an injective line inclusion into the area plane. Link the final determinant substitution to Chapter 15. |

## Verification and lookup

| Page | What to add, change or remove |
|---:|---|
| 39 | Give a one-volume verification command with a sample result and a link to the pinned toolchain and dependency revisions. Distinguish the count of proofs from the count of constructions. On one example explain what a successful kernel check establishes and what still requires comparing the English and formal statements. |
| 40 | Add running column headings and short concept labels for the middle of the index. Group `pullCovector`, `pullForm` and `pullFormLinear` by the different objects they act on. Provide a reverse lookup for exactness from the loop integral to the quotient criterion. Link both the first printed line and the complete source. |
| 41 | End with a subject index using the remaining space or a new page. Include “critical value”, “immersion”, “integral curve”, “period of a curve”, “period of a form”, “quotient”, “signed area” and “symplectic”. Give separate links for the definition, worked example and scope limit. Check return links after repagination. |

## Extending the course

A longer course should make the following dependencies explicit before offering broader theorems.

- **From graphs to submanifolds.** Prove the local inverse and constant-rank theorems under precise finite-dimensional hypotheses, then derive the regular level set theorem. Work the circle in two overlapping charts. Use a singular level to test the hypotheses.
- **From local fields to global dynamics.** Develop local existence, uniqueness and smooth dependence for flows. Contrast the complete shear field with an equation that escapes in finite time. Explain where compactness gives uniform time.
- **From alternating maps to integration.** Construct the wedge product and exterior derivative. Prove naturality and d² = 0, then introduce orientation, partitions of unity and Stokes’ theorem. Return to the assumed pairing identity on p. 29 only once its geometric hypotheses have been established.
- **From periods to topology.** Construct the comparison map and calculate the first cohomology of a circle. Separate well-definedness, injectivity and surjectivity. Explain which steps are necessary for the detection argument on p. 30.
- **From orbits to smooth quotients.** Study free proper actions and construct charts on a quotient. Give an example where a missing hypothesis obstructs the desired topology. Contrast an orbit partition with the explicit straightening map on p. 32.

Give every new result a stable identifier, a written proof, a worked example and a checked statement with exactly the hypotheses used. Treat these extensions as new mathematical work when estimating coverage.
