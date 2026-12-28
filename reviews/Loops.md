# Loops, Surfaces and Coverings

## Editorial review of the original 47 pages

[Reviewed PDF](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/Year%203/Semester%201/Loops.pdf) · [Original Lean file](https://github.com/AItoBit/math-books/blob/fd23d6388ad2efb88bce896b50d4818b75527a36/MathBooks/Loops.lean) · [New edition](../Year%203/Semester%201/Loops.pdf) · [New source](../MathBooks/Loops.lean)

The review uses the physical page numbers of revision `fd23d63`. The table records the editorial diagnosis before reflow. The links above each group take you to the corresponding part of the revised book. Individual layout suggestions can become obsolete when a proof moves to a different page.

### The three changes that matter most

1. **Connect the two torus models.** The original proof on pp. 39–41 applies to a product of circles. Chapter 4 defines a different Lean type. The revised proof identifies its fibers exactly, descends the coordinate map and obtains a homeomorphism. Chapter 11 then transports the group calculation at an arbitrary point.
2. **Make assumptions visible when they first matter.** Preserve the distinction between based and free homotopy. Name the hypotheses on the domain in the lifting criterion. Keep preconnectedness, path connectedness and local path connectedness distinct. At radius zero the inside of a round circle vanishes.
3. **Give students a way to find an argument without guessing its Lean name.** Keep the declaration index, add a subject guide, separate constructions from theorems and give practice its own linked page. Each diagram should isolate the feature used in a proof.

### What would broaden the course further

A subsequent volume could develop the topological van Kampen theorem, construct the geometric realization of a graph and compute its fundamental group, and prove a classification theorem for closed surfaces. The algebraic gluing theorem, the chord count and the square model in these twelve chapters supply useful prerequisites. Each of the proposed extensions still needs its own definitions, proof and formal checks.

### Reading the evidence

The original 85 entries in the declaration index point to their named theorem pages. Its count omits equivalences implemented as definitions. See the [formal correspondence notes](Loops-verification.md) for what the revised index counts. The page review compares statements, assumptions, examples, exercises and proof scope. A printed statement can omit a hypothesis even when the code compiles.


## [Opening pages](../Year%203/Semester%201/Loops.pdf#page=2)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 1 | Cover and opening question | Ask how two journeys can end together on the circle yet finish a turn apart upstairs. | Remove the repeated figure number from the cover. Reserve Figure 1 for the lesson. | Label height in turns, place the edition beside the course title and tie the result count to its index. |
| 2 | Contents and navigation | Group the twelve chapter links by topic and add direct links to the worked activities. | Remove the Contents self-link from this page. | Distinguish a subject index from the list of Lean names. Keep the existing linked page numbers and bookmarks. |
| 3 | Reading routes and notation | Include all twelve chapters. Give a foundations route through 7, 8 and 9 before the covering comparison, and name the assumed topology and algebra. | Cut the suggestion that a subgroup is replaced by a count of edges. That identification needs additional theorems. | Define I = [0,1], a based loop and composition order. Show that p.trans q runs p first, whereas ab runs b first. |

## [1. Counting full turns](../Year%203/Semester%201/Loops.pdf#page=4)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 4 | A lift and its displacement | Write L(1) − L(0) = np and explain why the continuous difference of two lifts takes values in the discrete set pℤ. | Move the final classification statement beside its proof on the next page. | Explain how a Lebesgue number gives the subdivision. Refer ahead to the homotopy lifting argument that keeps the endpoint fixed. |
| 5 | Classifying loops by winding | Give the actual deformation (1−s)L(t) + sM(t) and check the values at both ends before projection. | Remove the ambiguous phrase “second journey” in the product proof. | For ab, translate the lift of a to meet the end of the lift of b. Explain the final exchange of summands in ℤ. |
| 6 | A straight representative | Work through a negative winding, computing n from a displacement of −2p and writing the lift u−2pt. | Trim the repeated appeal to classification by showing the equality of winding numbers once. | Restate the exercise beside its solution and emphasize that uniqueness concerns the integer for fixed u. |

## [2. Two sides of a round circle](../Year%203/Semester%201/Loops.pdf#page=9)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 7 | Inside a round circle | Draw the forbidden radius and label a point in the open disk. State the intermediate value property of a connected image in ℝ. | Remove the redundant equality case from the verbal barrier conclusion once avoidance has been imposed. | Separate the two inclusions for the component and explain why a path-connected disk is preconnected. |
| 8 | An exterior path | Choose endpoint arguments separately. Interpolate those two real numbers and the two positive radii to give an explicit path. | Cut any suggestion that choosing an angle continuously on the whole exterior is necessary. | Explain why r ≥ 0 makes division by the norm legitimate and how reversing the barrier argument rules out smaller radii. |
| 9 | The punctured plane | Compare the cases r > 0 and r = 0. For positive r use 0 and 2r as witnesses to the two nonempty regions. | Remove the gap between the workshop solution and its short proof. Use the space for the two cases. | State why the interior disappears at zero and limit the separation conclusion to these round level sets. |

## [3. Gluing groups along a common part](../Year%203/Semester%201/Loops.pdf#page=15)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 10 | The pushout of groups | Display the maps H → Gᵢ → P and H → K. Give the equations fᵢ ∘ φᵢ = k and F ∘ jᵢ = fᵢ. | Move the final example to the page containing its argument. | Explain that uniqueness from the piece restrictions alone uses a nonempty family. Identify the separate role of the base letters. |
| 11 | A surviving common subgroup | Show the equalities L(b(x)) = x and L(b(y)) = y before applying L to b(x) = b(y). | Cut the reference to filling a loop unless the extra topological identification is stated explicitly. | Explain why the empty family still permits a specified base map. Distinguish killing an element in P from killing it in every Gᵢ. |

## [4. A square with paired edges](../Year%203/Semester%201/Loops.pdf#page=19)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 12 | Pairing the sides of a square | Draw pairs of matching arrows and mark the two moves from (0,0) to (1,1). | Move the descent theorem to the start of its proof. | Separate the generating relation Seam from equality in the quotient. State which identification fixes each coordinate. |
| 13 | Descending through a quotient | Display g(q(s,t)) = f(s,t). Check representative independence, continuity and uniqueness in that order. | Remove the stray compactness hint from the foot of the page and place it with the workshop. | Show explicitly that q(0,0) = q(1,0) while the proposed first coordinate takes values 0 and 1. This obstruction already holds for functions of sets. |
| 14 | Compactness and paths | For a path between two chosen representatives, write its projection and verify both endpoints. For compactness, explain why the projected finite cover suffices. | Condense the discussion of classifying all surfaces to one precise scope note. | Name the missing link to Chapter 11. Passing from the polygon to the product of circles requires a homeomorphism. |

## [5. Which coverings are the same?](../Year%203/Semester%201/Loops.pdf#page=24)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 15 | Lifts that agree at one point | Draw two sheets over one open set. Define a pointed map over X by F(a) = b and q ∘ F = p. | Move the trailing subgroup lemma to the page where the commuting diagram is used. | Require pairwise disjoint open sheets and explain why the two lifts with equal projections locally agree or remain separate. |
| 16 | Subgroup inclusion and lifting | Define local path connectedness. For paths α and β to the same point lift the projection of α followed by reversed β and explain why it closes. | Remove the unexplained reference to a lifting criterion. Supply its exact hypotheses and a link to Chapters 9 and 10. | Mark the forward inclusion as valid for continuous maps. In the converse identify where q is a covering and where local path connectedness of E gives continuity. |
| 17 | Pointed inverse maps | Write both identities g ∘ f = id and f ∘ g = id, each with its marked point and projection. | Trim the duplicated invocation of uniqueness by displaying the two parallel applications in one argument. | State the classification test for two given covers with p(a) = q(b) = x. Locate both subgroup images in the same group at x. |
| 18 | Reading pointed_classification | Add a guide to the two directions of the proof. Mark the inverse homeomorphism in the first and the two pointed lifts in the second. | Eliminate the isolated code page by keeping the workshop statement with this declaration. | Explain that mapOfEq aligns the base points. The conclusion compares marked coverings and does not construct covers for all subgroups. |

## [6. Trees and the count of independent loops](../Year%203/Semester%201/Loops.pdf#page=30)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 19 | Extending a forest | Define a cycle and a finite walk. Draw an edge joining two components and explain why it preserves acyclicity. | Remove the ambiguous phrase “two distinct resulting paths” and compare two arbitrary simple paths between the chosen endpoints. | Distinguish the chain argument for possibly infinite graphs from the longest-path induction for finite trees. Include the one-vertex case. |
| 20 | How many chords remain | Work out a square with one diagonal. Its five edges split into three tree edges and two chords for either choice of tree. | Remove the implication in the chapter title that counting chords proves independence in a fundamental group. | State finiteness in the chord theorem itself. Display c + V = E + 1 and show cancellation for two trees. |
| 21 | Scaling the two counts | Use V = 4, E = 5 and k = 2 to obtain V′ = 8, E′ = 10 and c′ = 3. Check both balance equations. | Remove the code-only page break and bring the data of the scaling workshop beside the proof. | State that c = n + 1 excludes a tree. Explain why n = 0 gives one chord again and why vertex and edge scaling are assumptions. |

## [7. Deforming an entire family of maps](../Year%203/Semester%201/Loops.pdf#page=36)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 22 | Pasting homotopies | Draw a parameter square with path time and deformation time on separate axes. Mark the fixed edges and the join. | Move the three path laws from the foot of the page to their actual construction. | Write down both formulas at the midpoint and show that the shared endpoint makes them agree. State the closed pasting rule. |
| 23 | Path laws and composition | For the return trip, use p((1−s) min(2t,2−2t)). Check s = 0, s = 1 and the endpoints t = 0,1. | Remove the detached multi-part workshop hint and keep it beside its solution. | List the two triples of durations for the associativity homotopy. Distinguish equality of classes from equality of parametrized paths. |
| 24 | Contracting the source or target | Display the two deformations f(H(s,x)) and K(s,f(x)). Explain which constant can depend on f. | Trim repeated interval calculations by pointing back to the two general constructions. | Show how a path in the target joins f(c) to a fixed y. State the existence of y explicitly in the source-contraction case. |
| 25 | Free homotopy of interval maps | Show how a one-turn circle loop contracts as a map on I by shrinking its input. Track what happens to its moving endpoint. | Merge the isolated interval_classes listing into the preceding explanation. | Separate the unrestricted conclusion for H(X,I) from the path-connected target needed for H(I,Y). Link to the fixed-endpoint obstruction in Chapter 1. |

## [8. Changing the base point and the space](../Year%203/Semester%201/Loops.pdf#page=42)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 26 | Simply connected spaces | Write the cancellation chain for p followed by reversed q and then q. Label the use of each path law. | Cut the unexplained shortcut from contracting the target to preserving endpoints. | Distinguish plane-valued maps from paths in a convex set. For paths, interpolation fixes both endpoints and stays in the set. |
| 27 | Stars and change of base point | Draw the crossed axes with the missing midpoint and mark the center used in the contraction. | Remove the restriction to Euclidean space from the general star-shaped result. Lean handles real normed vector spaces. | Require the center to belong to the set. Give the route y → x → x → y for transporting a loop and record its dependence on the chosen path. |
| 28 | Induced homomorphisms | Write (g ∘ f)∗ = g∗ ∘ f∗ with the three successive base points x, f(x), g(f(x)). | Move the note about nonunique connecting paths to the preceding base-point construction. | Specify the continuous maps i and r and the equation r ∘ i = id. Show which induced map has a left inverse and which has a right inverse. |
| 29 | A retract on fundamental groups | Give the commuting diagram for the two induced maps. Recover the preimage i∗(a) of an arbitrary a under r∗. | Remove the isolated block of two proofs by keeping the split-map argument with its declarations. | Explain the transport from r(i(x)) to x. Link the injective half to the disk obstruction in Chapter 11. |

## [9. From local sheets to lifted paths](../Year%203/Semester%201/Loops.pdf#page=48)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 30 | Restrictions and fibers | Illustrate a sheet intersected with the inverse image of a subspace S. Write the new projection as p⁻¹(S) → S. | Combine the repeated definitions of sheet and fiber with a short reference to Chapter 5. | Point out that the intersections are open in the relative topology. Separate preservation of surjectivity, a set-theoretic fact, from the covering assertion. |
| 31 | Circle covers and path lifting | Sketch the two square-root branches on a short arc. Mark the lifted starting point that chooses one of them. | Move the opening onto_restriction code back to the restriction result. | Require n ≥ 1 and show the branch images are open arcs. Define a Lebesgue number before using it to subdivide a path. |
| 32 | Lifting a family of paths | State the tube lemma for a compact time segment and a parameter neighborhood. Mark which data are fixed along the two endpoint tracks. | Move the final concatenation prompt and hint to the page where the calculation is done. | Explain how finitely many neighborhood restrictions give one common parameter neighborhood, then use discreteness of each fiber for fixed endpoints. |
| 33 | Transport between fibers | Write Tγ from the initial fiber to the final one and exhibit transport along the reversed path as its inverse. | Cut the second verbal account of the two half-intervals once the map–concatenation identity is displayed. | Explain why transport depends only on the relative homotopy class. Then distinguish this bijection from injectivity of the induced homomorphism. |

## [10. Detecting holes and comparing covers](../Year%203/Semester%201/Loops.pdf#page=55)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 34 | Varying the path class | Compare two experiments. Fix a path and vary the starting point, then fix one point and vary the path class. | Remove the vague phrase about how much of the covering space can be reached. Specify the target fiber over y. | A target fiber can be empty, making surjectivity vacuous. For y = x, describe the orbit and the stabilizer at the chosen point. |
| 35 | The lifting criterion | Give the formula F(z) = T(f ∘ α)(e) for a path α from a to z. Use the inverse transport along a second path to prove independence. | Move the technical transparency option into the code context so the statement of the fixed-point criterion comes first. | Separate necessity, which only needs an existing lift, from sufficiency. Mark path connectedness for choosing paths and local path connectedness for continuity. |
| 36 | A simply connected base | Compare a simply connected source in the lifting theorem with a simply connected base in the homeomorphism exercise. | Move the last comparison theorem beside universal_pair on the following page. | Explain how a chosen point upstairs and a path downstairs yield surjectivity, even though the covering definition permits empty fibers. |
| 37 | Evaluating a deck transformation | Specify a, b in one fiber and use the pointed equivalence of the cover with itself to produce g with g(a) = b. | Trim the repeated projection argument by referring to the agreement lemma for injectivity. | List separately the hypotheses for injectivity and for surjectivity. Explain why the two chosen points lie above the same base point. |
| 38 | A bijection with a fiber | Work out evaluation at angle zero for the translations by integer multiples of 2π in the angle covering. | Remove the almost empty page devoted to a single three-line declaration. | Join the two previous conclusions and type the evaluation map explicitly. Its codomain is a fiber viewed as a set. |

## [11. The disk and the torus](../Year%203/Semester%201/Loops.pdf#page=64)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 39 | The complex unit circle | Label the map t ↦ exp(it), its period 2π and the coefficient of a lifted displacement. Mark the midpoint seam in the (2,1) drawing. | Move the terminal retraction lemma beside its proof and avoid using the square picture as proof of the product description. | Explain the multiplicative encoding of ℤ and how the circle equivalence is constructed. State the convention for measuring displacements in turns. |
| 40 | Why the disk has no retraction | Exhibit the two loop classes sent to 0 and 1 by the circle equivalence. Show why their images coincide in the simply connected space. | Move the trailing variable declaration to the product proof. | Replace “the circle has distinct elements” with a statement about distinct fundamental group elements. Write the contraction of the closed disk to zero. |
| 41 | Product and torus groups | Display the two coordinate projections and pair their inverse images at the same time. Show how a pair of integers determines a unique loop class. | Cut the unexplained jump from affine loops on the additive circle to complex loops. Give angular representatives or use the inverse equivalence. | Distinguish the product equivalence, which gives existence, from torus_winding_classification, which tests equality. Specify the product model throughout. |

## [12. Free groups and the index of a subgroup](../Year%203/Semester%201/Loops.pdf#page=70)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 42 | Schreier graphs and free bases | Explain that the labeled graph can contain loops and parallel edges. Take a spanning tree of the underlying simple graph and select one labeled edge per tree edge. | Move the finite-index bound to its proof. Keep the argument for arbitrary subgroups together. | Choose one positive orientation per generator edge and read reverse traversals as inverses. Explain why word cancellation preserves the resulting reduced chord word. |
| 43 | Finite generation and a split map | Write the Schreier generator ra·rep(Hra)⁻¹. Show explicitly how a negative letter produces an inverse factor. | Move the final infinite-index prompt to the coset argument. Keep the split map and its section together. | Explain how the section proves surjectivity. To distinguish powers of the second letter, identify the one-generator free group with ℤ. |
| 44 | Infinite index | Compare the cosets Hbᵐ and Hbⁿ under the projection. Equal cosets force m = n because the image of b has infinite order. | Trim repeated statements of the index convention and reserve one sentence for the Lean encoding. | Spell out why 0 divides the source index and forces it to be 0. Keep the general finite-index rank bound distinct from an equality formula for free groups. |

## [References and verification](../Year%203/Semester%201/Loops.pdf#page=77)

| Page | Topic | Add | Cut or move | Revise |
| ---: | --- | --- | --- | --- |
| 45 | First declaration index page | Add entries for change_basepoint, circle_fundamental_group, deckEvaluation and other constructions students need to locate. | Remove the self-link to the same index page. Keep the working links to the 44 theorem entries here. | Give long identifiers space to wrap. Include a short English search term for the retraction and finite-index results. |
| 46 | Second declaration index page | Add product_fundamental_group and torus_fundamental_group as equivalences, together with entries for Seam, sew and SingleClass. | Remove the repeated instruction where it occupies space needed for a key to theorem and definition labels. | Distinguish the two endpoint results by what varies, and link each to the explanatory activity as well as the formal declaration. |
| 47 | Verification and scope | Supply the exact source revision, dependency revisions, a focused build command and an auditable per-declaration report. | Remove any ambiguity about what the number 85 measures. It counts theorem declarations in this edition and excludes the named equivalences. | Explain that a successful build checks the formal types. Track the correspondence to English separately, including the scope of each diagram, imported result and worked activity. |
