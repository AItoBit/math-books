# Loops, Surfaces and Coverings · Verification

[Read the book](https://aitobit.github.io/math-books/read/loops/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Loops/) · [Live report](https://aitobit.github.io/math-books/verification/#Loops) · [Build checks](https://github.com/AItoBit/math-books/pull/23/checks)

## What is counted

Lean checks 112 named results and 11 additional declarations in the same file. Each of the 35 exercises and 13 workshops has a named result among the 112. The 12 worked examples are included in that count too. The 11 additional declarations include the seam relation, quotient, maps and four group isomorphisms. An isomorphism built as a definition carries proofs of the inverse and multiplication laws. The counts exclude generated helper names, illustrations, background facts in the prose and imported library results.

All 85 named results in the earlier edition keep their statements. The new edition adds 27. The PDF contains the Lean listings with the proofs alongside the English arguments. For each of the 123 names, the full printed listing on its mapped page matches the source after removing whitespace. Use the source file to retain the original indentation.

### How to check the main argument

1. **The equivalence relation.** The two generating identifications pair left with right and bottom with top. The map into the two circles is constant along each pair. Equality of the two coordinates forces equivalence by these same identifications, including when both coordinates are endpoints. See [`ends_determine_residue`](../MathBooks/Loops.lean#L714) and [`sewn_square_is_torus`](../MathBooks/Loops.lean#L754).
2. **The topology.** A continuous bijection from the compact quotient to the Hausdorff product is a homeomorphism. The direction of this map matters. The projection from the original square identifies different points.
3. **The group.** The map and its inverse induce mutually inverse actions on loop classes with the base point transported. Combine [`homeomorphism_on_loops`](../MathBooks/Loops.lean#L2489) with [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) to obtain [`sewn_square_fundamental_group`](../MathBooks/Loops.lean#L2520) at every point of the quotient. The target uses multiplicative notation for integer addition.

### Limits of the claims

Chapter 2 separates the two regions for positive radius and treats zero separately. Chapter 3 proves a gluing property for groups. Chapter 6 counts chords in finite graphs. Chapter 10 states the local hypotheses for lifting. Chapter 12 distinguishes freeness at arbitrary index from a generator bound at finite index. A classification of all compact surfaces would require further results.

## Reproduction

Run these commands at the repository root with the pinned toolchain.

~~~sh
lake exe cache get
lake build
python tools/third_year.py
python tools/build.py
~~~

The [audit script](../tools/third_year.py) runs `#print axioms` for every entry. It rejects missing names and unexpected axioms. The [site build](../tools/build.py) also compares the downloadable sources and reports with the manuscript and checks the links. The repository has no new axioms or unfinished proofs in this volume. Lean verifies the formal claims. Checking whether English, diagrams and assumptions correspond to those claims requires editorial review.

| Input | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Source SHA-256 | `939fe30ccb929d9aaf2cc64aaabbaf9e2126aa82290c9ba960baf60c0ff28873` |
| PDF SHA-256 | `3413d985ec4f965f0974dfe50c94c4174e0bb44b781e32f2d7983bd24460d435` |

| Axioms reported | Declarations |
| --- | ---: |
| None | 1 |
| `Classical.choice`, `Quot.sound`, `propext` | 114 |
| `Quot.sound`, `propext` | 8 |

## Guide to individual proofs

Follow a declaration to its Lean source or use the page number to locate its printed proof. The fourth column identifies other named entries mentioned explicitly in the Lean code for that declaration. It omits implicit dependencies and library names. The last column reports the foundational axioms of the elaborated declaration, including inherited dependencies.

### [1. Counting full turns](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=1)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [5](../Year%203/Semester%201/Loops.pdf#page=5) | Lemma | [`turns_from_lift`](../MathBooks/Loops.lean#L106) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [5](../Year%203/Semester%201/Loops.pdf#page=5) | Theorem | [`turns_classify`](../MathBooks/Loops.lean#L125) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [6](../Year%203/Semester%201/Loops.pdf#page=6) | Lemma | [`turns_product`](../MathBooks/Loops.lean#L147) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [6](../Year%203/Semester%201/Loops.pdf#page=6) | Exercise | [`turns_reverse`](../MathBooks/Loops.lean#L164) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [6](../Year%203/Semester%201/Loops.pdf#page=6) | Example | [`affine_turns`](../MathBooks/Loops.lean#L180) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [7](../Year%203/Semester%201/Loops.pdf#page=7) | Example | [`three_then_back_two`](../MathBooks/Loops.lean#L194) | [`turns_product`](../MathBooks/Loops.lean#L147), [`affine_turns`](../MathBooks/Loops.lean#L180) | `Classical.choice`, `Quot.sound`, `propext` |
| [7](../Year%203/Semester%201/Loops.pdf#page=7) | Exercise | [`affine_homotopy`](../MathBooks/Loops.lean#L210) | [`turns_classify`](../MathBooks/Loops.lean#L125), [`affine_turns`](../MathBooks/Loops.lean#L180) | `Classical.choice`, `Quot.sound`, `propext` |
| [8](../Year%203/Semester%201/Loops.pdf#page=8) | Workshop | [`unique_affine_representative`](../MathBooks/Loops.lean#L227) | [`turns_classify`](../MathBooks/Loops.lean#L125), [`affine_turns`](../MathBooks/Loops.lean#L180) | `Classical.choice`, `Quot.sound`, `propext` |

### [2. Two sides of a round circle](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=2)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [9](../Year%203/Semester%201/Loops.pdf#page=9) | Lemma | [`radius_barrier`](../MathBooks/Loops.lean#L263) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [10](../Year%203/Semester%201/Loops.pdf#page=10) | Exercise | [`path_crosses_circle`](../MathBooks/Loops.lean#L283) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [10](../Year%203/Semester%201/Loops.pdf#page=10) | Theorem | [`inside_component`](../MathBooks/Loops.lean#L306) | [`radius_barrier`](../MathBooks/Loops.lean#L263) | `Classical.choice`, `Quot.sound`, `propext` |
| [11](../Year%203/Semester%201/Loops.pdf#page=11) | Lemma | [`outside_paths`](../MathBooks/Loops.lean#L331) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [12](../Year%203/Semester%201/Loops.pdf#page=12) | Exercise | [`outside_component`](../MathBooks/Loops.lean#L363) | [`radius_barrier`](../MathBooks/Loops.lean#L263), [`outside_paths`](../MathBooks/Loops.lean#L331) | `Classical.choice`, `Quot.sound`, `propext` |
| [13](../Year%203/Semester%201/Loops.pdf#page=13) | Theorem | [`exactly_two_components`](../MathBooks/Loops.lean#L387) | [`inside_component`](../MathBooks/Loops.lean#L306), [`outside_component`](../MathBooks/Loops.lean#L363) | `Classical.choice`, `Quot.sound`, `propext` |
| [14](../Year%203/Semester%201/Loops.pdf#page=14) | Workshop | [`punctured_plane_paths`](../MathBooks/Loops.lean#L425) | [`outside_paths`](../MathBooks/Loops.lean#L331) | `Classical.choice`, `Quot.sound`, `propext` |

### [3. Gluing groups along a common part](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=3)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [16](../Year%203/Semester%201/Loops.pdf#page=16) | Lemma | [`overlap_agrees`](../MathBooks/Loops.lean#L459) | — | `Quot.sound`, `propext` |
| [16](../Year%203/Semester%201/Loops.pdf#page=16) | Theorem | [`glue_hom`](../MathBooks/Loops.lean#L476) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [16](../Year%203/Semester%201/Loops.pdf#page=16) | Example | [`killed_on_one_side`](../MathBooks/Loops.lean#L492) | [`overlap_agrees`](../MathBooks/Loops.lean#L459) | `Quot.sound`, `propext` |
| [17](../Year%203/Semester%201/Loops.pdf#page=17) | Exercise | [`obstruct_gluing`](../MathBooks/Loops.lean#L505) | [`overlap_agrees`](../MathBooks/Loops.lean#L459) | `Quot.sound`, `propext` |
| [17](../Year%203/Semester%201/Loops.pdf#page=17) | Exercise | [`gluing_iff_agreement`](../MathBooks/Loops.lean#L525) | [`obstruct_gluing`](../MathBooks/Loops.lean#L505), [`glue_hom`](../MathBooks/Loops.lean#L476) | `Classical.choice`, `Quot.sound`, `propext` |
| [18](../Year%203/Semester%201/Loops.pdf#page=18) | Workshop | [`common_part_survives`](../MathBooks/Loops.lean#L554) | — | `Quot.sound`, `propext` |
| [18](../Year%203/Semester%201/Loops.pdf#page=18) | Exercise | [`common_letter_trivial_iff`](../MathBooks/Loops.lean#L573) | [`common_part_survives`](../MathBooks/Loops.lean#L554) | `Quot.sound`, `propext` |

### [4. A square with paired edges](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=4)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [19](../Year%203/Semester%201/Loops.pdf#page=19) | Relation | [`Seam`](../MathBooks/Loops.lean#L598) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [19](../Year%203/Semester%201/Loops.pdf#page=19) | Abbreviation | [`GluedSquare`](../MathBooks/Loops.lean#L602) | [`Seam`](../MathBooks/Loops.lean#L598) | `Classical.choice`, `Quot.sound`, `propext` |
| [19](../Year%203/Semester%201/Loops.pdf#page=19) | Definition | [`sew`](../MathBooks/Loops.lean#L604) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`Seam`](../MathBooks/Loops.lean#L598) | `Classical.choice`, `Quot.sound`, `propext` |
| [19](../Year%203/Semester%201/Loops.pdf#page=19) | Lemma | [`opposite_edges`](../MathBooks/Loops.lean#L613) | [`sew`](../MathBooks/Loops.lean#L604) | `Classical.choice`, `Quot.sound`, `propext` |
| [20](../Year%203/Semester%201/Loops.pdf#page=20) | Example | [`corner_diagonal`](../MathBooks/Loops.lean#L624) | [`sew`](../MathBooks/Loops.lean#L604), [`opposite_edges`](../MathBooks/Loops.lean#L613) | `Classical.choice`, `Quot.sound`, `propext` |
| [20](../Year%203/Semester%201/Loops.pdf#page=20) | Theorem | [`descends_exactly`](../MathBooks/Loops.lean#L639) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`sew`](../MathBooks/Loops.lean#L604), [`opposite_edges`](../MathBooks/Loops.lean#L613) | `Classical.choice`, `Quot.sound`, `propext` |
| [21](../Year%203/Semester%201/Loops.pdf#page=21) | Exercise | [`first_coordinate_obstructed`](../MathBooks/Loops.lean#L669) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`sew`](../MathBooks/Loops.lean#L604), [`opposite_edges`](../MathBooks/Loops.lean#L613) | `Classical.choice`, `Quot.sound`, `propext` |
| [21](../Year%203/Semester%201/Loops.pdf#page=21) | Workshop | [`square_surface_properties`](../MathBooks/Loops.lean#L694) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`sew`](../MathBooks/Loops.lean#L604) | `Classical.choice`, `Quot.sound`, `propext` |
| [22](../Year%203/Semester%201/Loops.pdf#page=22) | Exercise | [`ends_determine_residue`](../MathBooks/Loops.lean#L714) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [23](../Year%203/Semester%201/Loops.pdf#page=23) | Theorem | [`sewn_square_is_torus`](../MathBooks/Loops.lean#L754) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`descends_exactly`](../MathBooks/Loops.lean#L639), [`sew`](../MathBooks/Loops.lean#L604), [`ends_determine_residue`](../MathBooks/Loops.lean#L714), [`opposite_edges`](../MathBooks/Loops.lean#L613), [`square_surface_properties`](../MathBooks/Loops.lean#L694) | `Classical.choice`, `Quot.sound`, `propext` |

### [5. Which coverings are the same?](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=5)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [25](../Year%203/Semester%201/Loops.pdf#page=25) | Lemma | [`agree_at_one_point`](../MathBooks/Loops.lean#L817) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [25](../Year%203/Semester%201/Loops.pdf#page=25) | Example | [`deck_fixed_point`](../MathBooks/Loops.lean#L830) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [26](../Year%203/Semester%201/Loops.pdf#page=26) | Lemma | [`subgroup_inclusion`](../MathBooks/Loops.lean#L845) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [27](../Year%203/Semester%201/Loops.pdf#page=27) | Theorem | [`map_of_inclusion`](../MathBooks/Loops.lean#L886) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [27](../Year%203/Semester%201/Loops.pdf#page=27) | Exercise | [`inverse_lifts`](../MathBooks/Loops.lean#L914) | [`agree_at_one_point`](../MathBooks/Loops.lean#L817) | `Classical.choice`, `Quot.sound`, `propext` |
| [28](../Year%203/Semester%201/Loops.pdf#page=28) | Workshop | [`pointed_classification`](../MathBooks/Loops.lean#L946) | [`subgroup_inclusion`](../MathBooks/Loops.lean#L845), [`map_of_inclusion`](../MathBooks/Loops.lean#L886), [`inverse_lifts`](../MathBooks/Loops.lean#L914) | `Classical.choice`, `Quot.sound`, `propext` |
| [29](../Year%203/Semester%201/Loops.pdf#page=29) | Exercise | [`deck_orbit_criterion`](../MathBooks/Loops.lean#L981) | [`pointed_classification`](../MathBooks/Loops.lean#L946) | `Classical.choice`, `Quot.sound`, `propext` |

### [6. Trees and the count of independent loops](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=6)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [30](../Year%203/Semester%201/Loops.pdf#page=30) | Theorem | [`extend_forest`](../MathBooks/Loops.lean#L1029) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [31](../Year%203/Semester%201/Loops.pdf#page=31) | Lemma | [`unique_tree_path`](../MathBooks/Loops.lean#L1045) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [31](../Year%203/Semester%201/Loops.pdf#page=31) | Lemma | [`tree_balance`](../MathBooks/Loops.lean#L1059) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [31](../Year%203/Semester%201/Loops.pdf#page=31) | Theorem | [`chord_balance`](../MathBooks/Loops.lean#L1072) | [`tree_balance`](../MathBooks/Loops.lean#L1059) | `Classical.choice`, `Quot.sound`, `propext` |
| [32](../Year%203/Semester%201/Loops.pdf#page=32) | Exercise | [`choice_independent`](../MathBooks/Loops.lean#L1086) | [`chord_balance`](../MathBooks/Loops.lean#L1072) | `Classical.choice`, `Quot.sound`, `propext` |
| [32](../Year%203/Semester%201/Loops.pdf#page=32) | Example | [`four_vertices_five_edges`](../MathBooks/Loops.lean#L1101) | [`chord_balance`](../MathBooks/Loops.lean#L1072) | `Classical.choice`, `Quot.sound`, `propext` |
| [33](../Year%203/Semester%201/Loops.pdf#page=33) | Exercise | [`no_chords_iff_tree`](../MathBooks/Loops.lean#L1122) | [`chord_balance`](../MathBooks/Loops.lean#L1072), [`tree_balance`](../MathBooks/Loops.lean#L1059) | `Classical.choice`, `Quot.sound`, `propext` |
| [34](../Year%203/Semester%201/Loops.pdf#page=34) | Workshop | [`scaled_chords`](../MathBooks/Loops.lean#L1161) | [`chord_balance`](../MathBooks/Loops.lean#L1072) | `Classical.choice`, `Quot.sound`, `propext` |
| [35](../Year%203/Semester%201/Loops.pdf#page=35) | Exercise | [`doubled_four_vertex_count`](../MathBooks/Loops.lean#L1184) | [`four_vertices_five_edges`](../MathBooks/Loops.lean#L1101), [`scaled_chords`](../MathBooks/Loops.lean#L1161) | `Classical.choice`, `Quot.sound`, `propext` |

### [7. Deforming an entire family of maps](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=7)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [37](../Year%203/Semester%201/Loops.pdf#page=37) | Lemma | [`deformation_relations`](../MathBooks/Loops.lean#L1227) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [37](../Year%203/Semester%201/Loops.pdf#page=37) | Lemma | [`path_homotopy_respects_composition`](../MathBooks/Loops.lean#L1240) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [37](../Year%203/Semester%201/Loops.pdf#page=37) | Theorem | [`path_associativity`](../MathBooks/Loops.lean#L1258) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [38](../Year%203/Semester%201/Loops.pdf#page=38) | Lemma | [`path_unit_inverse`](../MathBooks/Loops.lean#L1274) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [38](../Year%203/Semester%201/Loops.pdf#page=38) | Exercise | [`cancel_common_road`](../MathBooks/Loops.lean#L1295) | [`path_associativity`](../MathBooks/Loops.lean#L1258), [`path_unit_inverse`](../MathBooks/Loops.lean#L1274) | `Classical.choice`, `Quot.sound`, `propext` |
| [39](../Year%203/Semester%201/Loops.pdf#page=39) | Exercise | [`simultaneous_deformation`](../MathBooks/Loops.lean#L1315) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [39](../Year%203/Semester%201/Loops.pdf#page=39) | Definition | [`SingleClass`](../MathBooks/Loops.lean#L1326) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [39](../Year%203/Semester%201/Loops.pdf#page=39) | Workshop | [`interval_line_contract`](../MathBooks/Loops.lean#L1341) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [39](../Year%203/Semester%201/Loops.pdf#page=39) | Lemma | [`contraction_connects`](../MathBooks/Loops.lean#L1352) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [40](../Year%203/Semester%201/Loops.pdf#page=40) | Lemma | [`into_contractible`](../MathBooks/Loops.lean#L1363) | [`SingleClass`](../MathBooks/Loops.lean#L1326) | `Classical.choice`, `Quot.sound`, `propext` |
| [40](../Year%203/Semester%201/Loops.pdf#page=40) | Theorem | [`from_contractible`](../MathBooks/Loops.lean#L1379) | [`SingleClass`](../MathBooks/Loops.lean#L1326) | `Classical.choice`, `Quot.sound`, `propext` |
| [41](../Year%203/Semester%201/Loops.pdf#page=41) | Exercise | [`retract_has_contraction`](../MathBooks/Loops.lean#L1402) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [41](../Year%203/Semester%201/Loops.pdf#page=41) | Exercise | [`interval_classes`](../MathBooks/Loops.lean#L1425) | [`SingleClass`](../MathBooks/Loops.lean#L1326), [`interval_line_contract`](../MathBooks/Loops.lean#L1341), [`into_contractible`](../MathBooks/Loops.lean#L1363), [`from_contractible`](../MathBooks/Loops.lean#L1379) | `Classical.choice`, `Quot.sound`, `propext` |

### [8. Changing the base point and the space](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=8)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [42](../Year%203/Semester%201/Loops.pdf#page=42) | Lemma | [`paths_in_simple_space`](../MathBooks/Loops.lean#L1463) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [43](../Year%203/Semester%201/Loops.pdf#page=43) | Example | [`plane_maps`](../MathBooks/Loops.lean#L1477) | [`into_contractible`](../MathBooks/Loops.lean#L1363) | `Classical.choice`, `Quot.sound`, `propext` |
| [43](../Year%203/Semester%201/Loops.pdf#page=43) | Lemma | [`paths_in_convex`](../MathBooks/Loops.lean#L1492) | [`paths_in_simple_space`](../MathBooks/Loops.lean#L1463) | `Classical.choice`, `Quot.sound`, `propext` |
| [43](../Year%203/Semester%201/Loops.pdf#page=43) | Exercise | [`crossed_axes`](../MathBooks/Loops.lean#L1508) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [44](../Year%203/Semester%201/Loops.pdf#page=44) | Exercise | [`star_simple`](../MathBooks/Loops.lean#L1535) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [44](../Year%203/Semester%201/Loops.pdf#page=44) | Definition | [`change_basepoint`](../MathBooks/Loops.lean#L1552) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [44](../Year%203/Semester%201/Loops.pdf#page=44) | Theorem | [`fundamental_group_independent_of_basepoint`](../MathBooks/Loops.lean#L1564) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [45](../Year%203/Semester%201/Loops.pdf#page=45) | Lemma | [`induced_identity`](../MathBooks/Loops.lean#L1581) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [45](../Year%203/Semester%201/Loops.pdf#page=45) | Theorem | [`induced_composition`](../MathBooks/Loops.lean#L1599) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [46](../Year%203/Semester%201/Loops.pdf#page=46) | Workshop | [`retract_induced_injective`](../MathBooks/Loops.lean#L1618) | [`induced_identity`](../MathBooks/Loops.lean#L1581), [`induced_composition`](../MathBooks/Loops.lean#L1599) | `Classical.choice`, `Quot.sound`, `propext` |
| [46](../Year%203/Semester%201/Loops.pdf#page=46) | Exercise | [`retract_induced_surjective`](../MathBooks/Loops.lean#L1640) | [`induced_identity`](../MathBooks/Loops.lean#L1581), [`induced_composition`](../MathBooks/Loops.lean#L1599) | `Classical.choice`, `Quot.sound`, `propext` |
| [47](../Year%203/Semester%201/Loops.pdf#page=47) | Exercise | [`graph_and_projection`](../MathBooks/Loops.lean#L1666) | [`retract_induced_injective`](../MathBooks/Loops.lean#L1618), [`retract_induced_surjective`](../MathBooks/Loops.lean#L1640) | `Classical.choice`, `Quot.sound`, `propext` |

### [9. From local sheets to lifted paths](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=9)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [48](../Year%203/Semester%201/Loops.pdf#page=48) | Lemma | [`covering_is_open_and_continuous`](../MathBooks/Loops.lean#L1702) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [49](../Year%203/Semester%201/Loops.pdf#page=49) | Lemma | [`covering_fiber_discrete`](../MathBooks/Loops.lean#L1714) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [49](../Year%203/Semester%201/Loops.pdf#page=49) | Theorem | [`covering_restriction`](../MathBooks/Loops.lean#L1727) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [49](../Year%203/Semester%201/Loops.pdf#page=49) | Lemma | [`onto_restriction`](../MathBooks/Loops.lean#L1740) | — | None |
| [49](../Year%203/Semester%201/Loops.pdf#page=49) | Example | [`angle_cover`](../MathBooks/Loops.lean#L1755) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [50](../Year%203/Semester%201/Loops.pdf#page=50) | Exercise | [`power_cover`](../MathBooks/Loops.lean#L1773) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [50](../Year%203/Semester%201/Loops.pdf#page=50) | Example | [`square_cover`](../MathBooks/Loops.lean#L1785) | [`power_cover`](../MathBooks/Loops.lean#L1773) | `Classical.choice`, `Quot.sound`, `propext` |
| [50](../Year%203/Semester%201/Loops.pdf#page=50) | Lemma | [`unique_path_lift`](../MathBooks/Loops.lean#L1805) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [51](../Year%203/Semester%201/Loops.pdf#page=51) | Exercise | [`half_turn_lift`](../MathBooks/Loops.lean#L1824) | [`agree_at_one_point`](../MathBooks/Loops.lean#L817), [`square_cover`](../MathBooks/Loops.lean#L1785) | `Classical.choice`, `Quot.sound`, `propext` |
| [51](../Year%203/Semester%201/Loops.pdf#page=51) | Lemma | [`half_turn_endpoint`](../MathBooks/Loops.lean#L1847) | [`half_turn_lift`](../MathBooks/Loops.lean#L1824) | `Classical.choice`, `Quot.sound`, `propext` |
| [52](../Year%203/Semester%201/Loops.pdf#page=52) | Theorem | [`unique_homotopy_lift`](../MathBooks/Loops.lean#L1877) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [52](../Year%203/Semester%201/Loops.pdf#page=52) | Theorem | [`lift_deformation`](../MathBooks/Loops.lean#L1894) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [53](../Year%203/Semester%201/Loops.pdf#page=53) | Exercise | [`concatenate_lifts`](../MathBooks/Loops.lean#L1915) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [53](../Year%203/Semester%201/Loops.pdf#page=53) | Workshop | [`covering_injective_on_loops`](../MathBooks/Loops.lean#L1933) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [54](../Year%203/Semester%201/Loops.pdf#page=54) | Exercise | [`covering_endpoint_bijection`](../MathBooks/Loops.lean#L1952) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [54](../Year%203/Semester%201/Loops.pdf#page=54) | Exercise | [`return_test`](../MathBooks/Loops.lean#L1973) | [`covering_endpoint_bijection`](../MathBooks/Loops.lean#L1952) | `Classical.choice`, `Quot.sound`, `propext` |

### [10. Detecting holes and comparing covers](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=10)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [56](../Year%203/Semester%201/Loops.pdf#page=56) | Theorem | [`covering_endpoint_surjective`](../MathBooks/Loops.lean#L2014) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [57](../Year%203/Semester%201/Loops.pdf#page=57) | Lemma | [`monodromy_fixed_iff_induced_range`](../MathBooks/Loops.lean#L2036) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [58](../Year%203/Semester%201/Loops.pdf#page=58) | Lemma | [`induced_range_le_of_lift`](../MathBooks/Loops.lean#L2067) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [59](../Year%203/Semester%201/Loops.pdf#page=59) | Theorem | [`lifting_criterion`](../MathBooks/Loops.lean#L2105) | [`induced_range_le_of_lift`](../MathBooks/Loops.lean#L2067) | `Classical.choice`, `Quot.sound`, `propext` |
| [59](../Year%203/Semester%201/Loops.pdf#page=59) | Example | [`simply_connected_lift`](../MathBooks/Loops.lean#L2120) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [60](../Year%203/Semester%201/Loops.pdf#page=60) | Exercise | [`simple_base_homeomorphism`](../MathBooks/Loops.lean#L2138) | [`covering_endpoint_surjective`](../MathBooks/Loops.lean#L2014) | `Classical.choice`, `Quot.sound`, `propext` |
| [61](../Year%203/Semester%201/Loops.pdf#page=61) | Exercise | [`covering_with_section`](../MathBooks/Loops.lean#L2171) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [61](../Year%203/Semester%201/Loops.pdf#page=61) | Example | [`no_continuous_square_root`](../MathBooks/Loops.lean#L2191) | [`covering_with_section`](../MathBooks/Loops.lean#L2171), [`square_cover`](../MathBooks/Loops.lean#L1785) | `Classical.choice`, `Quot.sound`, `propext` |
| [62](../Year%203/Semester%201/Loops.pdf#page=62) | Theorem | [`universal_pair`](../MathBooks/Loops.lean#L2210) | [`simply_connected_lift`](../MathBooks/Loops.lean#L2120), [`inverse_lifts`](../MathBooks/Loops.lean#L914) | `Classical.choice`, `Quot.sound`, `propext` |
| [62](../Year%203/Semester%201/Loops.pdf#page=62) | Definition | [`deckEvaluation`](../MathBooks/Loops.lean#L2227) | — | `Quot.sound`, `propext` |
| [62](../Year%203/Semester%201/Loops.pdf#page=62) | Workshop | [`deck_evaluation_injective`](../MathBooks/Loops.lean#L2241) | [`deckEvaluation`](../MathBooks/Loops.lean#L2227) | `Classical.choice`, `Quot.sound`, `propext` |
| [63](../Year%203/Semester%201/Loops.pdf#page=63) | Exercise | [`universal_deck_evaluation_surjective`](../MathBooks/Loops.lean#L2261) | [`deckEvaluation`](../MathBooks/Loops.lean#L2227), [`universal_pair`](../MathBooks/Loops.lean#L2210) | `Classical.choice`, `Quot.sound`, `propext` |
| [63](../Year%203/Semester%201/Loops.pdf#page=63) | Theorem | [`universal_deck_evaluation_bijective`](../MathBooks/Loops.lean#L2281) | [`deckEvaluation`](../MathBooks/Loops.lean#L2227), [`deck_evaluation_injective`](../MathBooks/Loops.lean#L2241), [`universal_deck_evaluation_surjective`](../MathBooks/Loops.lean#L2261) | `Classical.choice`, `Quot.sound`, `propext` |

### [11. The disk and the torus](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=11)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [65](../Year%203/Semester%201/Loops.pdf#page=65) | Definition | [`circle_fundamental_group`](../MathBooks/Loops.lean#L2319) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [65](../Year%203/Semester%201/Loops.pdf#page=65) | Lemma | [`circle_not_retract_of_simply_connected`](../MathBooks/Loops.lean#L2334) | [`circle_fundamental_group`](../MathBooks/Loops.lean#L2319), [`retract_induced_injective`](../MathBooks/Loops.lean#L1618) | `Classical.choice`, `Quot.sound`, `propext` |
| [66](../Year%203/Semester%201/Loops.pdf#page=66) | Abbreviation | [`Disk`](../MathBooks/Loops.lean#L2361) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [66](../Year%203/Semester%201/Loops.pdf#page=66) | Definition | [`circle_inclusion`](../MathBooks/Loops.lean#L2363) | [`Disk`](../MathBooks/Loops.lean#L2361) | `Classical.choice`, `Quot.sound`, `propext` |
| [66](../Year%203/Semester%201/Loops.pdf#page=66) | Exercise | [`disk_no_retraction`](../MathBooks/Loops.lean#L2367) | [`Disk`](../MathBooks/Loops.lean#L2361), [`circle_inclusion`](../MathBooks/Loops.lean#L2363), [`circle_not_retract_of_simply_connected`](../MathBooks/Loops.lean#L2334) | `Classical.choice`, `Quot.sound`, `propext` |
| [66](../Year%203/Semester%201/Loops.pdf#page=66) | Definition | [`product_fundamental_group`](../MathBooks/Loops.lean#L2385) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [67](../Year%203/Semester%201/Loops.pdf#page=67) | Definition | [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) | [`product_fundamental_group`](../MathBooks/Loops.lean#L2385), [`circle_fundamental_group`](../MathBooks/Loops.lean#L2319) | `Classical.choice`, `Quot.sound`, `propext` |
| [67](../Year%203/Semester%201/Loops.pdf#page=67) | Workshop | [`torus_winding_classification`](../MathBooks/Loops.lean#L2429) | [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) | `Classical.choice`, `Quot.sound`, `propext` |
| [67](../Year%203/Semester%201/Loops.pdf#page=67) | Exercise | [`torus_loops_commute`](../MathBooks/Loops.lean#L2446) | [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) | `Classical.choice`, `Quot.sound`, `propext` |
| [68](../Year%203/Semester%201/Loops.pdf#page=68) | Example | [`torus_three_turns`](../MathBooks/Loops.lean#L2465) | [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) | `Classical.choice`, `Quot.sound`, `propext` |
| [68](../Year%203/Semester%201/Loops.pdf#page=68) | Theorem | [`homeomorphism_on_loops`](../MathBooks/Loops.lean#L2489) | [`retract_induced_injective`](../MathBooks/Loops.lean#L1618), [`retract_induced_surjective`](../MathBooks/Loops.lean#L1640) | `Classical.choice`, `Quot.sound`, `propext` |
| [69](../Year%203/Semester%201/Loops.pdf#page=69) | Workshop | [`sewn_square_fundamental_group`](../MathBooks/Loops.lean#L2520) | [`GluedSquare`](../MathBooks/Loops.lean#L602), [`sewn_square_is_torus`](../MathBooks/Loops.lean#L754), [`homeomorphism_on_loops`](../MathBooks/Loops.lean#L2489), [`torus_fundamental_group`](../MathBooks/Loops.lean#L2413) | `Classical.choice`, `Quot.sound`, `propext` |

### [12. Free groups and the index of a subgroup](https://aitobit.github.io/math-books/MathBooks/Loops/?chapter=12)

| Page | Role | Declaration | Local references | Axioms |
| ---: | --- | --- | --- | --- |
| [71](../Year%203/Semester%201/Loops.pdf#page=71) | Theorem | [`subgroup_of_free_is_free`](../MathBooks/Loops.lean#L2585) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [72](../Year%203/Semester%201/Loops.pdf#page=72) | Lemma | [`subgroup_has_free_basis`](../MathBooks/Loops.lean#L2597) | [`subgroup_of_free_is_free`](../MathBooks/Loops.lean#L2585) | `Classical.choice`, `Quot.sound`, `propext` |
| [72](../Year%203/Semester%201/Loops.pdf#page=72) | Lemma | [`schreier_generators`](../MathBooks/Loops.lean#L2619) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [72](../Year%203/Semester%201/Loops.pdf#page=72) | Theorem | [`finite_index_subgroup_is_finitely_generated`](../MathBooks/Loops.lean#L2632) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [73](../Year%203/Semester%201/Loops.pdf#page=73) | Lemma | [`finite_index_subgroup_rank_bound`](../MathBooks/Loops.lean#L2646) | — | `Classical.choice`, `Quot.sound`, `propext` |
| [73](../Year%203/Semester%201/Loops.pdf#page=73) | Exercise | [`six_generators_suffice`](../MathBooks/Loops.lean#L2662) | [`schreier_generators`](../MathBooks/Loops.lean#L2619) | `Classical.choice`, `Quot.sound`, `propext` |
| [74](../Year%203/Semester%201/Loops.pdf#page=74) | Workshop | [`erase_first_letter`](../MathBooks/Loops.lean#L2682) | — | `Quot.sound`, `propext` |
| [74](../Year%203/Semester%201/Loops.pdf#page=74) | Exercise | [`second_letter_powers`](../MathBooks/Loops.lean#L2709) | — | `Quot.sound`, `propext` |
| [75](../Year%203/Semester%201/Loops.pdf#page=75) | Exercise | [`first_generator_has_infinite_index`](../MathBooks/Loops.lean#L2737) | [`erase_first_letter`](../MathBooks/Loops.lean#L2682) | `Classical.choice`, `Quot.sound`, `propext` |
