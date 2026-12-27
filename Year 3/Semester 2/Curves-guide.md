# Differential Geometry of Curves and Surfaces

[Start reading](https://aitobit.github.io/math-books/read/curves/) · [PDF](Curves.pdf) · [Verso](https://aitobit.github.io/math-books/MathBooks/Curves/) · [Lean source](../../MathBooks/Curves.lean) · [Study project](../Year3_Study_Project.zip) · [Axiom index](https://aitobit.github.io/math-books/verification/#Curves)

The first thirteen chapters retain the 106 named results of the previous edition. The four concluding chapters take the course from a change of clock to a comparison of two curvature integrals. The index below includes every named proof, including the examples and practice problems. Definitions, illustrations and explanatory prose are outside the count.

## Reading routes

**From speed to shape**  
Follow a particle from the speed measurement to the classification of constant turning.  
[1. Speed and bending](https://aitobit.github.io/math-books/read/curves/1/) → [6. A point on a rolling rim](https://aitobit.github.io/math-books/read/curves/6/) → [14. Distance as a parameter](https://aitobit.github.io/math-books/read/curves/14/) → [15. The turning of a plane curve](https://aitobit.github.io/math-books/read/curves/15/)

**Finding the tangent plane**  
Build the normal, test a defining equation and recover tangent velocities from a regular level.  
[2. Measuring a surface patch](https://aitobit.github.io/math-books/read/curves/2/) → [7. A normal vector with a chosen sign](https://aitobit.github.io/math-books/read/curves/7/) → [8. When a defining equation hides a smooth surface](https://aitobit.github.io/math-books/read/curves/8/) → [13. Turning every kernel vector into a velocity](https://aitobit.github.io/math-books/read/curves/13/)

**Distances on a surface**  
Work from tangent columns to the metric of a sphere or quadric and then to moving coordinates.  
[2. Measuring a surface patch](https://aitobit.github.io/math-books/read/curves/2/) → [9. Area and the spherical grid](https://aitobit.github.io/math-books/read/curves/9/) → [10. Four quadrics and a polar plane](https://aitobit.github.io/math-books/read/curves/10/) → [12. The plane in moving coordinates](https://aitobit.github.io/math-books/read/curves/12/)

**Curvature and geodesics**  
Compare local bending, separation, the polar equations and signed curvature integrals.  
[3. Reading curvature from the normal](https://aitobit.github.io/math-books/read/curves/3/) → [4. Geometry measured within the surface](https://aitobit.github.io/math-books/read/curves/4/) → [5. Focusing in the scalar Jacobi equation](https://aitobit.github.io/math-books/read/curves/5/) → [11. Two measurements of curvature](https://aitobit.github.io/math-books/read/curves/11/) → [12. The plane in moving coordinates](https://aitobit.github.io/math-books/read/curves/12/) → [16. How close can a geodesic come to the axis?](https://aitobit.github.io/math-books/read/curves/16/) → [17. Total curvature on a sphere and a ring torus](https://aitobit.github.io/math-books/read/curves/17/)

## How to verify a claim

Choose a row in the chapter tables. The name opens the formal statement in context. The page number opens its printed proof. The heading opens the reader. Each chapter’s axiom link lists Lean’s transitive dependencies. Check the domain and all hypotheses before applying a result. For instance, the inverse clock is evaluated at distances actually reached and the weighted expression at a pole need not give a curvature value there.

From the repository root, use the toolchain in `lean-toolchain` and the Mathlib revision in `lake-manifest.json`.

~~~sh
lake exe cache get
lake build MathBooks.Curves
lake build
python tools/third_year.py
lake build :literateHtml
~~~

The audit rejects missing declarations and dependencies outside the standard set of `propext`, `Classical.choice` and `Quot.sound`. For a complete local reading site run `python tools/build.py`. After a manuscript edit regenerate the PDF with `python tools/print_courses.py FONT_DIRECTORY Curves`, run `python tools/catalog.py` and, after checking Lean, run `python tools/refresh_curves.py` to rebuild the offline project.

## Chapter and proof index

### [1. Speed and bending](https://aitobit.github.io/math-books/read/curves/1/)

[Start on p. 4](Curves.pdf#page=4) · [Scope on p. 6](Curves.pdf#page=6) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-1)

Use the squared norm even at a zero of the vector field. Distinguish height for a unit vector from a general scalar pairing. Supply the vector-valued zero derivative argument by testing against a difference of values, and explain precisely where regularity is needed.

| Lean statement and proof | PDF page |
|---|---:|
| [`constant_norm_iff`](../../MathBooks/Curves.lean#L109) | [5](Curves.pdf#page=5) |
| [`acceleration_orthogonal`](../../MathBooks/Curves.lean#L134) | [5](Curves.pdf#page=5) |
| [`fixed_height`](../../MathBooks/Curves.lean#L151) | [5](Curves.pdf#page=5) |
| [`positive_radius`](../../MathBooks/Curves.lean#L172) | [6](Curves.pdf#page=6) |
| [`zero_acceleration`](../../MathBooks/Curves.lean#L206) | [6](Curves.pdf#page=6) |

### [2. Measuring a surface patch](https://aitobit.github.io/math-books/read/curves/2/)

[Start on p. 7](Curves.pdf#page=7) · [Scope on p. 9](Curves.pdf#page=9) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-2)

Introduce the Gram matrix, Euclidean dot product and coordinate cross product before use. Derive the sum of squared minors, including the zero-column case, and the graph bound D ≥ 1.

| Lean statement and proof | PDF page |
|---|---:|
| [`metric_value`](../../MathBooks/Curves.lean#L245) | [7](Curves.pdf#page=7) |
| [`gram_cross`](../../MathBooks/Curves.lean#L269) | [8](Curves.pdf#page=8) |
| [`regular_iff_positive`](../../MathBooks/Curves.lean#L286) | [8](Curves.pdf#page=8) |
| [`graph_gram`](../../MathBooks/Curves.lean#L309) | [9](Curves.pdf#page=9) |
| [`graph_regular`](../../MathBooks/Curves.lean#L329) | [9](Curves.pdf#page=9) |

### [3. Reading curvature from the normal](https://aitobit.github.io/math-books/read/curves/3/)

[Start on p. 10](Curves.pdf#page=10) · [Scope on p. 12](Curves.pdf#page=12) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-3)

Separate global orthogonality from derivative data at a single time. Distinguish a general pairing from a signed normal component, and explicitly assume a principal orthonormal basis for the angular formulas.

| Lean statement and proof | PDF page |
|---|---:|
| [`normal_tangent`](../../MathBooks/Curves.lean#L358) | [10](Curves.pdf#page=10) |
| [`normal_pairing`](../../MathBooks/Curves.lean#L375) | [11](Curves.pdf#page=11) |
| [`acceleration_pairing`](../../MathBooks/Curves.lean#L394) | [11](Curves.pdf#page=11) |
| [`bending_bounds`](../../MathBooks/Curves.lean#L424) | [12](Curves.pdf#page=12) |
| [`perpendicular_sum`](../../MathBooks/Curves.lean#L454) | [12](Curves.pdf#page=12) |

### [4. Geometry measured within the surface](https://aitobit.github.io/math-books/read/curves/4/)

[Start on p. 13](Curves.pdf#page=13) · [Scope on p. 15](Curves.pdf#page=15) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-4)

Give the exact two discarded pairings in the projected product rule. Spell out both components of the acceleration test. Parallel fields are an application of the algebraic hypotheses. Construction of a parallel transport operator is outside these results.

| Lean statement and proof | PDF page |
|---|---:|
| [`lengths_and_angles`](../../MathBooks/Curves.lean#L487) | [13](Curves.pdf#page=13) |
| [`tangent_product_rule`](../../MathBooks/Curves.lean#L512) | [14](Curves.pdf#page=14) |
| [`parallel_pairing`](../../MathBooks/Curves.lean#L531) | [14](Curves.pdf#page=14) |
| [`two_components_zero`](../../MathBooks/Curves.lean#L551) | [14](Curves.pdf#page=14) |
| [`straight_geodesic`](../../MathBooks/Curves.lean#L574) | [15](Curves.pdf#page=15) |

### [5. Focusing in the scalar Jacobi equation](https://aitobit.github.io/math-books/read/curves/5/)

[Start on p. 16](Curves.pdf#page=16) · [Scope on p. 19](Curves.pdf#page=19) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-5)

Define scalar solutions, the Wronskian and normalized initial data. Distinguish the assumed geodesic model from the proved scalar consequences. No differentiability of K is used. A zero of the linearized separation by itself is insufficient to identify an intersection of two particular tracks.

| Lean statement and proof | PDF page |
|---|---:|
| [`wronskian_constant`](../../MathBooks/Curves.lean#L610) | [17](Curves.pdf#page=17) |
| [`flat_model`](../../MathBooks/Curves.lean#L630) | [17](Curves.pdf#page=17) |
| [`spherical_derivative`](../../MathBooks/Curves.lean#L645) | [17](Curves.pdf#page=17) |
| [`spherical_model`](../../MathBooks/Curves.lean#L660) | [18](Curves.pdf#page=18) |
| [`spherical_first_zero`](../../MathBooks/Curves.lean#L690) | [18](Curves.pdf#page=18) |
| [`hyperbolic_model`](../../MathBooks/Curves.lean#L722) | [19](Curves.pdf#page=19) |

### [6. A point on a rolling rim](https://aitobit.github.io/math-books/read/curves/6/)

[Start on p. 20](Curves.pdf#page=20) · [Scope on p. 25](Curves.pdf#page=25) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-6)

Explain signed endpoint order, coordinate speed and singular stops. The cycloid uses Euclidean component speed rather than the norm on a product type. The closest-point theorem works in a normed space, and the one-sided counterexample is precisely the scalar exponential. The length calculation now has an explicit prose claim and proof.

| Lean statement and proof | PDF page |
|---|---:|
| [`hasDerivAt_arcLength`](../../MathBooks/Curves.lean#L779) | [21](Curves.pdf#page=21) |
| [`unit_speed_length`](../../MathBooks/Curves.lean#L784) | [21](Curves.pdf#page=21) |
| [`closest_point_orthogonal`](../../MathBooks/Curves.lean#L801) | [21](Curves.pdf#page=21) |
| [`clockwise_unit_circle`](../../MathBooks/Curves.lean#L828) | [22](Curves.pdf#page=22) |
| [`clockwise_circle_trace`](../../MathBooks/Curves.lean#L833) | [22](Curves.pdf#page=22) |
| [`clockwise_orientation`](../../MathBooks/Curves.lean#L858) | [22](Curves.pdf#page=22) |
| [`cycloid_velocity`](../../MathBooks/Curves.lean#L885) | [23](Curves.pdf#page=23) |
| [`cycloid_singular_iff`](../../MathBooks/Curves.lean#L891) | [23](Curves.pdf#page=23) |
| [`cycloid_speed`](../../MathBooks/Curves.lean#L921) | [23](Curves.pdf#page=23) |
| [`cycloid_length_one_turn`](../../MathBooks/Curves.lean#L932) | [24](Curves.pdf#page=24) |
| [`closest_point_exists`](../../MathBooks/Curves.lean#L965) | [24](Curves.pdf#page=24) |
| [`one_sided_escape_counterexample`](../../MathBooks/Curves.lean#L974) | [24](Curves.pdf#page=24) |

### [7. A normal vector with a chosen sign](https://aitobit.github.io/math-books/read/curves/7/)

[Start on p. 26](Curves.pdf#page=26) · [Scope on p. 30](Curves.pdf#page=30) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-7)

State the two cross-product identities explicitly. Supply the missing signs in both nested cross products in the intersection proof. State where a common point, independent normals or a nonzero normal is required.

| Lean statement and proof | PDF page |
|---|---:|
| [`scalar_triple_product`](../../MathBooks/Curves.lean#L1018) | [26](Curves.pdf#page=26) |
| [`reverse_cross`](../../MathBooks/Curves.lean#L1022) | [26](Curves.pdf#page=26) |
| [`combine_cross`](../../MathBooks/Curves.lean#L1025) | [26](Curves.pdf#page=26) |
| [`cross_perpendicular`](../../MathBooks/Curves.lean#L1030) | [26](Curves.pdf#page=26) |
| [`regular_columns_iff_cross_ne_zero`](../../MathBooks/Curves.lean#L1034) | [26](Curves.pdf#page=26) |
| [`paired_cross`](../../MathBooks/Curves.lean#L1054) | [27](Curves.pdf#page=27) |
| [`iterated_cross`](../../MathBooks/Curves.lean#L1058) | [27](Curves.pdf#page=27) |
| [`exercise_plane_basis_orientation`](../../MathBooks/Curves.lean#L1075) | [27](Curves.pdf#page=27) |
| [`exercise_space_basis_orientation`](../../MathBooks/Curves.lean#L1079) | [27](Curves.pdf#page=27) |
| [`plane_normal`](../../MathBooks/Curves.lean#L1102) | [28](Curves.pdf#page=28) |
| [`plane_distance`](../../MathBooks/Curves.lean#L1112) | [28](Curves.pdf#page=28) |
| [`plane_intersection_param`](../../MathBooks/Curves.lean#L1151) | [29](Curves.pdf#page=29) |
| [`intersection_exact`](../../MathBooks/Curves.lean#L1156) | [29](Curves.pdf#page=29) |
| [`line_plane_parallel`](../../MathBooks/Curves.lean#L1199) | [30](Curves.pdf#page=30) |

### [8. When a defining equation hides a smooth surface](https://aitobit.github.io/math-books/read/curves/8/)

[Start on p. 31](Curves.pdf#page=31) · [Scope on p. 34](Curves.pdf#page=34) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-8)

Separate the global continuous graph restriction from the full derivative at one point. Explain both directions of the tangent equation, the zero derivative of squared height, smooth ambient extensions on the bowl, and the difference between a necessary kernel test and a sufficient criterion.

| Lean statement and proof | PDF page |
|---|---:|
| [`graph_derivative`](../../MathBooks/Curves.lean#L1260) | [31](Curves.pdf#page=31) |
| [`tangent_graph_equation`](../../MathBooks/Curves.lean#L1281) | [32](Curves.pdf#page=32) |
| [`level_tangent_in_kernel`](../../MathBooks/Curves.lean#L1306) | [32](Curves.pdf#page=32) |
| [`squared_height_zero`](../../MathBooks/Curves.lean#L1336) | [33](Curves.pdf#page=33) |
| [`squared_height_derivative_zero`](../../MathBooks/Curves.lean#L1339) | [33](Curves.pdf#page=33) |
| [`critical_height`](../../MathBooks/Curves.lean#L1345) | [33](Curves.pdf#page=33) |
| [`flat_chart`](../../MathBooks/Curves.lean#L1350) | [33](Curves.pdf#page=33) |
| [`flat_smooth`](../../MathBooks/Curves.lean#L1356) | [33](Curves.pdf#page=33) |
| [`paraboloid_smooth`](../../MathBooks/Curves.lean#L1372) | [33](Curves.pdf#page=33) |
| [`squared_distance_differential`](../../MathBooks/Curves.lean#L1399) | [34](Curves.pdf#page=34) |
| [`squared_distance_derivative`](../../MathBooks/Curves.lean#L1405) | [34](Curves.pdf#page=34) |

### [9. Area and the spherical grid](https://aitobit.github.io/math-books/read/curves/9/)

[Start on p. 35](Curves.pdf#page=35) · [Scope on p. 38](Curves.pdf#page=38) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-9)

Define parametrized area as the density integral under integrability. Equality of integrands alone does not establish integrability or a surface change-of-variables theorem. Compute the two spherical columns and record their loss of rank.

| Lean statement and proof | PDF page |
|---|---:|
| [`regular_differential_iff`](../../MathBooks/Curves.lean#L1440) | [35](Curves.pdf#page=35) |
| [`graph_area_density`](../../MathBooks/Curves.lean#L1466) | [36](Curves.pdf#page=36) |
| [`graph_area_integral`](../../MathBooks/Curves.lean#L1470) | [36](Curves.pdf#page=36) |
| [`antipodal_preserves_sphere`](../../MathBooks/Curves.lean#L1488) | [36](Curves.pdf#page=36) |
| [`antipodal_involution`](../../MathBooks/Curves.lean#L1491) | [36](Curves.pdf#page=36) |
| [`antipodal_smooth`](../../MathBooks/Curves.lean#L1494) | [36](Curves.pdf#page=36) |
| [`sphere_partial_u`](../../MathBooks/Curves.lean#L1526) | [37](Curves.pdf#page=37) |
| [`sphere_partial_v`](../../MathBooks/Curves.lean#L1534) | [37](Curves.pdf#page=37) |
| [`sphere_metric`](../../MathBooks/Curves.lean#L1542) | [38](Curves.pdf#page=38) |
| [`sphere_velocity`](../../MathBooks/Curves.lean#L1566) | [38](Curves.pdf#page=38) |
| [`sphere_rank_area`](../../MathBooks/Curves.lean#L1576) | [38](Curves.pdf#page=38) |

### [10. Four quadrics and a polar plane](https://aitobit.github.io/math-books/read/curves/10/)

[Start on p. 39](Curves.pdf#page=39) · [Scope on p. 42](Curves.pdf#page=42) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-10)

Explain all four profile substitutions and the effect of the angular sign in F. Distinguish an algebraic identity for arbitrary scales from regular positive-scale patches. The saddle parametrization uses u² for its height and misses negative heights. The hyperboloid formula with c positive reaches only the upper sheet.

| Lean statement and proof | PDF page |
|---|---:|
| [`profile_metric`](../../MathBooks/Curves.lean#L1635) | [40](Curves.pdf#page=40) |
| [`ellipsoid_metric`](../../MathBooks/Curves.lean#L1681) | [40](Curves.pdf#page=40) |
| [`elliptic_paraboloid_metric`](../../MathBooks/Curves.lean#L1691) | [41](Curves.pdf#page=41) |
| [`hyperbolic_paraboloid_metric`](../../MathBooks/Curves.lean#L1700) | [41](Curves.pdf#page=41) |
| [`hyperboloid_metric`](../../MathBooks/Curves.lean#L1709) | [41](Curves.pdf#page=41) |
| [`polar_metric`](../../MathBooks/Curves.lean#L1733) | [42](Curves.pdf#page=42) |

### [11. Two measurements of curvature](https://aitobit.github.io/math-books/read/curves/11/)

[Start on p. 43](Curves.pdf#page=43) · [Scope on p. 46](Curves.pdf#page=46) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-11)

Explain why the metric multiplies the shape matrix on the left. Supply both columns, determinant and trace arguments. Distinguish regular curvature from totalized division at a degenerate metric. Detail the half-turn antiderivatives and perpendicular zero-curvature directions.

| Lean statement and proof | PDF page |
|---|---:|
| [`metric_mul_shape`](../../MathBooks/Curves.lean#L1794) | [44](Curves.pdf#page=44) |
| [`shape_determinant`](../../MathBooks/Curves.lean#L1801) | [44](Curves.pdf#page=44) |
| [`shape_trace`](../../MathBooks/Curves.lean#L1808) | [44](Curves.pdf#page=44) |
| [`gaussian_orientation_reversal`](../../MathBooks/Curves.lean#L1833) | [45](Curves.pdf#page=45) |
| [`mean_orientation_reversal`](../../MathBooks/Curves.lean#L1838) | [45](Curves.pdf#page=45) |
| [`isothermal_mean`](../../MathBooks/Curves.lean#L1843) | [45](Curves.pdf#page=45) |
| [`saddle_slopes`](../../MathBooks/Curves.lean#L1866) | [45](Curves.pdf#page=45) |
| [`saddle_origin_curvatures`](../../MathBooks/Curves.lean#L1875) | [45](Curves.pdf#page=45) |
| [`mean_angular_average_shifted`](../../MathBooks/Curves.lean#L1901) | [46](Curves.pdf#page=46) |
| [`minimal_asymptotic_directions`](../../MathBooks/Curves.lean#L1915) | [46](Curves.pdf#page=46) |

### [12. The plane in moving coordinates](https://aitobit.github.io/math-books/read/curves/12/)

[Start on p. 47](Curves.pdf#page=47) · [Scope on p. 50](Curves.pdf#page=50) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-12)

Separate the geometric computation of the right-hand sides from solving the coefficient systems. Derive the terms of the scalar curvature expression and identify the specific algebraic simplification checked in Lean. Include both mixed terms in the geodesic equations and require a regular chart.

| Lean statement and proof | PDF page |
|---|---:|
| [`christoffel_metric_system`](../../MathBooks/Curves.lean#L1974) | [47](Curves.pdf#page=47) |
| [`christoffel_unique`](../../MathBooks/Curves.lean#L1980) | [48](Curves.pdf#page=48) |
| [`isothermal_christoffel`](../../MathBooks/Curves.lean#L2005) | [48](Curves.pdf#page=48) |
| [`cartesian_christoffel`](../../MathBooks/Curves.lean#L2026) | [48](Curves.pdf#page=48) |
| [`polar_christoffel`](../../MathBooks/Curves.lean#L2029) | [49](Curves.pdf#page=49) |
| [`warped_curvature_formula`](../../MathBooks/Curves.lean#L2068) | [49](Curves.pdf#page=49) |
| [`cartesian_plane_flat`](../../MathBooks/Curves.lean#L2074) | [49](Curves.pdf#page=49) |
| [`polar_plane_flat`](../../MathBooks/Curves.lean#L2077) | [49](Curves.pdf#page=49) |
| [`sphere_warped_curvature`](../../MathBooks/Curves.lean#L2080) | [49](Curves.pdf#page=49) |
| [`polar_geodesic_equations`](../../MathBooks/Curves.lean#L2104) | [50](Curves.pdf#page=50) |

### [13. Turning every kernel vector into a velocity](https://aitobit.github.io/math-books/read/curves/13/)

[Start on p. 51](Curves.pdf#page=51) · [Scope on p. 54](Curves.pdf#page=54) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-13)

State strict differentiability with a two-point limit, completeness and surjectivity. Explain the implicit coordinates and the differential of their inverse. The velocity theorem is local in time, not a global regularity theorem for the level. Verify strict differentiability, surjectivity and the affine equation for the hyperboloid waist.

| Lean statement and proof | PDF page |
|---|---:|
| [`level_chart_preserves_value`](../../MathBooks/Curves.lean#L2171) | [52](Curves.pdf#page=52) |
| [`level_chart_recovers_nearby_points`](../../MathBooks/Curves.lean#L2180) | [52](Curves.pdf#page=52) |
| [`regular_level_velocities`](../../MathBooks/Curves.lean#L2211) | [53](Curves.pdf#page=53) |
| [`waist_plane`](../../MathBooks/Curves.lean#L2255) | [53](Curves.pdf#page=53) |
| [`waist_strict_derivative`](../../MathBooks/Curves.lean#L2267) | [54](Curves.pdf#page=54) |
| [`waist_tangent`](../../MathBooks/Curves.lean#L2273) | [54](Curves.pdf#page=54) |

### [14. Distance as a parameter](https://aitobit.github.io/math-books/read/curves/14/)

[Start on p. 55](Curves.pdf#page=55) · [Scope on p. 58](Curves.pdf#page=58) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-14)

Track oriented endpoints and prove strict monotonicity before using the inverse clock. The unit-speed conclusion is local to the image of the distance map.

| Lean statement and proof | PDF page |
|---|---:|
| [`length_join`](../../MathBooks/Curves.lean#L2322) | [55](Curves.pdf#page=55) |
| [`length_clock_strict`](../../MathBooks/Curves.lean#L2339) | [55](Curves.pdf#page=55) |
| [`time_at_length`](../../MathBooks/Curves.lean#L2349) | [56](Curves.pdf#page=56) |
| [`time_at_length_derivative`](../../MathBooks/Curves.lean#L2367) | [56](Curves.pdf#page=56) |
| [`unit_distance_parameter`](../../MathBooks/Curves.lean#L2388) | [56](Curves.pdf#page=56) |
| [`line_distance`](../../MathBooks/Curves.lean#L2408) | [57](Curves.pdf#page=57) |
| [`clock_speed`](../../MathBooks/Curves.lean#L2428) | [57](Curves.pdf#page=57) |
| [`forward_length`](../../MathBooks/Curves.lean#L2455) | [58](Curves.pdf#page=58) |
| [`backward_length`](../../MathBooks/Curves.lean#L2469) | [58](Curves.pdf#page=58) |

### [15. The turning of a plane curve](https://aitobit.github.io/math-books/read/curves/15/)

[Start on p. 59](Curves.pdf#page=59) · [Scope on p. 63](Curves.pdf#page=63) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-15)

Use coordinate pairs with their Euclidean dot product. The signed turning rate changes under orientation reversal. At nonzero constant curvature the conclusion is containment in a circle with a fixed center.

| Lean statement and proof | PDF page |
|---|---:|
| [`left_frame`](../../MathBooks/Curves.lean#L2523) | [60](Curves.pdf#page=60) |
| [`normal_resolution`](../../MathBooks/Curves.lean#L2527) | [60](Curves.pdf#page=60) |
| [`plane_frenet`](../../MathBooks/Curves.lean#L2545) | [60](Curves.pdf#page=60) |
| [`turn_magnitude`](../../MathBooks/Curves.lean#L2571) | [60](Curves.pdf#page=60) |
| [`circle_turn`](../../MathBooks/Curves.lean#L2587) | [61](Curves.pdf#page=61) |
| [`reverse_coordinate`](../../MathBooks/Curves.lean#L2612) | [61](Curves.pdf#page=61) |
| [`reverse_turn`](../../MathBooks/Curves.lean#L2616) | [61](Curves.pdf#page=61) |
| [`affine_coordinate`](../../MathBooks/Curves.lean#L2645) | [62](Curves.pdf#page=62) |
| [`zero_turn_line`](../../MathBooks/Curves.lean#L2656) | [62](Curves.pdf#page=62) |
| [`constant_turn_center`](../../MathBooks/Curves.lean#L2686) | [63](Curves.pdf#page=63) |
| [`constant_turn_circle`](../../MathBooks/Curves.lean#L2705) | [63](Curves.pdf#page=63) |

### [16. How close can a geodesic come to the axis?](https://aitobit.github.io/math-books/read/curves/16/)

[Start on p. 64](Curves.pdf#page=64) · [Scope on p. 67](Curves.pdf#page=67) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-16)

Pass from the two coordinate equations to the vanishing derivatives of momentum and squared speed. The converse needs a nonzero meridional velocity. The unit circle supplies the obstruction.

| Lean statement and proof | PDF page |
|---|---:|
| [`rotational_equations`](../../MathBooks/Curves.lean#L2750) | [65](Curves.pdf#page=65) |
| [`momentum_energy_at`](../../MathBooks/Curves.lean#L2778) | [65](Curves.pdf#page=65) |
| [`two_first_integrals`](../../MathBooks/Curves.lean#L2801) | [66](Curves.pdf#page=66) |
| [`turning_criterion`](../../MathBooks/Curves.lean#L2829) | [66](Curves.pdf#page=66) |
| [`excluded_cap`](../../MathBooks/Curves.lean#L2847) | [66](Curves.pdf#page=66) |
| [`recover_radial`](../../MathBooks/Curves.lean#L2869) | [67](Curves.pdf#page=67) |
| [`circular_obstruction`](../../MathBooks/Curves.lean#L2876) | [67](Curves.pdf#page=67) |

### [17. Total curvature on a sphere and a ring torus](https://aitobit.github.io/math-books/read/curves/17/)

[Start on p. 68](Curves.pdf#page=68) · [Scope on p. 71](Curves.pdf#page=71) · [Axioms](https://aitobit.github.io/math-books/verification/#Curves-17)

Compare the sphere and the ring torus. The calculation of a signed full-turn integral at a collapsed parallel uses the weight. The general Gauss–Bonnet theorem lies outside this computation.

| Lean statement and proof | PDF page |
|---|---:|
| [`curvature_weight`](../../MathBooks/Curves.lean#L2920) | [68](Curves.pdf#page=68) |
| [`sphere_weight_all`](../../MathBooks/Curves.lean#L2937) | [69](Curves.pdf#page=69) |
| [`sphere_total`](../../MathBooks/Curves.lean#L2943) | [69](Curves.pdf#page=69) |
| [`sphere_grid_area`](../../MathBooks/Curves.lean#L2951) | [69](Curves.pdf#page=69) |
| [`ring_metric`](../../MathBooks/Curves.lean#L2982) | [70](Curves.pdf#page=70) |
| [`ring_positive`](../../MathBooks/Curves.lean#L2992) | [70](Curves.pdf#page=70) |
| [`ring_derivatives`](../../MathBooks/Curves.lean#L2995) | [70](Curves.pdf#page=70) |
| [`ring_formula`](../../MathBooks/Curves.lean#L3015) | [70](Curves.pdf#page=70) |
| [`ring_signs`](../../MathBooks/Curves.lean#L3019) | [70](Curves.pdf#page=70) |
| [`ring_band`](../../MathBooks/Curves.lean#L3043) | [71](Curves.pdf#page=71) |
| [`ring_total`](../../MathBooks/Curves.lean#L3052) | [71](Curves.pdf#page=71) |
