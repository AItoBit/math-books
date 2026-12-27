# Differential Equations and Boundary Data

[Read the book](https://aitobit.github.io/math-books/read/equations/) · [Printable edition](Equations.pdf) · [Study offline](../Year3_Study_Project.zip) · [Lean dependencies](https://aitobit.github.io/math-books/verification/#Equations)

## Finding the mathematics behind a proof

Each row links an English statement or task to the exact Lean declarations that discharge it. Read the English proof directly below its statement. When one exercise asks several questions, the row lists all the relevant declarations in source order. The chapter links open the printed starting page.

The count includes named lemmas and theorems only. Definitions, modeling assumptions, diagrams and explanatory steps are outside the count. The local existence theorem uses the Picard–Lindelöf results in Mathlib. The integral arguments use the fundamental theorem of calculus and the half-line exponential integral.

### Three ways to use the book

- **First reading.** Start with 1–3, then try the coefficient calculation in 5 and the singular implicit step in 8. Read 9, the last workshop of 14 and 17–19 in that order.
- **Boundary data.** Compare 3, 7, 10 and 11. In 18 decide which second observations are compatible before calculating a velocity.
- **Models.** Follow 1, 2, 12, 13 and 16. In 19 identify the exact time at which the explicit formula stops being a solution.

## 1. Affine initial data

[PDF page 4](Equations.pdf#page=4) · [Reader](https://aitobit.github.io/math-books/read/equations/1/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=1) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/1)

An affine equation on ℝ has a unique trajectory through every point. The case a = 0 uses a line.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 1.1 | For nonzero a the slope is a(y − c), and the only constant solution has height c. | [`affine_slope`](../../MathBooks/Equations.lean#L90), [`affine_equilibrium`](../../MathBooks/Equations.lean#L94) |
| Theorem 1.2 | The candidate takes its initial value, and for nonzero a it solves the equation. Lean gives b / 0 the value zero, so the first test alone can be made for every a. When a = 0 the differential equation must be checked separately. | [`affine_initial_value`](../../MathBooks/Equations.lean#L114), [`affine_solution`](../../MathBooks/Equations.lean#L118) |
| Theorem 1.3 | Equal initial data force two solutions to coincide, including when a vanishes. Consequently the formula gives the unique solution for nonzero a. | [`affine_solution_unique`](../../MathBooks/Equations.lean#L139), [`affine_ivp`](../../MathBooks/Equations.lean#L155) |
| Exercise 1.4 | Solve the omitted case a = 0 for arbitrary initial data. | [`constant_slope_ivp`](../../MathBooks/Equations.lean#L172) |

## 2. Integrating factors and logistic dynamics

[PDF page 7](Equations.pdf#page=7) · [Reader](https://aitobit.github.io/math-books/read/equations/2/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=2) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/2)

The multiplier identity is pointwise. The positive denominator proof for the logistic curve assumes c ≥ 0. Its limit as t tends to infinity uses r > 0.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 2.1 | If both y′ + py = q and A′ = p hold at t, then the derivative of exp(A)y at t is exp(A)q. | [`integrating_factor_identity`](../../MathBooks/Equations.lean#L195) |
| Example 2.2 | For logistic growth the slope at population P is rP(1 − P/K). For nonzero r and K its zeros are precisely 0 and K. | [`logistic_equilibria`](../../MathBooks/Equations.lean#L209) |
| Workshop 2.3 | Suppose r and K are positive. Determine the direction of motion for positive populations on either side of K. | [`logistic_positive_between`](../../MathBooks/Equations.lean#L229), [`logistic_negative_above`](../../MathBooks/Equations.lean#L233) |
| Example 2.4 | For K positive and c nonnegative, the logistic profile K / (1 + c exp(−rt)) starts at K/(1 + c) and satisfies the population equation at every time. For r positive it converges to K. | [`logistic_curve`](../../MathBooks/Equations.lean#L253), [`logistic_limit`](../../MathBooks/Equations.lean#L268) |

## 3. Forcing and linear combinations

[PDF page 9](Equations.pdf#page=9) · [Reader](https://aitobit.github.io/math-books/read/equations/3/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=3) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/3)

The functions p and q are shared by both motions. A real root supplies one mode.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Theorem 3.1 | A linear combination of two solutions is a solution with the same combination of their forcings, provided the coefficients p and q agree. | [`superposition`](../../MathBooks/Equations.lean#L299) |
| Exercise 3.2 | Take two solutions with identical p, q and forcing g. Which equation describes their error? | [`difference_of_particular_solutions`](../../MathBooks/Equations.lean#L316) |
| Example 3.3 | For constant p and q, a real root r of r² + pr + q = 0 produces the free motion exp(rt), with velocity r exp(rt). | [`characteristic_root_solution`](../../MathBooks/Equations.lean#L333) |

## 4. Derivatives of arbitrary order

[PDF page 11](Equations.pdf#page=11) · [Reader](https://aitobit.github.io/math-books/read/equations/4/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=4) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/4)

The equation uses precisely n derivative links. The particular exponential requires a nonzero characteristic value.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 4.1 | The derivative of each exponential entry is the next one. | [`exponential_jet_derivative`](../../MathBooks/Equations.lean#L373) |
| Theorem 4.2 | For constant coefficients aᵢ let D(r) be r to the power n plus the sum of aᵢ times r to the power i. A zero of D gives a homogeneous exponential solution. | [`higher_characteristic_root`](../../MathBooks/Equations.lean#L389) |
| Exercise 4.3 | Find a particular solution for forcing b exp(rt) if D(r) is nonzero. | [`exponential_forcing`](../../MathBooks/Equations.lean#L409) |

## 5. Formal series

[PDF page 13](Equations.pdf#page=13) · [Reader](https://aitobit.github.io/math-books/read/equations/5/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=5) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/5)

The recurrence is an equivalence of formal series. No radius of convergence is claimed.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 5.1 | The coefficient of degree n after one derivative is (n + 1)aₙ₊₁. After two derivatives it is (n + 2)(n + 1)aₙ₊₂. | [`formal_derivative_coeff`](../../MathBooks/Equations.lean#L447), [`formal_second_derivative_coeff`](../../MathBooks/Equations.lean#L451) |
| Workshop 5.2 | Characterize every formal solution of y″ + y = 0 by a recurrence. | [`harmonic_series_iff`](../../MathBooks/Equations.lean#L470) |
| Exercise 5.3 | Suppose a formal harmonic solution has a₀ = 1 and a₁ = 0. Determine a₂, a₃ and a₄ without referring to a trigonometric series. | [`harmonic_prefix`](../../MathBooks/Equations.lean#L493) |

## 6. Laplace transforms

[PDF page 15](Equations.pdf#page=15) · [Reader](https://aitobit.github.io/math-books/read/equations/6/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=6) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/6)

The shift holds for Lean’s total integrals. Separate results establish integrability of the two test signals on the stated ranges.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 6.1 | At a common parameter where both products are integrable, the transform of a sum equals the sum of transforms. | [`laplace_add`](../../MathBooks/Equations.lean#L525) |
| Theorem 6.2 | Multiplying a signal by exp(at) shifts the parameter from s to s − a. | [`laplace_frequency_shift`](../../MathBooks/Equations.lean#L538) |
| Exercise 6.3 | Transform the constant signal one for positive s, then exp(at) for s greater than a. | [`laplace_one`](../../MathBooks/Equations.lean#L558), [`laplace_exponential`](../../MathBooks/Equations.lean#L561) |
| Lemma 6.4 | The constant signal is transformable for s positive, and exp(at) is transformable for s greater than a. | [`laplace_one_integrable`](../../MathBooks/Equations.lean#L577), [`laplace_exponential_integrable`](../../MathBooks/Equations.lean#L581) |

## 7. Vector systems

[PDF page 17](Equations.pdf#page=17) · [Reader](https://aitobit.github.io/math-books/read/equations/7/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=7) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/7)

The index type is finite. The zero vector satisfies the mode formula but does not qualify as an eigenvector.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 7.1 | For a common matrix, linear combinations combine forcings with the same weights. In particular two solutions with identical forcing differ by a free solution. | [`system_superposition`](../../MathBooks/Equations.lean#L610), [`difference_of_solutions`](../../MathBooks/Equations.lean#L620) |
| Exercise 7.2 | Given a constant matrix with Av = rv, construct a free solution starting at v. | [`real_eigenmode`](../../MathBooks/Equations.lean#L640) |

## 8. Numerical updates

[PDF page 19](Equations.pdf#page=19) · [Reader](https://aitobit.github.io/math-books/read/equations/8/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=8) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/8)

These multipliers apply to the scalar test equation. The singular implicit step is a relation.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Theorem 8.1 | On y′ = ay the nth forward value is (1 + ha) raised to n times y₀. Backward Euler requires the next value y/(1 − ha) when that denominator is nonzero. Heun multiplies by 1 + ha + (ha)²/2. | [`euler_linear_iterates`](../../MathBooks/Equations.lean#L686), [`backward_euler_linear`](../../MathBooks/Equations.lean#L696), [`heun_linear`](../../MathBooks/Equations.lean#L703) |
| Exercise 8.2 | For a negative and h positive find exactly when the forward multiplier has magnitude less than one. | [`euler_stability_interval`](../../MathBooks/Equations.lean#L719) |
| Example 8.3 | With a = −4 and h = 1/2 the forward method alternates signs for any nonzero starting value and preserves zero. | [`alternating_steps`](../../MathBooks/Equations.lean#L736) |
| Workshop 8.4 | For the backward step let ha = 1. Which starting values allow a next value? When it exists, is the next value determined? | [`backward_singular`](../../MathBooks/Equations.lean#L753) |

## 9. Energy

[PDF page 22](Equations.pdf#page=22) · [Reader](https://aitobit.github.io/math-books/read/equations/9/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=9) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/9)

The comparison bound requires a positive lower coefficient. Dissipation requires nonnegative damping.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Theorem 9.1 | If V has nonpositive derivative then it is nonincreasing. If also mR ≤ V everywhere and V(0) ≤ MR(0), with m positive, then R(t) ≤ MR(0)/m for nonnegative t. | [`lyapunov_nonincrease`](../../MathBooks/Equations.lean#L773), [`lyapunov_quadratic_bound`](../../MathBooks/Equations.lean#L778) |
| Example 9.2 | A damped pendulum with x′ = v and v′ = −k sin x − dv has energy v²/2 + k(1 − cos x). Its derivative is −dv². The derivative formula is pointwise for any real k and d. Nonnegative damping makes the energy nonincreasing. | [`pendulum_energy_derivative`](../../MathBooks/Equations.lean#L795) |
| Workshop 9.3 | In the plane set R = x² + y² and take velocities x + y − xR and −x + y − yR. Compute x times the first velocity plus y times the second, then find a trajectory on the unit circle. | [`radial_identity`](../../MathBooks/Equations.lean#L817), [`unit_circle_trajectory`](../../MathBooks/Equations.lean#L821) |
| Corollary 9.4 | Along any pendulum motion with nonnegative damping the energy at a later time is at most its value at an earlier time. | [`pendulum_dissipation`](../../MathBooks/Equations.lean#L843) |

## 10. Heat flow

[PDF page 24](Equations.pdf#page=24) · [Reader](https://aitobit.github.io/math-books/read/equations/10/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=10) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/10)

The sine construction gives a classical solution satisfying the initial values and endpoints. It treats a single frequency at a time.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 10.1 | When L is nonzero this sine mode vanishes at 0 and L. For any frequency k its first derivative is k cos(kx), and its second is −k² sin(kx). | [`sine_mode_endpoints`](../../MathBooks/Equations.lean#L876), [`sine_derivatives`](../../MathBooks/Equations.lean#L880) |
| Theorem 10.2 | Multiplying sin(kx) by exp(−κk²t) solves the heat equation. | [`heat_separated_sine`](../../MathBooks/Equations.lean#L900) |
| Exercise 10.3 | Solve the zero-endpoint problem on a wire of positive length for one initial sine mode. | [`heat_dirichlet_mode`](../../MathBooks/Equations.lean#L938) |

## 11. Flux and boundary data

[PDF page 26](Equations.pdf#page=26) · [Reader](https://aitobit.github.io/math-books/read/equations/11/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=11) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/11)

Each Robin pair is nondegenerate. A vanishing weighted integral does not require the weight to be positive.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 11.1 | For two value and flux pairs satisfying the same Robin condition, uV − Uv = 0. | [`robin_boundary_pairing`](../../MathBooks/Equations.lean#L979) |
| Theorem 11.2 | Take solutions with common p, q and r, parameters λ₁ and λ₂, and forcings f and g. The change in uV − Uv from a to b is the integral of (λ₁ − λ₂)ruv + fv − ug, assuming this expression is interval integrable. | [`lagrange_identity`](../../MathBooks/Equations.lean#L997) |
| Corollary 11.3 | For zero forcing and different parameters, if the determinant vanishes at each endpoint and ruv is interval integrable, the weighted integral of uv is zero. | [`weighted_eigenfunctions_orthogonal`](../../MathBooks/Equations.lean#L1021) |
| Workshop 11.4 | Prove the same conclusion for common Robin conditions, allowing different coefficients at the two ends. | [`robin_eigenfunctions_orthogonal`](../../MathBooks/Equations.lean#L1050) |

## 12. Direction fields

[PDF page 29](Equations.pdf#page=29) · [Reader](https://aitobit.github.io/math-books/read/equations/12/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=12) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/12)

The long-time classifications are for affine vector fields, with the initial time fixed at zero.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Exercise 12.1 | Reduce y′ = ay − b to a homogeneous equation by shifting height. Can one recover every solution by adding a constant to a homogeneous one? Repeat for y′ = −ay + b. | [`subtract_center`](../../MathBooks/Equations.lean#L1083), [`shift_condition`](../../MathBooks/Equations.lean#L1090), [`track_ivp`](../../MathBooks/Equations.lean#L1103), [`every_track`](../../MathBooks/Equations.lean#L1113), [`reverse_signs`](../../MathBooks/Equations.lean#L1120) |
| Lemma 12.2 | The position relative to the equilibrium has the sign of the initial displacement. A negative rate attracts every solution. A positive rate takes positive displacements to positive infinity and negative ones to negative infinity. Zero displacement always gives the horizontal line. | [`track_sides`](../../MathBooks/Equations.lean#L1136), [`attraction`](../../MathBooks/Equations.lean#L1149), [`repulsion_above`](../../MathBooks/Equations.lean#L1158), [`repulsion_below`](../../MathBooks/Equations.lean#L1164) |
| Exercise 12.3 | Describe the fields and long-run behavior for slopes 3 − 2y, 2y − 3, −1 − 2y and 1 + 2y, in that order. Include all initial heights u. | [`four_fields`](../../MathBooks/Equations.lean#L1186), [`inward_field`](../../MathBooks/Equations.lean#L1191), [`outward_field`](../../MathBooks/Equations.lean#L1198) |
| Workshop 12.4 | Design a field that attracts every solution to 2/3 and one in which all solutions except the horizontal one diverge from 2. | [`prescribed_attractor`](../../MathBooks/Equations.lean#L1223), [`prescribed_repeller`](../../MathBooks/Equations.lean#L1228) |

## 13. Parameter recovery

[PDF page 33](Equations.pdf#page=33) · [Reader](https://aitobit.github.io/math-books/read/equations/13/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=13) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/13)

Extinction stops the physical interpretation. A zero temperature contrast has no unique halving time.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Exercise 13.1 | Model a population by p′ = p/2 − 450, with time in months. When does a population of 850 vanish? Give the answer for every start u strictly between 0 and 900. Find the start that yields exactly a year. | [`population_law`](../../MathBooks/Equations.lean#L1252), [`extinction_iff`](../../MathBooks/Equations.lean#L1259), [`extinction_positive`](../../MathBooks/Equations.lean#L1275), [`extinction_850`](../../MathBooks/Equations.lean#L1279), [`twelve_month_start`](../../MathBooks/Equations.lean#L1284) |
| Lemma 13.2 | For nonzero d the displacement of track(−r,c,d) equals d/2 at time t exactly when rt = log 2. | [`half_contrast`](../../MathBooks/Equations.lean#L1305) |
| Exercise 13.3 | A sample obeys Q′ = −rQ. Its initial 100 milligrams fall to 82.04 after one week. Determine the rate, the entire trajectory and the half-life. Does the product of rate and half-life depend on the initial mass? | [`sample_model`](../../MathBooks/Equations.lean#L1331), [`observed_rate`](../../MathBooks/Equations.lean#L1337), [`sample_half_life`](../../MathBooks/Equations.lean#L1349) |
| Workshop 13.4 | With fixed room temperature c and k positive, solve u′ = −k(u − c) for u(0) = v. When does the initial contrast halve? | [`cooling`](../../MathBooks/Equations.lean#L1373), [`cooling_half`](../../MathBooks/Equations.lean#L1380) |
| Lemma 13.5 | The one-year starting population lies strictly between zero and 900. | [`annual_start_range`](../../MathBooks/Equations.lean#L1393) |

## 14. Substitution tests

[PDF page 37](Equations.pdf#page=37) · [Reader](https://aitobit.github.io/math-books/read/equations/14/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=14) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/14)

The logarithmic and inverse-square tests use t > 0. The Gaussian trajectory is classified in Chapter 17.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Exercise 14.1 | Check exp(t) and cosh(t) for y″ − y = 0. Check exp(−3t) and exp(t) for y″ + 2y′ − 3y = 0. Does 3t + t² satisfy ty′ − y = t² even at zero? | [`exp_free`](../../MathBooks/Equations.lean#L1418), [`cosh_free`](../../MathBooks/Equations.lean#L1423), [`two_free_rates`](../../MathBooks/Equations.lean#L1428), [`polynomial_check`](../../MathBooks/Equations.lean#L1434) |
| Exercise 14.2 | Check t/3 and exp(−t) + t/3 in y⁽⁴⁾ + 4y‴ + 3y = t. | [`fourth_chain`](../../MathBooks/Equations.lean#L1452) |
| Exercise 14.3 | Test 1/t² and log(t)/t² against t²y″ + 5ty′ + 4y = 0 for t positive. | [`logarithmic_pair`](../../MathBooks/Equations.lean#L1478) |
| Workshop 14.4 | Let I(t) be the integral of exp(−s²) from 0 to t. Check that exp(t²)(I(t)+1) satisfies y′ − 2ty = 1. | [`gauss_derivative`](../../MathBooks/Equations.lean#L1514), [`forced_gaussian`](../../MathBooks/Equations.lean#L1521) |

## 15. Admissible rates

[PDF page 40](Equations.pdf#page=40) · [Reader](https://aitobit.github.io/math-books/read/equations/15/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=15) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/15)

Exhaustion is over real exponential or power candidates. Powers are tested on the positive half-line.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Exercise 15.1 | Find every real r for which exp(rt) solves each of y′ + 2y = 0, y″ + y′ − 6y = 0 and y‴ − 3y″ + 2y′ = 0. | [`first_rate`](../../MathBooks/Equations.lean#L1549), [`second_rates`](../../MathBooks/Equations.lean#L1560), [`third_rates`](../../MathBooks/Equations.lean#L1573) |
| Lemma 15.2 | On positive t the power y = tʳ has derivatives r tʳ⁻¹ and r(r − 1)tʳ⁻². Its Euler residual t²y″ + pty′ + qy equals (r(r − 1) + pr + q)tʳ. | [`power_derivatives`](../../MathBooks/Equations.lean#L1598), [`euler_factor`](../../MathBooks/Equations.lean#L1605), [`euler_criterion`](../../MathBooks/Equations.lean#L1611) |
| Workshop 15.3 | Classify the powers for (p,q) = (4,2) and (−4,4). | [`falling_powers`](../../MathBooks/Equations.lean#L1633), [`rising_powers`](../../MathBooks/Equations.lean#L1638) |

## 16. Waves and mechanics

[PDF page 43](Equations.pdf#page=43) · [Reader](https://aitobit.github.io/math-books/read/equations/16/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=16) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/16)

The mathematical balance laws start from physical assumptions. A clamped trajectory illustrates why cancelling velocity can fail.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Exercise 16.1 | For the heat equation uₜ = α²uₓₓ, test a sine with frequency λ whose amplitude is exp(−α²λ²t). What does frequency one give? | [`heat_trials`](../../MathBooks/Equations.lean#L1657) |
| Exercise 16.2 | Verify the wave equation uₜₜ = a²uₓₓ for the standing wave sin(kx) sin(kat) and the travelling wave sin(x − at). | [`affine_sine_second`](../../MathBooks/Equations.lean#L1688), [`standing_wave`](../../MathBooks/Equations.lean#L1697), [`moving_wave`](../../MathBooks/Equations.lean#L1707) |
| Workshop 16.3 | A point mass m swings at distance L from a pivot. Assume m and L positive and let θ be measured from the downward vertical. Derive the equation of motion by tangential balance, torque and conservation of energy. Identify the extra condition needed by the last argument. | [`tangent_force`](../../MathBooks/Equations.lean#L1746), [`tangential_balance`](../../MathBooks/Equations.lean#L1750), [`angular_momentum`](../../MathBooks/Equations.lean#L1755), [`moment_balance`](../../MathBooks/Equations.lean#L1758), [`mechanical_energy`](../../MathBooks/Equations.lean#L1763), [`energy_test`](../../MathBooks/Equations.lean#L1772), [`resting_counterexample`](../../MathBooks/Equations.lean#L1779) |
| Example 16.4 | A clamp keeps the pendulum fixed at angle π/2. Its angular velocity and acceleration vanish at every time and its energy is constant. With positive gravity and length the free equation fails at every time. | [`clamped_motion`](../../MathBooks/Equations.lean#L1794) |

## 17. Linear response

[PDF page 47](Equations.pdf#page=47) · [Reader](https://aitobit.github.io/math-books/read/equations/17/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=17) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/17)

Continuous p and q give existence on ℝ. The uniqueness proof needs only continuity of p, and compares solutions with the same forcing.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 17.1 | The accumulation of a continuous rate has that rate as its derivative. The accumulated rate is zero at the starting time. | [`accumulation_derivative`](../../MathBooks/Equations.lean#L1835), [`accumulation_start`](../../MathBooks/Equations.lean#L1840) |
| Theorem 17.2 | For continuous p and q the response with initial reading b at a is exp(−P(t)) times the sum of b and the integral of exp(P(s))q(s) from a to t. It satisfies both y(a) = b and y′ = q − py everywhere. | [`response_start`](../../MathBooks/Equations.lean#L1856), [`response_derivative`](../../MathBooks/Equations.lean#L1859) |
| Lemma 17.3 | Two solutions for the same p and q agreeing at a are equal everywhere. For this step only p must be continuous. | [`linear_unique`](../../MathBooks/Equations.lean#L1887) |
| Corollary 17.4 | For continuous rates, every pair of real data a and b selects exactly one solution on the whole real line. | [`linear_ivp`](../../MathBooks/Equations.lean#L1912) |
| Workshop 17.5 | Return to the Gaussian integral in Chapter 14. Determine every solution of y′ − 2ty = 1 with y(0) = 1. Can a second solution share these data? | [`gaussian_classification`](../../MathBooks/Equations.lean#L1933) |

## 18. Boundary resonance

[PDF page 50](Equations.pdf#page=50) · [Reader](https://aitobit.github.io/math-books/read/equations/18/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=18) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/18)

Unit angular frequency and zero initial displacement are fixed. Admissibility is equivalent to the scalar equation in the unknown initial velocity.

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Lemma 18.1 | For each initial velocity c the pair c sin t and c cos t is a motion starting from zero with velocity c. | [`launch`](../../MathBooks/Equations.lean#L1974) |
| Theorem 18.2 | Any two motions have constant squared distance in the plane of displacement and velocity. In particular equal initial positions and velocities force identical motions. | [`motion_distance`](../../MathBooks/Equations.lean#L1991), [`motion_unique`](../../MathBooks/Equations.lean#L2003) |
| Theorem 18.3 | The paths with the two prescribed readings are exactly the functions y(t) = c sin t for which c sin L = b. | [`pinned_iff`](../../MathBooks/Equations.lean#L2028) |
| Exercise 18.4 | Recover the entire path when sin L is nonzero. Prove uniqueness among all admissible paths, including those given without a formula. | [`pinned_regular`](../../MathBooks/Equations.lean#L2050) |
| Workshop 18.5 | The camera takes its second photograph at a zero of sine. Which readings are possible? At time π, exhibit two distinct paths for the compatible reading, and decide whether the camera could record y(π) = 1. | [`pinned_resonance`](../../MathBooks/Equations.lean#L2076), [`half_turn`](../../MathBooks/Equations.lean#L2085) |

## 19. Local existence

[PDF page 54](Equations.pdf#page=54) · [Reader](https://aitobit.github.io/math-books/read/equations/19/) · [Verso](https://aitobit.github.io/math-books/MathBooks/Equations/?chapter=19) · [Practice](https://aitobit.github.io/math-books/study/Year3/#Equations/19)

Local solutions agree near the initial time. The reciprocal example rules out a global solution on ℝ through (0, 1).

| Item | English statement or task | Lean declarations |
| --- | --- | --- |
| Theorem 19.1 | Suppose F is continuously differentiable in a neighborhood of b. There is a local solution through (a,b). Every other local solution through the same point agrees with it on a possibly smaller neighborhood of a. | [`local_flow`](../../MathBooks/Equations.lean#L2146) |
| Example 19.2 | Consider y′ = y² with y(0) = 1. The curve 1/(1 − t) solves the equation at every time other than one, and in particular on the whole interval t less than one containing the initial time. | [`reciprocal_branch`](../../MathBooks/Equations.lean#L2173) |
| Exercise 19.3 | A failed trial formula might leave room for a different global solution. Suppose y is any global solution with the given data. Show that w(t) = (1 − t)y(t) − 1 has derivative y(t)w(t) and starts at zero. | [`defect_law`](../../MathBooks/Equations.lean#L2197) |
| Workshop 19.4 | Decide whether a different global solution can get past time one. | [`no_global_square`](../../MathBooks/Equations.lean#L2224) |

## Reproducing the checks

The [build guide](../README.md#rebuilding-differential-equations) explains how to regenerate the printed and offline editions. The full project runs Lean with Verso enabled. The Year 3 audit checks the transitive axiom dependencies of each declaration. It also rejects anonymous results and unfinished proofs.

Source SHA-256   `9498ca44a6e25184732943935e087b9c84c5650a564ae3cefa0db6cf3c7d6d9c`

PDF SHA-256   `e503f7e45cbb2b9e73fe9c4ae9edb0a93da71a7311cd2c40f996b3152c708997`
