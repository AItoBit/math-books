module

public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.NumericalError

noncomputable section

/-!
# Numerical Analysis · Algorithms and Certificates

December 2026 · AItoBit Mathematics Series · Undergraduate

Numerical analysis asks how information about an exact problem survives
the approximations made by an algorithm. In this book every method comes
with a statement explaining what has been preserved, how an error enters,
or what a computed quantity certifies. The source pairs each mathematical
argument and worked exercise with a Lean 4 declaration.

Prerequisites are single-variable calculus, elementary linear algebra,
finite sums, and induction. No prior knowledge of Lean is required for
the written course. When reading the code, a colon assigns a type to a
parameter, an arrow denotes a function or implication, and a theorem
declaration must include a proof checked by the kernel.

**Reading routes.** For a first numerical analysis course, follow the
twelve chapters in order. For scalar approximation, read Chapters 1–6.
For numerical linear algebra, read Chapters 1 and 7–9. For time integration,
read Chapters 1–2 and 10–12.

**Conventions.** Scalars are real unless a theorem displays a different
type. Rational examples use exact arithmetic. Step indices start at zero.
Absolute value measures scalar error. Operators on pairs stand for two
component models and every claim specifies the space it concerns.

Each chapter begins with the applicable model. The prose proof explains the
mathematical steps, while the listing records the same statement precisely.
Try each exercise before reading its solution. When inspecting a proof,
identify the statement and the hypotheses before looking at the tactics.
-/

/-!
## 1. Rounding and error budgets

A calculation can be exact for the stored input and still inaccurate for
the mathematical input. Write the stored value as the true value plus an
error. An absolute budget bounds that error directly. A relative budget
scales it by the magnitude of the true value, so the two notions agree
only after a scale has been chosen.

A rounding operation is modeled here by a perturbation with a supplied
bound. This isolates the arithmetic step common to different rounding
formats. A format-specific analysis must establish the bound, including
its range of validity near zero and at the limits of the exponent range.

**Budget addition.** If the signed errors lie in symmetric intervals of
radii r₁ and r₂, add the two lower bounds and the two upper bounds.
The sum lies in the interval of radius r₁ + r₂. The statement remains
useful when the two errors have opposite signs because it bounds every
allowed pair.
-/
theorem sum_error_budget (e₁ e₂ r₁ r₂ : ℚ)
    (first : -r₁ ≤ e₁ ∧ e₁ ≤ r₁) (second : -r₂ ≤ e₂ ∧ e₂ ≤ r₂) :
    -(r₁ + r₂) ≤ e₁ + e₂ ∧ e₁ + e₂ ≤ r₁ + r₂ := by
  constructor <;> linarith [first.1, first.2, second.1, second.2]

/-!
**Multiplicative rounding.** Two successive relative perturbations δ₁ and
δ₂ multiply the input by (1 + δ₁)(1 + δ₂). The effective relative error
is δ₁ + δ₂ + δ₁δ₂. Apply the triangle inequality to the three summands.
If each absolute error is at most ε, the product contributes at most ε².
This second-order term matters when stating a rigorous bound.
-/
theorem two_roundings (d₁ d₂ ε : ℝ) (first : |d₁| ≤ ε) (second : |d₂| ≤ ε) :
    |(1 + d₁) * (1 + d₂) - 1| ≤ 2 * ε + ε ^ 2 := by
  have product : |d₁| * |d₂| ≤ ε * ε :=
    mul_le_mul first second (abs_nonneg _) ((abs_nonneg d₁).trans first)
  have bound := abs_add_le (d₁ + d₂) (d₁ * d₂)
  rw [abs_mul] at bound
  have added := abs_add_le d₁ d₂
  rw [show (1 + d₁) * (1 + d₂) - 1 = d₁ + d₂ + d₁ * d₂ by ring]
  nlinarith only [bound, added, product, first, second]

/-!
**Exercise 1A.** Show that the sum of two budgets can be attained.
Hint. Put both errors on the upper boundaries.
Solution. Choose e₁ = r₁ and e₂ = r₂. For nonnegative budgets both
choices lie in their prescribed intervals and their sum is r₁ + r₂.
-/
theorem budget_attained (r₁ r₂ : ℚ) (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    ∃ e₁ e₂ : ℚ, (-r₁ ≤ e₁ ∧ e₁ ≤ r₁) ∧
      (-r₂ ≤ e₂ ∧ e₂ ≤ r₂) ∧ e₁ + e₂ = r₁ + r₂ := by
  exact ⟨r₁, r₂, ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩, rfl⟩

/-!
**Exercise 1B.** Take a relative increment of 1/100 at the first operation
and −1/100 at the second. Compute the net increment.
Solution. The two linear terms cancel and the product is −1/10000.
-/
theorem opposite_roundings :
    (1 + (1 : ℝ) / 100) * (1 - 1 / 100) - 1 = -1 / 10000 := by
  norm_num

/-!
## 2. Brackets, fixed points, and Newton steps

A continuous function whose endpoint values bracket zero has a zero in
the interval. Bisection evaluates the midpoint and retains a subinterval
whose endpoint values still bracket zero. The enclosure is an invariant.
At each step the search width is halved, irrespective of how steep the
function is. Newton's method instead uses local information about slope.
Its natural certificate is a formula for the new error.

**One bisection step.** For a continuous f with f(a) ≤ 0 ≤ f(b), the
midpoint belongs to the closed interval from a to b. If f(m) ≤ 0 the right pair brackets zero.
Otherwise the left pair brackets zero. Restrict continuity to the chosen
subinterval and apply the intermediate value theorem.
-/
theorem bisect_zero (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (continuous : ContinuousOn f (Set.Icc a b))
    (left : f a ≤ 0) (right : 0 ≤ f b) :
    let m := (a + b) / 2
    if f m ≤ 0 then ∃ x ∈ Set.Icc m b, f x = 0
    else ∃ x ∈ Set.Icc a m, f x = 0 := by
  dsimp only
  have ha : a ≤ (a + b) / 2 := by linarith
  have hb : (a + b) / 2 ≤ b := by linarith
  split
  · rename_i h
    exact intermediate_value_Icc hb (continuous.mono (Set.Icc_subset_Icc_left ha)) ⟨h, right⟩
  · rename_i h
    exact intermediate_value_Icc ha (continuous.mono (Set.Icc_subset_Icc_right hb))
      ⟨left, (le_of_lt (lt_of_not_ge h))⟩

/-!
**Error of an enclosure.** Every target between a and b is at most half the width
from the midpoint. For an exact rational enclosure, this can be stated
without dividing its radius: twice the signed error lies between the
negative width and the width. Subtract the midpoint from each endpoint
inequality, then use the defining equation of the midpoint.
-/
theorem midpoint_error (left right target midpoint : ℚ)
    (lower : left ≤ target) (upper : target ≤ right)
    (center : 2 * midpoint = left + right) :
    -(right - left) ≤ 2 * (target - midpoint) ∧
    2 * (target - midpoint) ≤ right - left := by
  constructor <;> linarith

/-!
**Fixed-point certificate.** Let g contract distance by a factor q < 1 and
suppose r = g(r). Add and subtract g(x) in the error x − r. The triangle
inequality bounds the error by the residual plus q times the same error.
Moving that last term to the left gives a certificate for any trial x.
This argument assumes a fixed point. Existence also requires a complete
invariant domain in the usual contraction mapping theorem.
-/
theorem fixed_point_budget (g : ℝ → ℝ) (x r q : ℝ) (fixed : g r = r)
    (contract : |g x - g r| ≤ q * |x - r|) :
    (1 - q) * |x - r| ≤ |x - g x| := by
  have add := abs_add_le (x - g x) (g x - r)
  rw [show x - g x + (g x - r) = x - r by ring] at add
  rw [fixed] at contract
  nlinarith only [add, contract]

/-!
**Exercise 2A.** Compare the lengths of the two new brackets.
Solution. Twice either length is b − a after substituting 2m = a + b.
-/
theorem half_widths (left right midpoint : ℚ)
    (center : 2 * midpoint = left + right) :
    2 * (midpoint - left) = right - left ∧
    2 * (right - midpoint) = right - left := by
  constructor <;> linarith

/-!
**Exercise 2B.** For the square-root Newton step, let the root be r and
the input x ≠ 0. Derive a formula for the new error.
Solution. The update is (x + r²/x)/2. Subtract r and collect the terms
over the denominator 2x. The numerator becomes (x − r)².
-/
theorem square_root_step_error (r x : ℝ) (nonzero : x ≠ 0) :
    (x + r ^ 2 / x) / 2 - r = (x - r) ^ 2 / (2 * x) := by
  field_simp
  ring

/-!
A method can reduce the residual while hardly changing the forward error.
For a strictly increasing model, a positive lower bound on slope rules
that out. Here the slope assumption is expressed directly as a lower
bound on a divided difference. It is also available for nonsmooth
functions, where derivative estimates may be less convenient.

**Residual-to-error estimate.** Suppose a positive m bounds the increase
of f by at least m times the increase of its argument on an interval.
Compare x to a root r in whichever order they occur. In both cases the
residual's absolute value dominates m times the distance. Dividing by m
gives the claimed forward-error bound.
-/
theorem residual_controls_root_error (f : ℝ → ℝ) (x r m : ℝ) (positive : 0 < m)
    (root : f r = 0)
    (slope : ∀ a b, a ≤ b → m * (b - a) ≤ f b - f a) :
    |x - r| ≤ |f x| / m := by
  apply (le_div_iff₀ positive).mpr
  rw [mul_comm]
  rcases le_total r x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have bound := slope r x h
    rw [root, sub_zero] at bound
    exact bound.trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    have bound := slope x r h
    rw [root, zero_sub] at bound
    exact bound.trans (neg_le_abs _)

/-!
### Bisection as an iterated algorithm

We keep the right half when the midpoint value is nonpositive and
the left half otherwise. Treating a zero midpoint as nonpositive is
harmless because the retained interval is closed. This is an exact
real-arithmetic algorithm. A concrete floating-point implementation
must justify its sign test and the rounding of its midpoint.
-/
def bisectStep (f : ℝ → ℝ) (interval : ℝ × ℝ) : ℝ × ℝ :=
  let center := (interval.1 + interval.2) / 2
  if f center ≤ 0 then (center, interval.2) else (interval.1, center)

def bracketAt (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => bisectStep f (bracketAt f a b n)

/-!
**One-step invariant.** In both branches the midpoint is between
the old endpoints. The retained old endpoint inherits its sign.
The new endpoint's sign comes from the branch condition.
Subtracting the new endpoints gives half the old width.
-/
theorem bisect_step_invariant (f : ℝ → ℝ) (interval : ℝ × ℝ)
    (ordered : interval.1 ≤ interval.2) (left : f interval.1 ≤ 0)
    (right : 0 ≤ f interval.2) :
    let next := bisectStep f interval
    interval.1 ≤ next.1 ∧ next.1 ≤ next.2 ∧ next.2 ≤ interval.2 ∧
      f next.1 ≤ 0 ∧ 0 ≤ f next.2 ∧
      next.2 - next.1 = (interval.2 - interval.1) / 2 := by
  dsimp only [bisectStep]
  split
  · rename_i h
    exact ⟨by linarith, by linarith, le_rfl, h, right, by ring⟩
  · rename_i h
    exact ⟨le_rfl, by linarith, by linarith, left, (lt_of_not_ge h).le, by ring⟩

/-!
**Iterated invariant.** Every bracket stays within the starting
interval and preserves the endpoint signs. Its width is the
original width multiplied by (1/2)ⁿ. Combine containment by
transitivity and multiply the previous width by one more half.
-/
theorem bracket_at_invariant (f : ℝ → ℝ) (a b : ℝ)
    (ordered : a ≤ b) (left : f a ≤ 0) (right : 0 ≤ f b) (n : ℕ) :
    let interval := bracketAt f a b n
    a ≤ interval.1 ∧ interval.1 ≤ interval.2 ∧ interval.2 ≤ b ∧
      f interval.1 ≤ 0 ∧ 0 ≤ f interval.2 ∧
      interval.2 - interval.1 = (b - a) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero =>
    dsimp [bracketAt]
    exact ⟨le_rfl, ordered, le_rfl, left, right, by simp⟩
  | succ n ih =>
    dsimp only at ih ⊢
    obtain ⟨insideLeft, sorted, insideRight, lo, hi, width⟩ := ih
    obtain ⟨stepLeft, stepSorted, stepRight, stepLo, stepHi, stepWidth⟩ :=
      bisect_step_invariant f (bracketAt f a b n) sorted lo hi
    rw [bracketAt]
    refine ⟨insideLeft.trans stepLeft, stepSorted, stepRight.trans insideRight,
      stepLo, stepHi, ?_⟩
    rw [stepWidth, width, pow_succ]
    ring

/-!
**Exercise 2C.** Assume a continuous f has exactly one zero r in
the original bracket, with the oriented endpoint signs above.
Prove that the midpoint after n updates is within half the new
width of r. Solution. Apply the intermediate value theorem on
each retained interval. The resulting zero must be r by
uniqueness. Subtract the midpoint from the endpoint bounds.
-/
theorem bracket_midpoint_error (f : ℝ → ℝ) (a b r : ℝ)
    (ordered : a ≤ b) (left : f a ≤ 0) (right : 0 ≤ f b)
    (continuous : ContinuousOn f (Set.Icc a b))
    (unique : ∀ t ∈ Set.Icc a b, f t = 0 → t = r) (n : ℕ) :
    let interval := bracketAt f a b n
    |(interval.1 + interval.2) / 2 - r| ≤ (b - a) / 2 * (1 / 2 : ℝ) ^ n := by
  obtain ⟨insideLeft, sorted, insideRight, lo, hi, width⟩ :=
    bracket_at_invariant f a b ordered left right n
  let interval := bracketAt f a b n
  have subset : Set.Icc interval.1 interval.2 ⊆ Set.Icc a b := by
    intro t ht
    exact ⟨insideLeft.trans ht.1, ht.2.trans insideRight⟩
  obtain ⟨t, ht, root⟩ :=
    intermediate_value_Icc sorted (continuous.mono subset) ⟨lo, hi⟩
  have same := unique t (subset ht) root
  have inBracket : r ∈ Set.Icc interval.1 interval.2 := same ▸ ht
  change interval.2 - interval.1 = _ at width
  change |(interval.1 + interval.2) / 2 - r| ≤ _
  rw [abs_le]
  constructor <;> linarith only [inBracket.1, inBracket.2, width]

/-!
**Exercise 2D.** Prove that the midpoints converge to r. Solution.
Their distances to r are nonnegative and bounded by a constant
times (1/2)ⁿ. These powers tend to zero. Squeeze the distances
between zero and the decaying upper bound.
-/
theorem bracket_midpoint_converges (f : ℝ → ℝ) (a b r : ℝ)
    (ordered : a ≤ b) (left : f a ≤ 0) (right : 0 ≤ f b)
    (continuous : ContinuousOn f (Set.Icc a b))
    (unique : ∀ t ∈ Set.Icc a b, f t = 0 → t = r) :
    Filter.Tendsto (fun n : ℕ =>
      ((bracketAt f a b n).1 + (bracketAt f a b n).2) / 2)
      Filter.atTop (nhds r) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have decay : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have bound : Filter.Tendsto (fun n : ℕ => (b - a) / 2 * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using decay.const_mul ((b - a) / 2)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq]
    exact bracket_midpoint_error f a b r ordered left right continuous unique n) bound

/-!
## 3. Polynomial interpolation

Interpolation prescribes values at nodes. For two distinct nodes a and b,
take weights (b − x)/(b − a) and (x − a)/(b − a). They add to one and,
at either node, exactly one weight is one. This construction reproduces
affine functions. It also exposes a source of numerical sensitivity:
moving far outside the interval magnifies the individual weights.

We will use a finite cardinal basis for general interpolation. For each
index j, the jth basis function evaluates to one at its own node and
zero at all other nodes. This separates the formula from the proof that
its node values agree with the data.
-/
open scoped BigOperators

def chord (a b u v x : ℝ) : ℝ :=
  u * ((b - x) / (b - a)) + v * ((x - a) / (b - a))

/-!
**Cardinal interpolation.** Evaluate the sum of the data times their
basis functions at a fixed node i. Every term with index j ≠ i vanishes.
The remaining term is the prescribed value at i. This argument applies
to polynomial and trigonometric cardinal bases alike.
-/
theorem cardinal_interpolation {I : Type*} [Fintype I] [DecidableEq I]
    (basis : I → I → ℝ) (values : I → ℝ)
    (cardinal : ∀ i j, basis j i = if j = i then 1 else 0) (i : I) :
    (∑ j, values j * basis j i) = values i := by
  calc
    (∑ j, values j * basis j i) = values i * basis i i := by
      apply Finset.sum_eq_single i
      · intro j _ different
        simp [cardinal, different]
      · simp
    _ = values i := by simp [cardinal]

/-!
**Exercise 3A.** Show that the two-node interpolant takes the desired
values at both nodes. Solution. Substitute x = a and x = b and use
nonvanishing of b − a to simplify the fractions.
-/
theorem chord_endpoints (a b u v : ℝ) (distinct : a ≠ b) :
    chord a b u v a = u ∧ chord a b u v b = v := by
  have denom : b - a ≠ 0 := sub_ne_zero.mpr distinct.symm
  simp [chord, denom]

/-!
**Exercise 3B.** Interpolate x² with a chord. Find its pointwise
difference from the quadratic. Solution. Multiply through by the
nonzero denominator and expand. The remainder is (x − a)(b − x).
In particular, between the nodes the chord lies above the quadratic.
-/
theorem square_chord_error (a b x : ℝ) (distinct : a ≠ b) :
    chord a b (a ^ 2) (b ^ 2) x - x ^ 2 = (x - a) * (b - x) := by
  unfold chord
  have denom : b - a ≠ 0 := sub_ne_zero.mpr distinct.symm
  field_simp
  ring

/-!
An interpolation theorem establishes agreement at the nodes. Between
the nodes, extrapolation and high-degree oscillation require additional
estimates. Chapter 4 studies an example where a uniform approximation
claim can be certified by a handful of points.
-/

/-!
### Constructing the Lagrange basis

Suppose the real nodes xᵢ are pairwise distinct. To construct the
basis function attached to node j, multiply one factor
(t−xᵢ)/(xⱼ−xᵢ) for each index i other than j. The denominator
never vanishes because distinct indices give distinct nodes.
At t=xⱼ each factor is one. At any other node t=xₖ, the
factor indexed by k vanishes. This constructs the cardinal
basis assumed earlier. The empty product convention also
handles a grid with just one node.
-/
def lagrangeBasis {I : Type*} [Fintype I] [DecidableEq I]
    (nodes : I → ℝ) (j : I) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, (t - nodes i) / (nodes j - nodes i)

theorem lagrange_basis_cardinal {I : Type*} [Fintype I] [DecidableEq I]
    (nodes : I → ℝ) (distinct : Function.Injective nodes) (i j : I) :
    lagrangeBasis nodes j (nodes i) = if j = i then 1 else 0 := by
  by_cases same : j = i
  · subst j
    rw [ite_eq_left rfl]
    unfold lagrangeBasis
    apply Finset.prod_eq_one
    intro k hk
    have different := (Finset.mem_erase.mp hk).1
    have denom : nodes i - nodes k ≠ 0 :=
      sub_ne_zero.mpr (fun equal => different (distinct equal.symm))
    exact div_self denom
  · rw [ite_eq_right same]
    unfold lagrangeBasis
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm same, Finset.mem_univ _⟩)
    simp

/-!
**Exercise 3C.** Show that the resulting Lagrange interpolant
reproduces all the data. Solution. Apply the cardinal interpolation
theorem with the basis just constructed. The statement applies
to a grid of any finite size and does not assume any spacing
between nodes beyond distinctness.
-/
theorem lagrange_reproduces_values {I : Type*} [Fintype I] [DecidableEq I]
    (nodes : I → ℝ) (distinct : Function.Injective nodes) (values : I → ℝ) (i : I) :
    (∑ j, values j * lagrangeBasis nodes j (nodes i)) = values i :=
  cardinal_interpolation (fun j k => lagrangeBasis nodes j (nodes k))
    values (lagrange_basis_cardinal nodes distinct) i

/-!
## 4. Uniform approximation and Chebyshev polynomials

For a fixed function on an interval, the uniform error of an approximant
is the largest absolute deviation over the interval. Any lower bound
obtained from finitely many test points is also a lower bound for the
uniform error. To prove optimality one can combine a lower bound of this
kind with an explicit candidate attaining it everywhere.

The second Chebyshev polynomial is T₂(x) = 2x² − 1. Its values at
−1, 0, and 1 alternate between 1, −1, and 1. The error of approximating
x² by 1/2 is T₂(x)/2. The extremal values suggest that adjusting an affine
approximant cannot bring all three errors strictly below one half.

**Lower bound from alternation.** If an affine approximant is within E
at all three nodes, the endpoint inequalities force its intercept to be
at least 1 − E. The middle inequality makes it at most E. Therefore
E ≥ 1/2.
-/
theorem affine_quadratic_lower_bound (a b E : ℝ)
    (left : |1 - (-a + b)| ≤ E) (middle : |b| ≤ E) (right : |1 - (a + b)| ≤ E) :
    1 / 2 ≤ E := by
  linarith [le_trans (le_abs_self _) left, le_trans (le_abs_self _) middle,
    le_trans (le_abs_self _) right]

/-!
**Exercise 4A.** Check that the constant candidate attains the lower bound.
Solution. From −1 ≤ x ≤ 1 follows 0 ≤ x² ≤ 1. Shift this interval by
−1/2, then apply the two-sided characterization of absolute value bounds.
-/
theorem half_approximates_square (x : ℝ) (lower : -1 ≤ x) (upper : x ≤ 1) :
    |x ^ 2 - 1 / 2| ≤ 1 / 2 := by
  have hi : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0 ≤ 1 + x by linarith)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg x], by linarith⟩

/-!
**Exercise 4B.** Find the endpoint and middle values of T₂.
Solution. Substituting −1 and 1 gives 1 at each end. Substituting zero
gives −1. These are precisely the three alternating witnesses used above.
-/
theorem chebyshev_second_nodes :
    2 * (-1 : ℝ) ^ 2 - 1 = 1 ∧ 2 * (0 : ℝ) ^ 2 - 1 = -1 ∧
    2 * (1 : ℝ) ^ 2 - 1 = 1 := by
  norm_num

/-!
## 5. Fourier evaluation and even–odd splitting

A length-two discrete Fourier transform takes the sum and difference of
its inputs. In a radix-two Fourier transform, the even and odd coefficient
subsequences contribute two shorter transform values. Their outputs are
combined with a root-of-unity factor. The recombination identity is an
algebraic statement and can be verified over a general commutative ring.

Consider a polynomial written as E(z²) + z O(z²). Evaluating at z and
−z uses the same E(z²) and O(z²). The pair of evaluations is therefore
computed with one scaled odd value, one sum and one difference. Repeated
splitting gives the structure of the radix-two algorithm. The example
below proves the full four-coefficient recombination at a node pair.

**Four coefficients.** Collect the terms of degrees zero and two into
one expression, and those of degrees one and three into another. Substituting
−z preserves even powers and changes the sign of odd powers.
-/
theorem radix_two_four {R : Type} [CommRing R] (a b c d z : R) :
    let even := a + c * z ^ 2
    let odd := b + d * z ^ 2
    (a + b * z + c * z ^ 2 + d * z ^ 3,
      a + b * (-z) + c * (-z) ^ 2 + d * (-z) ^ 3) =
      (even + z * odd, even - z * odd) := by
  dsimp
  congr 1 <;> ring

/-!
**Exercise 5A.** Recover a pair from its length-two transform.
Solution. Add the sum and difference to recover twice the first
coefficient. Subtract them to recover twice the second. Divide by two.
-/
theorem inverse_two_point (x y : ℝ) :
    (((x + y) + (x - y)) / 2, ((x + y) - (x - y)) / 2) = (x, y) := by
  congr 1 <;> ring

/-!
**Exercise 5B.** Find the energy of the sum–difference pair.
Solution. Expand both squares. The mixed terms cancel, leaving twice
the original energy. A normalization by the square root of two would
therefore preserve squared Euclidean length.
-/
theorem two_point_energy (x y : ℝ) :
    (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by
  ring

/-!
The splitting calculation extends to arbitrary even-length coefficient
lists. Store them as consecutive pairs. Evaluate recursively by
multiplying the previous tail value by z² before adding the next pair.
The same recursion at z² evaluates the even and odd coefficient lists.
In the following proof, induction handles the tail and distributivity
combines the two leading terms. This is the general recombination step
used to reduce the transform size.
-/
def evalPaired {R : Type} [CommRing R] (z : R) : List (R × R) → R
  | [] => 0
  | (a, b) :: tail => a + z * b + z ^ 2 * evalPaired z tail

def evalHorner {R : Type} [CommRing R] (z : R) : List R → R
  | [] => 0
  | a :: tail => a + z * evalHorner z tail

theorem paired_split {R : Type} [CommRing R] (z : R) (pairs : List (R × R)) :
    evalPaired z pairs =
      evalHorner (z ^ 2) (pairs.map Prod.fst) + z * evalHorner (z ^ 2) (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [evalPaired, evalHorner]
  | cons pair tail ih =>
    obtain ⟨a, b⟩ := pair
    simp only [evalPaired, List.map_cons, evalHorner, ih]
    ring

/-!
### Counting the radix-two recombinations

A transform of length 2ⁿ splits into two transforms of length
2ⁿ⁻¹. One butterfly combines a pair of outputs with their
twiddle factor, so the top level needs one butterfly per pair
of output nodes. For length one there is nothing to combine.
This gives a recurrence for the number of butterfly calls.

If B(n) counts calls at length 2ⁿ, then
B(n+1)=2B(n)+2ⁿ. Multiplying by two gives the integral
closed form 2B(n)=n·2ⁿ, including at n=0. In the induction step,
the doubled contribution of the subproblems becomes 2n·2ⁿ
and the top level contributes another 2·2ⁿ. This is the
usual linearithmic operation count in the model where each
butterfly costs a fixed number of scalar operations.
-/
def butterflyCount : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * butterflyCount n + 2 ^ n

theorem butterfly_count_exact (n : ℕ) :
    2 * butterflyCount n = n * 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [butterflyCount, pow_succ]
    calc
      2 * (2 * butterflyCount n + 2 ^ n) =
          2 * (2 * butterflyCount n) + 2 * 2 ^ n := by ring
      _ = (n + 1) * (2 ^ n * 2) := by rw [ih]; ring

/-!
**Exercise 5C.** Count the butterflies at length eight.
Solution. At each of the three levels there are four pairwise
recombinations in total. Recursion gives twelve, agreeing with
the closed form.
-/
theorem eight_site_butterflies : butterflyCount 3 = 12 := by
  norm_num [butterflyCount]

/-!
## 6. Differentiation and quadrature

Finite differences approximate derivatives by values with a known spacing.
Quadrature approximates an integral by a weighted sum. Polynomial
identities give exact tests for both. In applications to smooth functions,
Taylor's theorem is how the first discarded polynomial term is turned
into a bound, with differentiability and derivative bounds stated for the
interval being used.

For a cubic p(x) = a + bx + cx² + dx³, the centered difference with spacing
h has derivative error dh². Use the values at x + h and x − h. Their even
powers in h cancel, leaving 2h times the derivative polynomial plus 2dh³.
Division requires h ≠ 0.
-/
def cubic (a b c d x : ℝ) : ℝ := a + b * x + c * x ^ 2 + d * x ^ 3

theorem centered_cubic (a b c d x h : ℝ) (nonzero : h ≠ 0) :
    (cubic a b c d (x + h) - cubic a b c d (x - h)) / (2 * h) =
      b + 2 * c * x + 3 * d * x ^ 2 + d * h ^ 2 := by
  unfold cubic
  field_simp
  ring

/-!
**Exercise 6A.** Suppose a centered rule is exactly D + c h² on a family.
Combine evaluations at h and h/2 to recover D.
Solution. Four times the half-step value has leading error c h².
Subtract the full-step value and divide by three.
-/
theorem richardson_quadratic_error (D c h : ℝ) :
    (4 * (D + c * (h / 2) ^ 2) - (D + c * h ^ 2)) / 3 = D := by
  ring

/-!
**Exercise 6B.** Apply Simpson's one-panel weights to a cubic on the interval with endpoints −h and h.
Solution. The odd terms cancel by symmetry. The constant term
contributes 2ha, and the quadratic one contributes 2ch³/3.
Those are the endpoint differences of the polynomial antiderivatives.
-/
theorem simpson_cubic (a b c d h : ℝ) :
    h / 3 * (cubic a b c d (-h) + 4 * cubic a b c d 0 + cubic a b c d h) =
      2 * h * a + 2 * c * h ^ 3 / 3 := by
  unfold cubic
  ring

/-!
## 7. Direct methods for linear systems

Gaussian elimination replaces one equation by itself minus a multiple
of another. Because the first equation is retained, the change is
reversible. An LU factorization records these multipliers and the resulting
triangular equations. In floating-point arithmetic, the size of the
multipliers and the growth of subsequent entries matter. The exact
certificate below establishes the equivalence that any error analysis
of elimination starts from.

**A reversible row operation.** If the first and second left-hand sides
equal their respective right-hand sides, subtracting equal quantities
preserves the second equality. For the reverse implication, add the
multiple of the first equation back to the transformed second equation.
-/
theorem row_elimination (p q u v multiplier : ℝ) :
    (p = u ∧ q = v) ↔ (p = u ∧ q - multiplier * p = v - multiplier * u) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by linarith⟩

/-!
**A two-by-two factorization.** For a nonzero leading pivot a, set
l = c/a and s = d − lb. First compute (ax + by, sy). Apply the lower
triangular factor to obtain (ax + by, l(ax + by) + sy). Because la = c
and lb + s = d, the second component is cx + dy.
-/
theorem two_by_two_lu (a b c d x y : ℝ) (pivot : a ≠ 0) :
    let l := c / a
    let s := d - l * b
    (a * x + b * y, l * (a * x + b * y) + s * y) = (a * x + b * y, c * x + d * y) := by
  dsimp
  congr 1
  field_simp
  ring

/-!
**Exercise 7A.** Eliminate x from the equations 2x + y = 7 and
4x + 5y = 23. Solve the triangular system.
Solution. Subtract twice the first equation from the second. This gives
3y = 9, so y = 3 and then x = 2.
-/
theorem two_equations (x y : ℝ) :
    (2 * x + y = 7 ∧ 4 * x + 5 * y = 23) ↔ x = 2 ∧ y = 3 := by
  constructor
  · intro h
    exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-!
**Exercise 7B.** Consider the diagonal equation d x = b with d > 0.
Relate the error in a trial estimate u to the equation residual.
Solution. Substituting b = dx gives b − du = d(x − u). Taking absolute
values and using d > 0 gives the size identity. A small d can make the
error much larger than the residual.
-/
theorem residual_diagonal (d x u b : ℝ) (positive : 0 < d) (exactValue : d * x = b) :
    |b - d * u| = d * |x - u| := by
  rw [← exactValue, ← mul_sub, abs_mul, abs_of_pos positive]

/-!
## 8. Iterative linear solves

A stationary method applies an affine map at every step. Subtract the
fixed-point equation and the constant term cancels, leaving a linear
iteration for the error. A small one-step factor is only useful when it
bounds the actual norm in which the error is being measured.

In two components, suppose both errors have magnitude at most E and
a row has coefficients a and b. The triangle inequality bounds its
output by (|a| + |b|)E. A row-sum bound q for each row can therefore be
used at every step. The next abstract result propagates a one-step bound
without assuming that the sequence is itself geometric.
-/
theorem row_error_budget (a b x y E : ℝ) (hx : |x| ≤ E) (hy : |y| ≤ E) :
    |a * x + b * y| ≤ (|a| + |b|) * E := by
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * E + |b| * E := add_le_add
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = (|a| + |b|) * E := by ring

/-!
**Iterated bound.** If E(n+1) ≤ q E(n) and q ≥ 0, repeated multiplication
gives E(n) ≤ qⁿ E(0). For the induction step multiply the previous bound
by q, preserving order, and use the rule for the next power.
-/
theorem iterated_budget (E : ℕ → ℝ) (q : ℝ) (nonnegative : 0 ≤ q)
    (step : ∀ n, E (n + 1) ≤ q * E n) (n : ℕ) :
    E n ≤ q ^ n * E 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      E (n + 1) ≤ q * E n := step n
      _ ≤ q * (q ^ n * E 0) := mul_le_mul_of_nonneg_left ih nonnegative
      _ = q ^ (n + 1) * E 0 := by rw [pow_succ]; ring

/-!
**Exercise 8A.** Bound the third error when q = 1/2.
Solution. Apply the iterated estimate at n = 3. The factor is 1/8.
-/
theorem three_iterates (E : ℕ → ℝ) (step : ∀ n, E (n + 1) ≤ (1 / 2) * E n) :
    E 3 ≤ E 0 / 8 := by
  have bound := iterated_budget E (1 / 2) (by norm_num) step 3
  norm_num at bound
  linarith

/-!
**Exercise 8B.** Add a persistent error δ to each step and suppose
0 ≤ q ≤ 1 and q M + δ ≤ M. Show that E(0) ≤ M implies E(n) ≤ M for
every step. Solution. Multiply the induction hypothesis by q and add δ.
The result is at most M by the assumed inequality.
-/
theorem invariant_budget (E : ℕ → ℝ) (q δ M : ℝ) (nonnegative : 0 ≤ q)
    (initial : E 0 ≤ M) (invariant : q * M + δ ≤ M)
    (step : ∀ n, E (n + 1) ≤ q * E n + δ) (n : ℕ) :
    E n ≤ M := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    exact (step n).trans ((add_le_add_left (mul_le_mul_of_nonneg_left ih nonnegative) δ).trans invariant)

/-!
## 9. Eigenvalue computation

An eigenvector preserves its direction under a linear map. The power
method exploits this by applying the same map repeatedly. In a basis of
eigenvectors, every coefficient is multiplied by its eigenvalue to the
nth power. Relative contributions are what matter: a dominant mode
only becomes visible if its coefficient is nonzero at the start.

We model the two-mode case explicitly. After each step the first
coefficient is multiplied by λ and the second by μ. The exact recurrence
shows why the ratio of eigenvalues, rather than their difference,
determines the relative rate in this model.
-/
def mode (multiplier initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => multiplier * mode multiplier initial n

theorem mode_formula (lambda u : ℝ) (n : ℕ) : mode lambda u n = lambda ^ n * u := by
  induction n with
  | zero => simp [mode]
  | succ n ih => rw [mode, ih, pow_succ]; ring

/-!
**Exercise 9A.** Compute the ratio of two nonzero-starting modes when
the dominant multiplier λ is nonzero. Solution. Substitute the two
closed formulas. The ratio of their powers is (μ/λ)ⁿ and the remaining
factor is the ratio of the initial amplitudes. The denominator depends
only on the first mode.
-/
theorem mode_ratio (lambda μ a b : ℝ) (lambda_nonzero : lambda ≠ 0) (a_nonzero : a ≠ 0) (n : ℕ) :
    mode μ b n / mode lambda a n = (μ / lambda) ^ n * (b / a) := by
  have power_nonzero : lambda ^ n ≠ 0 := pow_ne_zero _ lambda_nonzero
  rw [mode_formula, mode_formula, div_pow]
  field_simp

/-!
**Exercise 9B.** What happens if the presumed dominant mode is absent?
Solution. Its initial coefficient is zero. The closed form is a
power times zero, so every later coefficient also vanishes.
-/
theorem absent_mode (lambda : ℝ) (n : ℕ) : mode lambda 0 n = 0 := by
  rw [mode_formula, mul_zero]

/-!
## 10. Euler and Runge–Kutta methods

A one-step method updates a state from its current value using a sampled
vector field. Euler takes one slope at the start of the step. The
explicit trapezoidal Runge–Kutta method, also called Heun's method,
uses the average of the starting slope and the slope at an Euler prediction.

The linear scalar equation y′ = λy separates amplification from the
current state. Put z = hλ. Euler multiplies y by 1 + z. Heun multiplies
y by 1 + z + z²/2. For this equation the polynomial multipliers summarize
the full step and are independent of the starting value.
-/
def euler (h lambda y : ℝ) : ℝ := y + h * (lambda * y)

def heun (h lambda y : ℝ) : ℝ := y + h / 2 * (lambda * y + lambda * euler h lambda y)

theorem euler_multiplier (h lambda y : ℝ) : euler h lambda y = (1 + h * lambda) * y := by
  unfold euler
  ring

theorem heun_multiplier (h lambda y : ℝ) :
    heun h lambda y = (1 + h * lambda + (h * lambda) ^ 2 / 2) * y := by
  unfold heun euler
  ring

/-!
**Exercise 10A.** Compare two solutions computed with Euler for the same
linear equation. Solution. Apply the multiplier identity to both inputs
and factor. The difference is multiplied by the same step factor.
-/
theorem euler_error_step (h lambda u v : ℝ) :
    euler h lambda u - euler h lambda v = (1 + h * lambda) * (u - v) := by
  rw [euler_multiplier, euler_multiplier, mul_sub]

/-!
**Exercise 10B.** Determine the difference between one Heun step and
one Euler step. Solution. Subtract the multipliers. Only z²/2 remains.
This is a comparison between numerical updates. The exact-solution
error requires a separate estimate.
-/
theorem one_step_difference (h lambda y : ℝ) :
    heun h lambda y - euler h lambda y = (h * lambda) ^ 2 / 2 * y := by
  rw [heun_multiplier, euler_multiplier]
  ring

/-!
For a general one-step method, a reference trajectory and its computed
approximation each have a value at every grid point. A local defect
compares one numerical step started at the reference value to the next
reference value. A global error compares the actual numerical iterate to
that reference value. These quantities accumulate differently because
each step also acts on the existing discrepancy.

**Nonexpansive error accumulation.** If the step map does not expand
distance and the local defect at every step is bounded by δ, the error
after n steps is at most the initial error plus nδ. At each step insert
the numerical update of the reference value. The triangle inequality
separates the propagated error from the defect. Induction then counts
one more contribution δ.
-/
theorem nonexpansive_global_error (step : ℕ → ℝ → ℝ) (u v : ℕ → ℝ) (δ : ℝ)
    (orbit : ∀ n, u (n + 1) = step n (u n))
    (nonexpansive : ∀ n x y, |step n x - step n y| ≤ |x - y|)
    (defect : ∀ n, |step n (v n) - v (n + 1)| ≤ δ) (n : ℕ) :
    |u n - v n| ≤ |u 0 - v 0| + (n : ℝ) * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit n, Nat.cast_succ]
    have split := abs_add_le (step n (u n) - step n (v n)) (step n (v n) - v (n + 1))
    rw [show step n (u n) - step n (v n) + (step n (v n) - v (n + 1)) =
      step n (u n) - v (n + 1) by ring] at split
    nlinarith only [split, nonexpansive n (u n) (v n), defect n, ih]

/-!
## 11. Multistep recurrences and zero-stability

A multistep method carries several past values. Even when the differential
equation has zero right-hand side, the numerical recurrence can support
extra modes. Zero-stability controls the propagation of starting errors
in this test. This is a prerequisite for the usual consistency and
convergence theory of multistep methods.

Consider u(n+2) = u(n+1) + r(u(n+1) − u(n)). Consecutive differences are
multiplied by r. If their magnitude shrinks geometrically, the total
drift is bounded by the geometric series. When r = 1 the initial
difference persists and a nonzero initial mismatch causes linear drift.
The latter case corresponds to a repeated characteristic root at 1.
-/
theorem differences_follow_mode (u : ℕ → ℝ) (r : ℝ)
    (step : ∀ n, u (n + 2) = u (n + 1) + r * (u (n + 1) - u n)) (n : ℕ) :
    u (n + 1) - u n = r ^ n * (u 1 - u 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change u (n + 2) - u (n + 1) = r ^ (n + 1) * (u 1 - u 0)
    rw [step n, add_sub_cancel_left, ih, pow_succ]
    ring

/-!
**Exercise 11A.** For a repeated characteristic root at 1, check a
sequence that starts at 0 and 1 and then grows without bound.
Solution. Set u(n) = n. Its second difference is zero at every step.
For any natural bound k the sequence exceeds k at step k+1.
-/
theorem repeated_root_drift (n k : ℕ) :
    (↑(n + 2) : ℝ) = 2 * ↑(n + 1) - ↑n ∧ (k : ℝ) < ↑(k + 1) := by
  push_cast
  constructor <;> linarith

/-!
**Exercise 11B.** Show that r = 0 removes the initial difference after
one propagation step. Solution. Substitute zero in the recurrence.
The next consecutive difference is zero regardless of the initial data.
-/
theorem two_step_zero_mode (u : ℕ → ℝ)
    (step : ∀ n, u (n + 2) = u (n + 1) + (0 : ℝ) * (u (n + 1) - u n)) (n : ℕ) :
    u (n + 2) = u (n + 1) := by
  simpa using step n

/-!
**A uniform zero-stability bound for the model.** Write dₙ = u(n+1) − u(n).
The telescoping identity (1 − r)(u(n) − u(0)) = d₀ − dₙ follows by
induction: advancing one step adds (1 − r)dₙ to the left, while
dₙ₊₁ = r dₙ makes the same change on the right. When |r| ≤ 1 and
r < 1, all |dₙ| are at most |d₀|. Therefore drift is bounded by
2|d₀|/(1 − r), independently of the number of steps. For a fixed r
strictly below one, the bound is linear in the initial mismatch.
-/
theorem two_step_drift_bound (u : ℕ → ℝ) (r : ℝ) (inside : |r| ≤ 1)
    (strict : r < 1)
    (step : ∀ n, u (n + 2) = u (n + 1) + r * (u (n + 1) - u n)) (n : ℕ) :
    |u n - u 0| ≤ 2 * |u 1 - u 0| / (1 - r) := by
  let d : ℕ → ℝ := fun k => u (k + 1) - u k
  have move (k : ℕ) : d (k + 1) = r * d k := by
    change u (k + 2) - u (k + 1) = r * (u (k + 1) - u k)
    rw [step k, add_sub_cancel_left]
  have telescope (k : ℕ) : (1 - r) * (u k - u 0) = d 0 - d k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [move k]
      have difference : d k = u (k + 1) - u k := rfl
      nlinarith only [ih, difference, congrArg (r * ·) difference]
  have bounded (k : ℕ) : |d k| ≤ |d 0| := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [move k, abs_mul]
      exact (mul_le_mul_of_nonneg_right inside (abs_nonneg _)).trans (by simpa using ih)
  apply (le_div_iff₀ (sub_pos.mpr strict)).mpr
  rw [mul_comm, ← abs_of_pos (sub_pos.mpr strict), ← abs_mul, telescope n]
  change |d 0 - d n| ≤ 2 * |d 0|
  have sum := abs_sub_le (d 0) 0 (d n)
  simp only [sub_zero, zero_sub, abs_neg] at sum
  linarith only [sum, bounded n]

/-!
### Bounded propagation and local defects

A linear multistep formula can be written as an update on a state that
stores recent errors. For constant coefficients, its homogeneous part
is a linear operator A. A defect dⱼ inserted at step j is propagated
through the remaining n−1−j steps. The principle below applies to any
real normed vector space, so the state can contain an arbitrary finite
number of errors. The choice of state norm is part of the application.

**Variation of constants.** After n steps, the state equals the
homogeneous response to the initial error plus the sum of the
propagated defects. For n=0 the sum is empty. Advancing one step
applies A to each old term and inserts a new term with exponent zero.
For an old index j<n, the new exponent n−j is one larger than
n−1−j. This explains why the index bound is needed in the proof.
-/
theorem linear_defect_expansion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (x d : ℕ → E)
    (step : ∀ n, x (n + 1) = A (x n) + d n) (n : ℕ) :
    x n = (A ^ n) (x 0) + ∑ j ∈ Finset.range n, (A ^ (n - 1 - j)) (d j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step n, ih, map_add, map_sum, Finset.sum_range_succ]
    have first : A ((A ^ n) (x 0)) = (A ^ (n + 1)) (x 0) := by
      rw [pow_succ', mul_apply_eq_comp]
    have old :
        (∑ j ∈ Finset.range n, A ((A ^ (n - 1 - j)) (d j))) =
        ∑ j ∈ Finset.range n, (A ^ (n + 1 - 1 - j)) (d j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have index : j < n := Finset.mem_range.mp hj
      have exponent : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [exponent, pow_succ', mul_apply_eq_comp]
    rw [first, old]
    simp [add_assoc]

/-!
**Uniform stability bound.** Suppose a single number M bounds all
homogeneous powers in the sense that applying Aⁿ to any state increases
its norm by at most a factor M. If all defects have norm at most D,
the state at step n has norm at most M times the initial norm plus
nMD. To prove this, use the norm triangle inequality on the
expansion. Bound each defect contribution by MD and count the n
terms in the range. No trajectory-specific cancellation is needed.

This separates a stability question about the powers of A from a
consistency question about the sizes of the defects. The next exercise
turns the finite estimate into a mesh-order bound.
-/
theorem linear_defect_bound {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (x d : ℕ → E) (M D : ℝ) (nonnegative : 0 ≤ M)
    (powerBound : ∀ k v, ‖(A ^ k) v‖ ≤ M * ‖v‖)
    (defectBound : ∀ j, ‖d j‖ ≤ D)
    (step : ∀ n, x (n + 1) = A (x n) + d n) (n : ℕ) :
    ‖x n‖ ≤ M * (‖x 0‖ + (n : ℝ) * D) := by
  rw [linear_defect_expansion A x d step n]
  let term : ℕ → E := fun j => (A ^ (n - 1 - j)) (d j)
  change ‖(A ^ n) (x 0) + ∑ j ∈ Finset.range n, term j‖ ≤ _
  have each (j : ℕ) : ‖term j‖ ≤ M * D :=
    (powerBound _ _).trans (mul_le_mul_of_nonneg_left (defectBound j) nonnegative)
  have terms : ‖∑ j ∈ Finset.range n, term j‖ ≤ (n : ℝ) * (M * D) := by
    calc
      ‖∑ j ∈ Finset.range n, term j‖ ≤ ∑ j ∈ Finset.range n, ‖term j‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, M * D := Finset.sum_le_sum (fun j _ => each j)
      _ = (n : ℝ) * (M * D) := by simp
  calc
    ‖(A ^ n) (x 0) + ∑ j ∈ Finset.range n, term j‖ ≤
        ‖(A ^ n) (x 0)‖ + ‖∑ j ∈ Finset.range n, term j‖ := norm_add_le _ _
    _ ≤ M * ‖x 0‖ + (n : ℝ) * (M * D) := add_le_add (powerBound n _) terms
    _ = M * (‖x 0‖ + (n : ℝ) * D) := by ring

/-!
**Exercise 11C.** Assume a local defect bound C h^(p+1), an initial
error bound I h^p, and a final grid point with n h≤T. Derive a
global error bound of order p. Solution. Apply the stability estimate.
Rewrite n C h^(p+1) as (n h) C h^p. Since C and h are nonnegative,
replace n h by T. The result is M(I+TC)h^p, with an explicit prefactor.
-/
theorem linear_mesh_order {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (A : Module.End ℝ E) (x d : ℕ → E) (M C I h T : ℝ) (p n : ℕ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (mesh : 0 ≤ h) (horizon : (n : ℝ) * h ≤ T)
    (powerBound : ∀ k v, ‖(A ^ k) v‖ ≤ M * ‖v‖)
    (initial : ‖x 0‖ ≤ I * h ^ p)
    (defectBound : ∀ j, ‖d j‖ ≤ C * h ^ (p + 1))
    (step : ∀ j, x (j + 1) = A (x j) + d j) :
    ‖x n‖ ≤ M * (I + T * C) * h ^ p := by
  have bound := linear_defect_bound A x d M (C * h ^ (p + 1))
    hM powerBound defectBound step n
  have scale : 0 ≤ C * h ^ p := mul_nonneg hC (pow_nonneg mesh _)
  have defects : (n : ℝ) * (C * h ^ (p + 1)) ≤ T * C * h ^ p := by
    calc
      (n : ℝ) * (C * h ^ (p + 1)) = ((n : ℝ) * h) * (C * h ^ p) := by
        rw [pow_succ]
        ring
      _ ≤ T * (C * h ^ p) := mul_le_mul_of_nonneg_right horizon scale
      _ = T * C * h ^ p := by ring
  calc
    ‖x n‖ ≤ M * (‖x 0‖ + (n : ℝ) * (C * h ^ (p + 1))) := bound
    _ ≤ M * (I * h ^ p + T * C * h ^ p) :=
      mul_le_mul_of_nonneg_left (add_le_add initial defects) hM
    _ = M * (I + T * C) * h ^ p := by ring

/-!
**Exercise 11F.** Use the mesh-order estimate along a sequence of
meshes tending to zero. Assume that the stability and defect
constants are uniform across the meshes, and that the method has
positive order. Show that the final error tends to zero.
Solution. Write the positive order as p+1. The error norm is
nonnegative and bounded by a fixed constant times hₖ^(p+1).
Continuity of powers and multiplication gives a zero limit for
the upper bound. Squeeze the error norm.
-/
theorem linear_mesh_converges {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (A : ℕ → Module.End ℝ E) (x d : ℕ → ℕ → E) (h : ℕ → ℝ) (count : ℕ → ℕ)
    (M C I T : ℝ) (p : ℕ)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (mesh : ∀ k, 0 ≤ h k)
    (small : Filter.Tendsto h Filter.atTop (nhds 0))
    (horizon : ∀ k, (count k : ℝ) * h k ≤ T)
    (powerBound : ∀ k j v, ‖(A k ^ j) v‖ ≤ M * ‖v‖)
    (initial : ∀ k, ‖x k 0‖ ≤ I * (h k) ^ (p + 1))
    (defectBound : ∀ k j, ‖d k j‖ ≤ C * (h k) ^ (p + 2))
    (step : ∀ k j, x k (j + 1) = A k (x k j) + d k j) :
    Filter.Tendsto (fun k => ‖x k (count k)‖) Filter.atTop (nhds 0) := by
  have decay : Filter.Tendsto (fun k => M * (I + T * C) * h k ^ (p + 1))
      Filter.atTop (nhds 0) := by
    simpa using (small.pow (p + 1)).const_mul (M * (I + T * C))
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k =>
    linear_mesh_order (A k) (x k) (d k) M C I (h k) T (p + 1) (count k)
      hM hC (mesh k) (horizon k) (powerBound k) (initial k) (defectBound k) (step k)) decay

/-!
### A root condition in a two-step family

For the recurrence studied earlier in this chapter, the characteristic
polynomial is (z−1)(z−r). A zero-stability estimate means that one
constant bounds every homogeneous solution at every step in terms of
the two initial data. We measure those data by |u₀|+|u₁−u₀|. Using
|u₀|+|u₁| instead gives an equivalent notion by the triangle inequality.
-/
def TwoStepZeroStable (r : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ (u : ℕ → ℝ), (∀ n, u (n + 2) = u (n + 1) + r * (u (n + 1) - u n)) →
      ∀ n, |u n| ≤ K * (|u 0| + |u 1 - u 0|)

/-!
**Sufficiency.** When |r|≤1 and r<1, the earlier drift estimate applies.
Decompose uₙ as u₀ plus the drift and use the triangle inequality.
Taking K=1+2/(1−r) bounds both coefficients on the initial data.
The endpoint r=−1 is admissible because its root is distinct from 1.
-/
theorem twoStep_stable_of_roots (r : ℝ) (inside : |r| ≤ 1) (strict : r < 1) :
    TwoStepZeroStable r := by
  have positive : 0 < 1 - r := sub_pos.mpr strict
  have cpos : 0 ≤ 2 / (1 - r) := div_nonneg (by norm_num) positive.le
  refine ⟨1 + 2 / (1 - r), by linarith, ?_⟩
  intro u step n
  have drift := two_step_drift_bound u r inside strict step n
  have triangle := abs_add_le (u n - u 0) (u 0)
  rw [sub_add_cancel] at triangle
  have rearrange : 2 * |u 1 - u 0| / (1 - r) =
      (2 / (1 - r)) * |u 1 - u 0| := by ring
  rw [rearrange] at drift
  nlinarith only [triangle, drift, abs_nonneg (u 1 - u 0),
    mul_nonneg cpos (abs_nonneg (u 0))]

/-!
**Necessity.** The repeated root r=1 admits uₙ=n. Its initial
size is one, while uₙ eventually exceeds any proposed bound.
If |r|>1, the sequence uₙ=rⁿ satisfies the recurrence exactly.
Its magnitude grows without bound: for q=|r|>1, induction gives
qⁿ≥1+n(q−1). An integer n can make the latter exceed the proposed
bound times the fixed initial size. These two witnesses prove that
every stable member of the family has |r|≤1 and r<1.
-/
theorem twoStep_root_condition (r : ℝ) :
    TwoStepZeroStable r ↔ |r| ≤ 1 ∧ r < 1 := by
  constructor
  · intro stable
    obtain ⟨K, _, bound⟩ := stable
    have inside : |r| ≤ 1 := by
      by_contra outside
      have large : 1 < |r| := lt_of_not_ge outside
      let u : ℕ → ℝ := fun n => r ^ n
      have step (n : ℕ) : u (n + 2) = u (n + 1) + r * (u (n + 1) - u n) := by
        simp only [u, pow_succ r (n + 1), pow_succ r n]
        ring
      have grows (n : ℕ) : 1 + (n : ℝ) * (|r| - 1) ≤ |r| ^ n := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.cast_succ, pow_succ]
          have scaled := mul_le_mul_of_nonneg_right ih (abs_nonneg r)
          have extra := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (|r| - 1))
          nlinarith only [scaled, extra]
      obtain ⟨n, hn⟩ := exists_nat_gt ((K * (1 + |r - 1|)) / (|r| - 1))
      have exceeds := (div_lt_iff₀ (sub_pos.mpr large)).mp hn
      have fixed := bound u step n
      simp only [u, pow_zero, pow_one, abs_one, abs_pow] at fixed
      linarith only [fixed, exceeds, grows n]
    refine ⟨inside, lt_of_le_of_ne ((abs_le.mp inside).2) ?_⟩
    intro repeated
    subst r
    let u : ℕ → ℝ := fun n => n
    have step (n : ℕ) : u (n + 2) = u (n + 1) + 1 * (u (n + 1) - u n) := by
      simp only [u, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    obtain ⟨n, hn⟩ := exists_nat_gt K
    have fixed := bound u step n
    simp [u, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at fixed
    exact (not_le_of_gt hn) fixed
  · rintro ⟨inside, strict⟩
    exact twoStep_stable_of_roots r inside strict

/-!
**Exercise 11D.** Apply the criterion to BDF2 on the zero differential
equation. Its homogeneous formula is 3uₙ₊₂−4uₙ₊₁+uₙ=0.
Solving for the next value gives this family's recurrence with
r=1/3. The second root lies inside the unit disk, so the criterion
gives zero stability.
-/
theorem bdf2_zero_stability : TwoStepZeroStable (1 / 3) := by
  apply (twoStep_root_condition _).mpr
  norm_num

/-!
**Exercise 11E.** Verify that BDF2 differentiates a quadratic exactly
and find the derivative error on a cubic. In the backward
difference, combine values at t, t−h and t−2h with coefficients
3, −4 and 1, then divide by 2h. Expanding each cubic cancels its
constant, quadratic-in-h and mixed terms as appropriate. The result
is the derivative polynomial at t minus 2d h², where d is the cubic
coefficient. On a quadratic d=0, so no error remains.
-/
theorem bdf2_cubic_consistency (a b c d t h : ℝ) (nonzero : h ≠ 0) :
    (3 * cubic a b c d t - 4 * cubic a b c d (t - h) +
      cubic a b c d (t - 2 * h)) / (2 * h) =
      b + 2*c*t + 3*d*t^2 - 2*d*h^2 := by
  unfold cubic
  field_simp
  ring

/-!
## 12. Stiffness and absolute stability

For the linear test equation, a step is absolutely stable when its
multiplier has absolute value at most one. A stiff problem can contain
strongly decaying modes that force an explicit method to take much smaller
steps than the phenomena of interest would otherwise require. The real
negative axis is the simplest place to see this restriction.

Euler's multiplier 1 + z has absolute value at most one precisely when
−2 ≤ z ≤ 0. The implicit trapezoidal multiplier (1 + z/2)/(1 − z/2) is
bounded by one for every real z ≤ 0. Its denominator is then strictly
positive, which is essential when clearing the division in an inequality.
-/
theorem euler_real_stability (z : ℝ) : |1 + z| ≤ 1 ↔ -2 ≤ z ∧ z ≤ 0 := by
  rw [abs_le]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem trapezoidal_real_stability (z : ℝ) (nonpositive : z ≤ 0) :
    |(1 + z / 2) / (1 - z / 2)| ≤ 1 := by
  have denominator : 0 < 1 - z / 2 := by linarith
  rw [abs_div, abs_of_pos denominator, div_le_iff₀ denominator, one_mul, abs_le]
  exact ⟨by linarith, by linarith⟩

/-!
**Exercise 12A.** Test an explicit Euler step with z = −3.
Solution. Its multiplier is −2, with magnitude two. An exact solution
of a real negative test equation decays, but this numerical mode grows.
-/
theorem euler_stiff_example : 1 < |1 + (-3 : ℝ)| := by
  norm_num

/-!
**Exercise 12B.** Calculate the trapezoidal factor when z = −6.
Solution. The numerator is −2 and the denominator is 4, so the factor
is −1/2. The numerical sequence alternates in sign while its amplitude
shrinks. Absolute stability alone does not force monotone decay.
-/
theorem trapezoidal_stiff_example :
    (1 + (-6 : ℝ) / 2) / (1 - (-6 : ℝ) / 2) = -1 / 2 := by
  norm_num

/-!
### Absolute stability of the theta family

The theta family uses a fraction θ of the new derivative and a
fraction 1−θ of the old one. On the linear test equation with
step parameter z, solving the update gives amplification factor
(1+(1−θ)z)/(1−θz). We write z=x+iy. The squared numerator
and denominator magnitudes are sums of two real squares, so the
comparison can be checked without dividing by a complex number.

**Cancellation identity.** Expand both squared magnitudes and
subtract the numerator magnitude squared from the denominator
magnitude squared. The linear part is −2x. The quadratic part
is (2θ−1)(x²+y²). This identity is useful because the two
terms now have independently visible signs.
-/
def thetaNumeratorSq (θ x y : ℝ) : ℝ :=
  (1 + (1 - θ) * x) ^ 2 + ((1 - θ) * y) ^ 2

def thetaDenominatorSq (θ x y : ℝ) : ℝ :=
  (1 - θ * x) ^ 2 + (θ * y) ^ 2

theorem theta_squared_gap (θ x y : ℝ) :
    thetaDenominatorSq θ x y - thetaNumeratorSq θ x y =
      -2 * x + (2 * θ - 1) * (x ^ 2 + y ^ 2) := by
  unfold thetaDenominatorSq thetaNumeratorSq
  ring

/-!
**Denominator check.** For θ≥0 and x≤0, the real denominator
component 1−θx is at least one, so the denominator magnitude
squared is positive. Consequently comparing the squared
magnitudes is equivalent to asking whether the absolute
amplification factor is at most one.
-/
theorem theta_left_denominator_pos (θ x y : ℝ) (nonnegative : 0 ≤ θ)
    (left : x ≤ 0) : 0 < thetaDenominatorSq θ x y := by
  have product := mul_nonpos_of_nonneg_of_nonpos nonnegative left
  have realPart : 0 < 1 - θ * x := by linarith
  unfold thetaDenominatorSq
  exact add_pos_of_pos_of_nonneg (pow_pos realPart _) (sq_nonneg _)

/-!
**Half-plane criterion.** The theta method is absolutely stable on
the closed left half-plane precisely when θ≥1/2, in the usual
parameter range 0≤θ≤1. For sufficiency, both terms in the gap
are nonnegative when θ≥1/2 and x≤0. For necessity, test z=i.
At this point the linear term in the gap vanishes and the
quadratic part is exactly 2θ−1. The proof states the squared
comparison, which by the denominator lemma gives the usual
amplification criterion for admissible θ.
-/
theorem theta_half_plane_criterion (θ : ℝ) :
    (∀ x y : ℝ, x ≤ 0 → thetaNumeratorSq θ x y ≤ thetaDenominatorSq θ x y) ↔
      1 / 2 ≤ θ := by
  constructor
  · intro stable
    have test := stable 0 1 le_rfl
    have gap := theta_squared_gap θ 0 1
    norm_num at gap
    linarith only [test, gap]
  · intro threshold x y left
    apply sub_nonneg.mp
    rw [theta_squared_gap]
    exact add_nonneg (by linarith)
      (mul_nonneg (by linarith) (add_nonneg (sq_nonneg x) (sq_nonneg y)))

/-!
**Exercise 12C.** Show that integrating an affine derivative from
time zero to h is exact for every initial slope and slope change
only when θ=1/2. Solution. The exact increment for derivative
a+bt is ha+bh²/2. The theta rule gives ha+θbh². Testing b=1
and h=1 forces θ=1/2. Substitution then gives equality for all
inputs.
-/
theorem theta_affine_exact_iff (θ : ℝ) :
    (∀ a b h : ℝ, h * ((1 - θ) * a + θ * (a + b * h)) =
      h * a + b * h ^ 2 / 2) ↔ θ = 1 / 2 := by
  constructor
  · intro exactRule
    have test := exactRule 0 1 1
    norm_num at test
    exact test
  · rintro rfl a b h
    ring

/-!
**Exercise 12D.** Prove that no theta rule integrates both affine
and quadratic derivatives exactly for every step length. Solution.
Affine exactness forces θ=1/2. For derivative t² over the unit
interval the corresponding theta increment is one half, whereas
the exact integral is one third. This is an order restriction for
the theta family.
-/
theorem theta_affine_and_quadratic_impossible (θ : ℝ)
    (affine : ∀ a b h : ℝ, h * ((1 - θ) * a + θ * (a + b * h)) =
      h * a + b * h ^ 2 / 2) :
    ¬ (∀ h : ℝ, h * (θ * h ^ 2) = h ^ 3 / 3) := by
  intro quadratic
  have value := (theta_affine_exact_iff θ).mp affine
  have test := quadratic 1
  rw [value] at test
  norm_num at test

/-!
## References and further study

- Nicholas J. Higham, *Accuracy and Stability of Numerical Algorithms*,
  second edition. See the chapters on floating-point arithmetic,
  summation, and Gaussian elimination.
- Lloyd N. Trefethen and David Bau III, *Numerical Linear Algebra*.
  See the lectures on conditioning, Gaussian elimination, and eigenvalue
  iterations.
- Ernst Hairer, Syvert P. Nørsett, and Gerhard Wanner,
  *Solving Ordinary Differential Equations I: Nonstiff Problems*.
  See the chapters on Runge–Kutta methods and multistep convergence.
- Ernst Hairer and Gerhard Wanner,
  *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*.
  See its treatment of stiffness and stability regions.

The formal development includes convergence of exact bisection,
Lagrange reproduction on arbitrary finite grids, the radix-two
butterfly count, and a convergence estimate from uniform bounds on
linear state-transition powers and local defects. It also checks
the root condition for a two-step family, BDF2 consistency on cubics,
and the half-plane stability and order restriction of theta methods.

The general Runge phenomenon, whole-program floating-point error
analysis, smooth-function quadrature error estimates, general
eigensolvers, and the general Dahlquist equivalence and barrier
theorems require additional development. In particular, the
two-step root criterion and the theta-family order restriction are
specialized results.
-/

end

end MathBooks.NumericalError
