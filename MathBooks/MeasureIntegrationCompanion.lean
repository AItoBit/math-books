import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option warningAsError true
set_option doc.verso.suggestions false

open Set MeasureTheory
namespace MathBooks.MeasureIntegrationCompanion


/-!

-/

/-!
# Measure and Integration
## A proof companion

This short graduate study edition develops the estimates that make measure and integration useful in proofs. It assumes elementary set theory, real analysis and the language of functions. The examples concern measurable sets and real-valued functions. The code uses Mathlib's general measure spaces, so the same arguments apply to counting measure and Lebesgue measure.

The motivating source is Duc-Tam Nguyen, *Math 3.0, Volume N6: Measure*, version 0.1.93 (2026), licensed CC BY-NC-SA 4.0. This companion is an independently written adaptation distributed under the same license. The selection and proofs below cover elementary measure and integral estimates. Product integration, Radon–Nikodym derivatives and differentiation of measures remain outside the formal scope of this edition.
-/

theorem cover_estimate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : ℕ → Set X) (A : Set X) (h : A ⊆ ⋃ n, s n) :
    μ A ≤ ∑' n, μ (s n) :=
  (measure_mono h).trans (measure_iUnion_le s)

/-!
# Covers and upper bounds

Suppose a set $`A` is difficult to measure directly, but we can cover it by sets $`E_n` of known size. Countable subadditivity gives
$$`\mu(A)\leq\sum_n\mu(E_n).`
The sets need not be disjoint or measurable for this inequality. A point in two covering sets may be counted twice, which explains the direction of the bound. Taking the infimum over convenient covers often produces a useful estimate.

**Proof.** Inclusion gives $`\mu(A)\leq\mu(\bigcup_n E_n)`. Countable subadditivity bounds the second term by the displayed series. These inequalities also hold when the series is infinite.

**Exercise.** If the cover has total cost at most $`\varepsilon`, what follows for $`A`?

**Solution.** Transitivity gives $`\mu(A)\leq\varepsilon`. The formal result is `cover_estimate`.
-/

theorem disjoint_union {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (h : Disjoint A B) (hB : MeasurableSet B) :
    μ (A ∪ B) = μ A + μ B :=
  measure_union h hB

/-!
# Disjoint pieces

When two measurable pieces do not overlap, their measures add. In a measure space, the identity $`\mu(A\cup B)=\mu(A)+\mu(B)` holds for disjoint measurable sets. For the formal statement below it suffices that $`B` be measurable. Extended nonnegative values allow either measure to be infinite.

**Proof.** Split the union into $`A` and $`B`. Countable additivity applied to the two pieces gives the equality. The measurability of $`B` is enough for the standard measure identity used here.

**Exercise.** Why can a cover estimate overestimate the size of a union?

**Solution.** If $`A=B` has positive finite measure, the sum is twice the measure of the union. The disjointness assumption prevents this duplication. The formal identity is `disjoint_union`.
-/

theorem subtract_subset {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (h : B ⊆ A) (hB : MeasurableSet B) (hf : μ B ≠ ⊤) :
    μ (A \ B) = μ A - μ B :=
  measure_sdiff h hB.nullMeasurableSet hf

/-!
# Removing a subset

Let $`B\subseteq A` and suppose $`\mu(B)` is finite and $`B` is measurable. Then
$$`\mu(A\setminus B)=\mu(A)-\mu(B).`
The finiteness hypothesis matters when working with extended values. Subtracting infinity from infinity cannot recover the measure of the remainder.

**Proof.** The sets $`A\setminus B` and $`B` are disjoint and their union is $`A`. Additivity gives $`\mu(A\setminus B)+\mu(B)=\mu(A)`. Since $`\mu(B)` is finite, subtraction recovers the first term.

**Exercise.** For Lebesgue measure, remove $`[1,2]` from $`[0,4]`.

**Solution.** The removed interval has measure one and the original interval has measure four. The remainder has measure three. The corresponding declaration is `subtract_subset`.
-/

theorem restricted_test {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (A B : Set X) (hB : MeasurableSet B) :
    (μ.restrict A) B = μ (B ∩ A) :=
  Measure.restrict_apply hB

/-!
# Restricting observations

A restricted measure records observations inside a chosen set $`A`. On a measurable test set $`B` it satisfies
$$`(\mu|_A)(B)=\mu(B\cap A).`
The test set is part of the input. This makes restriction useful when a local argument must be expressed using a measure on the original space.

**Proof.** The defining restriction operation evaluates measurable sets by intersection with $`A`. The order of the intersection can be exchanged by commutativity.

**Exercise.** Restrict length to $`[0,2]` and test on $`[1,3]`.

**Solution.** The intersection is $`[1,2]`, of length one. The formal statement is `restricted_test`.
-/

theorem pushforward_test {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {B : Set Y} (hB : MeasurableSet B) :
    (μ.map f) B = μ (f ⁻¹' B) :=
  Measure.map_apply hf hB

/-!
# Transporting a measure

A measurable map $`f:X\to Y` transports a measure on $`X` to a measure on $`Y`. For a measurable set $`B` in the target,
$$`(f_*\mu)(B)=\mu(f^{-1}(B)).`
A target event is measured by finding all source points that produce it. No inverse function is required.

**Proof.** Measurability ensures that the preimage of a measurable set is measurable. The definition of pushforward then gives the identity.

**Exercise.** If $`f` is constant with value $`y`, what is the mass of a measurable set containing $`y`?

**Solution.** Its preimage is all of $`X`, so its mass is $`\mu(X)`. A measurable set omitting $`y` has empty preimage and mass zero. The formal test is `pushforward_test`.
-/

theorem integral_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

/-!
# Adding integrable functions

For integrable real functions $`f` and $`g`, the integral is linear under addition:
$$`\int(f+g)\,d\mu=\int f\,d\mu+\int g\,d\mu.`
Integrability ensures that the two terms are finite real integrals in the usual analytic interpretation. The general construction first proves additivity for nonnegative simple functions, then passes to integrable functions by approximation.

**Proof idea.** Decompose each real function into its positive and negative parts. Nonnegative additivity follows from simple approximation and monotone convergence. Integrability permits subtraction of the finite terms. The formal proof below invokes the established Bochner integral theorem.

**Exercise.** If $`f` and $`g` each have integral two, find the integral of $`f+g`.

**Solution.** It is four, by linearity. The checked declaration is `integral_sum`.
-/

theorem integral_difference {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
  integral_sub hf hg

theorem integral_error {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)

/-!
# Differences and error

Suppose $`f` is an exact quantity and $`g` is an approximation. For integrable functions,
$$`\left|\int f\,d\mu-\int g\,d\mu\right|\leq\int|f-g|\,d\mu.`
This turns an error in a function into a bound on an error in its integral.

**Proof.** By linearity, the difference on the left is the integral of $`f-g`. The inequalities $`-|f-g|\leq f-g\leq |f-g|` and monotonicity bound the integral in both directions. The difference identity is checked as `integral_difference` and the bound as `integral_error`.

**Exercise.** On $`[0,1]` assume $`|f-g|\leq 0.01` everywhere.

**Solution.** Integrating the constant bound over a set of length one gives an error of at most $`0.01`.
-/

theorem integral_scale {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (c : ℝ) :
    (∫ x, c * f x ∂μ) = c * ∫ x, f x ∂μ :=
  integral_const_mul c f

/-!
# Scaling

Multiplication by a real constant $`c` commutes with integration:
$$`\int cf\,d\mu=c\int f\,d\mu.`
For a negative constant, the positive and negative parts exchange roles. For zero, both sides vanish. In Lean the Bochner integral is a total function, with a default value of zero for nonintegrable functions.

**Proof.** Scalar multiplication is continuous and linear. The integral construction preserves scalar multiplication for integrable functions, and nonintegrability is preserved by multiplication by a nonzero constant. The zero case is immediate. Mathlib packages this as `integral_scale`.

**Exercise.** If $`\int f\,d\mu=3`, evaluate the integral of $`-2f`.

**Solution.** The answer is $`-6` by the scalar identity.
-/

theorem integral_order {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg h

theorem integral_agree {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    (∫ x, f x ∂μ) = ∫ x, g x ∂μ :=
  integral_congr_ae h

/-!
# Order and null sets

Integral inequalities only need to hold almost everywhere. If integrable functions satisfy $`f\leq g` except on a null set, then $`\int f\,d\mu\leq\int g\,d\mu`. The difference $`g-f` is nonnegative almost everywhere.

**Proof.** The integral of an almost everywhere nonnegative integrable function is nonnegative. Apply this to $`g-f` and use the difference rule. The checked statement is `integral_order`.

**Exercise.** On the unit interval, change the value of a function at one point. Does its Lebesgue integral change?

**Solution.** A singleton has Lebesgue measure zero. The functions agree almost everywhere, so their integrals agree by `integral_agree`.
-/

theorem integral_absolute {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f

/-!
# Absolute values

For a real integrable function, the absolute value of the integral is bounded by the integral of the absolute value. This is the integral analogue of the triangle inequality for finite sums.

**Proof.** Since $`-|f|\leq f\leq |f|`, monotonicity bounds the integral from above and below. The same estimate follows from the norm inequality for the Bochner integral. The formal declaration is `integral_absolute`.

**Exercise.** Can the inequality be strict?

**Solution.** Yes. On $`[0,2]` take $`f=1` on $`[0,1]` and $`f=-1` on $`(1,2]`. Its integral is zero and the integral of its absolute value is two.
-/

theorem null_cover {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : ℕ → Set X) (A : Set X) (h : A ⊆ ⋃ n, s n)
    (hz : ∀ n, μ (s n) = 0) : μ A = 0 := by
  apply le_antisymm _ bot_le
  simpa [hz] using cover_estimate μ s A h

/-!
# Null covers

A countable union of null sets is null. Any subset of that union has outer measure zero as well. This observation lets us combine countably many almost-everywhere statements into a single statement on a common full-measure set.

**Proof.** Apply the cover bound. Each summand is zero, so the series is zero. Nonnegativity then forces $`\mu(A)=0`. This is `null_cover`.

**Exercise.** If $`f_n=g_n` almost everywhere for each natural number $`n`, can all equalities hold simultaneously almost everywhere?

**Solution.** Yes. Take the union of their exceptional null sets. Countable subadditivity makes that union null.
-/

/-!
# Reading the formal proofs

Each declaration in the companion is compiled against the repository's pinned Lean 4 and Mathlib versions. The formal statements record the precise assumptions, including measurability and integrability where needed. A proof that invokes a library theorem is checked by Lean's kernel through the theorem's existing proof.

For further study, compare the hypotheses of the declarations with their mathematical explanations. In particular, distinguish a measurable set from an arbitrary subset and a pointwise inequality from an almost-everywhere inequality. The next steps in a full course are product measures, convergence theorems and the Radon–Nikodym theorem.

**Reference.** Duc-Tam Nguyen, *Math 3.0, Volume N6: Measure*, version 0.1.93, 2026, CC BY-NC-SA 4.0. For formal statements and their dependencies, consult the Mathlib measure theory and Bochner integration libraries.
-/

end MathBooks.MeasureIntegrationCompanion
