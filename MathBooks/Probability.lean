-- Adapted and extended Lean proofs from AItoBit/mathematics, third year.
-- Source revision 18864285e68a6fa27bd9a294659cf79518f14324 (Apache-2.0).
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.CDF
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Process.Indistinguishable

import Mathlib.Data.Set.SymmDiff
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

namespace MathBooks.Probability

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology

/-!
# Probability and measure

A detector records a signal once a minute. Its error rate varies with time.
Can it fail infinitely often? If two detectors agree almost surely at each
instant, will they produce the same entire record? Two different answers emerge in Chapter 19.
The key is the order in which the observer chooses the time and the outcome.

Reading routes. If this is your first probability course, begin with the
models in Chapters 20–33. Chapters 34–40 add transforms and densities.
Continue with Chapters 41–46 for concentration, Markov chains and random
walks. The notation in that part starts afresh with finite sums.

Reading routes. For a measure theory course read Chapters 1–14 in order.
For statistical limits take Chapters 1–5, 16 and 17. Compare the finite
variance estimate in Chapter 42 with the weaker moment assumptions in
Chapter 16. For decisions under uncertainty read Chapters 1–4, 6, 15 and
18. For the detector problem read Chapters 1, 2, 7, 12 and 19.

Prerequisites. We use sets, functions, sequences, real limits and basic topology.
The Borel sets of a metric space form the smallest σ-algebra containing the open sets.
A sequence tends to a limit if eventually it belongs to each neighborhood of that limit.
Lean writes this as Tendsto with the filter atTop. We use ℕ starting at zero.

Conventions. A measure takes values in the nonnegative extended reals, written
ℝ≥0∞, which include infinity. Addition extends by absorbing infinity, and zero
times infinity is zero. ENNReal.ofReal truncates negative numbers to zero.
For an event A of finite measure, μ.real A is its ordinary real mass.
An assertion holds almost everywhere, or almost surely for probability, if its
failure set has measure zero. The symbols ∀ᵐ and =ᵐ express this convention.
Proofs use Mathlib for the underlying constructions of measures, integrals and
limits. The prose explains each argument and the code records its precise scope.
-/

/-!
## 1. Events and repeated trials

A sample space Ω lists the possible outcomes. A σ-algebra contains Ω and is
closed under complements and countable unions. Its members are events. A
measure assigns zero to the empty event and assigns to a countable union of
pairwise disjoint events the sum of their masses. In a probability space the
total mass P(Ω) is one. If A ⊆ B are events, adding the nonnegative mass of
the part of B outside A gives P(A) ≤ P(B). A nonnegative series is the
supremum of its finite partial sums. Lean writes this sum with ∑'.

Definition. For an arbitrary subset A, its outer mass is the infimum of the
masses of measurable supersets of A. Enlarging A leaves fewer choices, so
outer mass is monotone. For an event A, choosing A itself recovers its
measure. Lean writes μ A in both cases. This convention explains why some
results require no measurability assumption on A.

Scope. No independence is assumed. The interval model uses Lebesgue measure,
which gives each half-open interval its length. For example, Ioc a b in Lean
is the set of x satisfying a < x ≤ b. The notation Aᶜ means the complement
relative to the whole sample space.
-/

section Events

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. If A is an event then the probability of its complement is one minus
the probability of A.

Proof. The disjoint union of A and its complement is Ω. Additivity gives
P(A) + P(Aᶜ) = 1. Both summands are finite, so subtraction gives the identity.
-/

theorem complement_mass [IsProbabilityMeasure μ] {A : Set Ω} (hA : MeasurableSet A) :
    μ Aᶜ = 1 - μ A :=
  prob_compl_eq_one_sub hA

/-!
Example. Suppose two alarms ring on events A and B. The mass of at least one
alarm plus the mass of simultaneous alarms equals the sum of their individual
masses. Lean only needs measurability of B.

Proof. Split A into its portions outside and inside B. Replace the union by
the disjoint union of the outside portion and B. The intersection restores
the inside portion once. This splitting also works for outer mass of an
arbitrary A because a measurable set splits outer mass additively.
-/

theorem overlap_balance {A B : Set Ω} (hB : MeasurableSet B) :
    μ (A ∪ B) + μ (A ∩ B) = μ A + μ B :=
  measure_union_add_inter A hB

/-!
Theorem. The probability of seeing at least one alarm is bounded by the sum of
the individual probabilities. The same bound holds for outer masses of any
countable family of subsets.

Proof. For measurable sets, remove all earlier sets from each successively.
The remainders are disjoint, have the same union and have masses bounded by
the original terms. Apply countable additivity. For arbitrary sets, take a
measurable superset of equal outer mass for each term and use monotonicity.
Such an envelope comes from intersecting measurable covers whose masses approach
the infimum defining outer mass. For infinite outer mass use the whole space.
-/

theorem countable_subadditivity (A : ℕ → Set Ω) :
    μ (⋃ n, A n) ≤ ∑' n, μ (A n) :=
  measure_iUnion_le A

/-!
Example. A uniform draw in the interval open at zero and closed at one can
be modeled by restricting length to that interval. This is a probability measure.

Proof. Restricting length to the sampling interval leaves only the
intersection of each event with that interval. Taking the event to be the
whole line leaves the interval itself, of length 1 − 0 = 1. This verifies
the defining normalization.
-/

theorem unit_interval_probability : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

/-!
Exercise. For a uniform draw as above and cutoffs a ≥ 0 and b ≤ 1, calculate
the probability of a draw strictly greater than a and at most b.

Hint. Test the order b ≤ a as well.

Solution. Every point satisfying the two inequalities is already in the
sampling interval. Restriction leaves this event unchanged. Its length is b − a
if a < b and zero otherwise. The positive part handles both orders at once.
-/

theorem unit_interval_measure_of_subinterval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)) (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb), Real.volume_Ioc]

/-!
Theorem. Suppose each event is contained in its predecessor and the total
mass is finite. Then μ(Aₙ) tends to the mass of the intersection of all the
events. Chapter 9 will show how much of the finiteness assumption we need.

Proof. Take complements. They increase, and their successive disjoint
increments, starting with the first complement, have union equal to the union
of the complements. Countable additivity identifies the limiting partial
sum with the mass of that union. Subtract the partial sums and their limit
from the same finite total to return to the original events.
-/

theorem continuity_from_above [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hA : Antitone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    ⟨0, measure_ne_top _ _⟩

/-!
Workshop. A detector can fail at trial n on event Aₙ. Suppose the sum of the
failure probabilities is finite. Prove that infinitely many failures have
probability zero.

Hint. An outcome with infinitely many failures has a failure after every cutoff.

Solution. For a cutoff N, let U be the union of Aₙ over n ≥ N. An outcome
has infinitely many failures exactly when it lies in every such tail union.
Their intersection is the limit superior, written limsup A atTop. Its mass
is at most that of U, which is at most the sum of the failure probabilities
from N onward. As N grows, the partial sums approach their finite total, so
these tails tend to zero. The same nonnegative mass is bounded by every tail
and must be zero. This argument works for outer masses as well.
-/

theorem first_borel_cantelli {A : ℕ → Set Ω} (hs : (∑' n, μ (A n)) ≠ ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero hs

end Events

/-!
## 2. Measuring an observation

An observation T sends outcomes in Ω to readings in E. When the sensor
reports a value in B, the corresponding event in Ω consists of all ω with
T(ω) in B. This is the inverse image of B. The observation is measurable if
every measurable B has measurable inverse image. Its law, or pushforward, is
the measure on E that assigns each such B the mass of its inverse image.
Lean calls it μ.map T.

Scope. We construct laws on measurable spaces. A family C generates the
smallest σ-algebra containing it, written generateFrom C. A π-system is a
family closed under intersections of two members when the intersection is
nonempty. We will use one containing the whole space to identify finite laws.
-/

section Observations

variable {Ω E G : Type*} [MeasurableSpace Ω]

/-!
Lemma. To verify measurability into a generated σ-algebra, it suffices to
check inverse images of its generators.

Proof. Collect all sets whose inverse images are measurable. The inverse
image of the whole space is Ω and inverse images commute with complements
and countable unions. The collection is a σ-algebra containing each generator,
so minimality includes the entire generated σ-algebra.
-/

theorem measurable_on_generators {C : Set (Set E)} {f : Ω → E}
    (h : ∀ A ∈ C, MeasurableSet (f ⁻¹' A)) : @Measurable Ω E _ (generateFrom C) f :=
  measurable_generateFrom h

/-!
Lemma. Measurable processing of a measurable reading is measurable.

Proof. For any measurable output event, first pull back through the processing
map and then through the reading. Both steps preserve measurability. Their
result is the inverse image under the composite.
-/

theorem composition_measurable [MeasurableSpace E] [MeasurableSpace G] {f : Ω → E}
    {g : E → G} (hf : Measurable f) (hg : Measurable g) : Measurable (g ∘ f) :=
  hg.comp hf

/-!
Theorem. The mass of a measurable event under the law of a measurable
observation is the mass of its inverse image.

Proof. Assign to each measurable event the mass of its inverse image. The empty
set pulls back to the empty set and disjoint unions pull back to disjoint
unions. Thus these assignments define a measure. The pushforward construction
agrees with these prescribed values on the measurable sets.
-/

theorem pushforward_on_events [MeasurableSpace E] (μ : Measure Ω) {f : Ω → E}
    (hf : Measurable f) {A : Set E} (hA : MeasurableSet A) :
    Measure.map f μ A = μ (f ⁻¹' A) :=
  Measure.map_apply hf hA

/-!
Example. Calibrate a measurement X using a measurable function g. Taking the
law first and calibrating afterwards gives the same measure as taking the law
of the calibrated measurement.

Proof. Test both measures on a measurable set B. The first takes two inverse
images, through g and then X. The second takes a single inverse image through
their composite. The resulting events coincide point by point. Measures
are equal if they agree on every measurable set.
-/

theorem law_of_processing [MeasurableSpace E] [MeasurableSpace G]
    (μ : Measure Ω) {X : Ω → E} {g : E → G} (hX : Measurable X) (hg : Measurable g) :
    (μ.map X).map g = μ.map (g ∘ X) := by
  ext B hB
  rw [pushforward_on_events _ hg hB, pushforward_on_events _ hX (hg hB),
    pushforward_on_events _ (composition_measurable hX hg) hB]
  rfl

/-!
Exercise. Let X be a measurable real reading and b a real threshold. Express
the mass of the closed half-line ending at b under the law of X using only
an event in Ω.

Hint. The half-line ending at b is closed, hence Borel.

Solution. The inverse image of the half-line consists of the outcomes
satisfying X(ω) ≤ b. By the pushforward formula its mass under μ equals the
requested mass under μ.map X. The endpoint is included, so any mass at
exactly b counts.
-/

theorem threshold_probability (μ : Measure Ω) {X : Ω → ℝ} (hX : Measurable X) (b : ℝ) :
    μ.map X (Iic b) = μ {ω | X ω ≤ b} :=
  pushforward_on_events _ hX measurableSet_Iic

/-!
Theorem. If a finite measure and another measure agree on a generating
π-system containing the whole space, the two measures coincide.

Proof. Agreement on Ω makes both totals finite and equal. The measurable
sets of agreement contain Ω and are closed under differences of nested
members by finite subtraction and under countable disjoint unions by
additivity. Call a family with these three properties a Dynkin system.
Intersect all Dynkin systems containing the tests to obtain the smallest
one, D. It is contained in the family of agreement.

Fix a test A. The members B of D for which A ∩ B belongs to D form another
Dynkin system. Indeed, A ∩ Ω is A, and intersection with A commutes with
nested differences and disjoint unions. This system contains every test by
the π-system property, since the empty set belongs to D too. Minimality
shows that A intersects every member of D inside D. Fixing an arbitrary
member in place of A now gives the same conclusion, since the first step
supplies all tests.

Hence D is closed under intersections. Taking differences from Ω gives
complements, so finite unions are available as well. To take a countable
union, remove all earlier members from each set and unite the disjoint
pieces. Thus D is a σ-algebra containing the generators, and the measures
agree on every event.
-/

theorem equal_on_tests {μ ν : Measure Ω} [IsFiniteMeasure μ]
    {C : Set (Set Ω)} (hg : ‹MeasurableSpace Ω› = generateFrom C) (hp : IsPiSystem C)
    (hu : univ ∈ C) (h : ∀ A ∈ C, μ A = ν A) : μ = ν := by
  exact Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ univ) hg hp
    (Set.iUnion_const univ) (fun _ ↦ hu) (fun _ ↦ measure_ne_top _ _) h

/-!
Workshop. Two measurable sensors on one probability space have equal
probabilities of registering in each test set of a generating π-system
containing the whole output space. Show that their laws are identical.

Hint. Apply the preceding theorem in the space of readings.

Solution. Both laws have total one because the inverse image of the whole
output space is Ω. Every test is measurable by generation, so each sensor's
probability for that test is exactly the corresponding law's mass. The
hypothesis gives agreement on tests and the theorem extends it to all events.
-/

theorem identify_laws [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    {C : Set (Set E)} (hg : ‹MeasurableSpace E› = generateFrom C) (hp : IsPiSystem C)
    (hu : univ ∈ C) (h : ∀ A ∈ C, μ (X ⁻¹' A) = μ (Y ⁻¹' A)) : μ.map X = μ.map Y := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  apply equal_on_tests hg hp hu
  intro A hA
  have ha : MeasurableSet A := hg ▸ measurableSet_generateFrom hA
  rw [pushforward_on_events _ hX ha, pushforward_on_events _ hY ha, h A hA]

end Observations

/-!
## 3. Integrals and limits

An indicator takes the value one on a specified set and zero elsewhere. A
simple function takes finitely many values on measurable pieces. Integrate a
nonnegative simple function by multiplying each value by the measure of its
piece and adding. The nonnegative integral ∫⁻ of f is the supremum of these
sums over all simple functions between zero and f. This definition also
gives a lower integral for an arbitrary nonnegative f.

For real f the positive part is max(f, 0) and the negative part is max(−f,
0). Their difference is f and their sum is its absolute value. Integrability
means that f agrees almost everywhere with a measurable function and has
finite integral of its absolute value. Its signed integral ∫ is then the
difference of the integrals of the two parts. On a probability space we call
this integral the expectation.

Scope. Nonnegative integrals may be infinite. For signed formulas we require
integrability. Modifying a function on a null set preserves the integral,
because a simple lower approximation can be set to zero on a measurable null
envelope without changing its integral. For real readings, strong
measurability agrees with Borel measurability. The prefix AE in Lean allows
agreement with such a reading off a null set.
-/

section Integration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. An almost everywhere inequality between nonnegative functions passes
to their integrals.

Proof. Remove a measurable null envelope of the exceptional set. Every simple
function below the smaller function, set to zero on the envelope, now lies
below the larger one. Take the supremum of their unchanged integrals.
-/

theorem nonnegative_integral_monotone {f g : Ω → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ x, g x ∂μ :=
  lintegral_mono_ae h

/-!
Theorem. For a sequence of measurable nonnegative functions increasing almost
everywhere, the integral of the pointwise supremum equals the supremum of
the integrals.

Proof. Discard a measurable null envelope of the exceptional set by setting
all terms to zero there. Monotonicity puts the supremum of the integrals
below the integral of the supremum. To prove the reverse bound, take a
nonnegative simple function s with finite values below the pointwise
supremum. Fix 0 < c < 1. The sets where the nth function dominates c times s
increase to the whole space. At zeros of s this is automatic. At positive
values the factor c leaves a strict margin below the supremum.

On each of the finitely many pieces of s the masses of the covered parts
increase to the full mass by countable additivity on successive increments.
Thus the supremum of the integrals is at least c times the integral of s.
Let c increase to one, then take the supremum over s. Simple functions with
infinite values give the same supremum by truncating their finitely many
levels.
-/

theorem monotone_convergence {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hm : ∀ᵐ x ∂μ, Monotone (fun n ↦ f n x)) :
    (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ :=
  lintegral_iSup_ae hf (fun n ↦ hm.mono (fun _ hx ↦ hx (Nat.le_succ n)))

/-!
Lemma. The integral of a nonnegative linear combination of two measurable
nonnegative functions equals the same combination of their integrals.

Proof. For simple functions pass to the common partition and distribute the
finite sums. For each general function truncate at level n and round down to
multiples of 2⁻ⁿ. These measurable approximations increase to the original
function. Apply monotone convergence to each approximation and to their
linear combination. An infinite coefficient gives zero on a zero term and
infinity as soon as the corresponding term is positive.
-/

theorem nonnegative_integral_linear {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (a b : ℝ≥0∞) :
    (∫⁻ x, a * f x + b * g x ∂μ) = a * (∫⁻ x, f x ∂μ) + b * (∫⁻ x, g x ∂μ) := by
  rw [lintegral_add_left (hf.const_mul a), lintegral_const_mul a hf, lintegral_const_mul b hg]

/-!
Theorem. The integral of the lower limit of measurable nonnegative functions
is at most the lower limit of their integrals.

Proof. The lower limit, or liminf, is the supremum over all cutoffs of the
infimum of the remaining terms. Each tail infimum is measurable because its
strict sublevel sets are countable unions. The infima increase with the
cutoff. Each integrates to at most the infimum of the integrals on its tail.
Take the supremum over cutoffs and apply monotone convergence on the left.
-/

theorem fatou {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ) ≤
      liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop :=
  lintegral_liminf_le hf

/-!
Example. A nonnegative measurable cost f applied to a measurable reading T
has the same integral whether computed under its reading law or by integrating
the composed cost on Ω.

Proof. For indicators this is the pushforward formula in Chapter 2. Add the
identities over the pieces of a simple function. Finally approximate f from
below by the increasing rounded truncations. Composition preserves the
pointwise increase, so monotone convergence finishes both sides.
-/

theorem integrate_nonnegative_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ≥0∞} (hT : Measurable T) (hf : Measurable f) :
    (∫⁻ y, f y ∂Measure.map T μ) = ∫⁻ x, f (T x) ∂μ :=
  lintegral_map hf hT

/-!
Exercise. Exchange a countable sum and an integral for nonnegative
measurable costs, even if the total expected cost is infinite.

Hint. Compare the first n costs before passing to the full series.

Solution. The partial sums increase to the series. Their integrals are the
partial sums of the individual integrals by finite additivity of the integral.
Monotone convergence and the definition of a nonnegative series identify the
two limits.
-/

theorem integrate_nonnegative_series {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, ∑' n, f n x ∂μ) = ∑' n, ∫⁻ x, f n x ∂μ :=
  lintegral_tsum (fun n ↦ (hf n).aemeasurable)

/-!
Theorem. Suppose a sequence of measurable real functions, up to null sets,
converges almost everywhere and each absolute value is bounded almost everywhere
by one integrable b. Every term and the limit are integrable, and the integrals
converge to the limit's integral.

Proof. Choose measurable versions of the terms and the bound. Off one
measurable null set all the bounds, equalities and limits hold at once,
since there are only countably many exceptions to remove. Set everything to
zero on that set. The limit g is measurable, since it is the supremum of the
successive tail infima. Passing to the limit gives the same bound on g,
proving all integrability claims.

Apply the lower-limit inequality to b plus each term. Subtract the finite
integral of b to see that the integral of g is at most the lower limit of
the integrals. Applying it to b minus each term instead bounds the upper
limit of the integrals by the integral of g. Since the lower limit never
exceeds the upper limit, both equal the desired value.
-/

theorem dominated_convergence {f : ℕ → Ω → ℝ} {g b : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    (∀ n, Integrable (f n) μ) ∧ Integrable g μ ∧
      Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine ⟨fun n ↦ hb.mono' (hf n) (hdom n), hb.mono' ?_ ?_, ?_⟩
  · exact aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  · rw [← ae_all_iff] at hdom
    filter_upwards [hdom, hlim] with x hbound hx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbound)
  · exact tendsto_integral_of_dominated_convergence b hf hb hdom hlim

variable {E : Type*} [MeasurableSpace E] {ν : Measure E}

/-!
Lemma. A measure is σ-finite if its space has a countable measurable cover
by sets of finite mass. The product σ-algebra is generated by measurable
rectangles and product measure multiplies the masses of their sides.
Tonelli’s theorem says that for two σ-finite measures, integrating a
measurable nonnegative function over the product gives both iterated
integrals, even when the answer is infinite.

Proof. For a rectangle indicator both orders multiply the same two masses.
First restrict to finite boxes from increasing finite-mass covers. Within
each box the sets with measurable section masses satisfying both identities
form a Dynkin system by subtraction and monotone convergence for disjoint
unions. The π-system argument of Chapter 2 extends the identities to every
measurable set. Increase the boxes to the whole space. Add indicator identities
for simple functions and pass to increasing simple approximations.
-/

theorem tonelli [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  ⟨lintegral_prod f hf.aemeasurable, lintegral_prod_symm f hf.aemeasurable⟩

/-!
Workshop. A real payoff depends on two coordinates. Assuming σ-finite
measures and integrability on the product, prove Fubini’s formula equating
its integral with both orders of iterated integration.

Hint. First integrate the absolute value to locate any problematic sections.

Solution. Choose a measurable representative. The preceding lemma shows the
inner absolute integral has finite integral in both orders. It must be finite
almost everywhere, since a positive-mass set where it is infinite would force
an infinite integral. The same lemma applied to a null envelope shows that a
change of representative affects only null sections for almost every outer
coordinate. Apply the two identities to the positive and negative parts
separately. All totals are finite, so subtraction gives both signed formulas.
-/

theorem fubini [SigmaFinite μ] [SigmaFinite ν] {f : Ω × E → ℝ}
    (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν :=
  ⟨integral_prod f hf, integral_prod_symm f hf⟩

end Integration

/-!
## 4. Expectations and concentration

On a probability space a real random variable X is a measurable observation.
Its expectation is its integral. For an event A the indicator is one on A
and zero elsewhere. The variance of a square-integrable variable is the expected
square of its deviation from its mean. Lean's MemLp X 2 μ means measurability up
to a null set and a finite second absolute moment.

Scope. We use integrable costs for expectations and square-integrable
readings for variance bounds. Two readings are independent if for every pair
of measurable test sets the probability of both hits equals the product of
the separate hit probabilities. We use this assumption for the product
formula for joint events. The concentration bounds themselves require no
independence.
-/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-!
Lemma. The integral of an event indicator is the real mass of a finite-mass
event. Lean also assigns zero to both expressions for infinite event mass.

Proof. Its two pieces have values one on the event and zero on the complement.
For finite event mass only the event contributes to the defining simple sum.
For infinite event mass the indicator is not integrable, so Lean’s integral
and conversion of infinite mass to a real both return their default zero.
-/

theorem expectation_indicator {A : Set Ω} (hA : MeasurableSet A) :
    (∫ x, A.indicator (1 : Ω → ℝ) x ∂μ) = μ.real A :=
  integral_indicator_one hA

/-!
Theorem. The integral of a real linear combination of two integrable functions
is the same linear combination of their integrals.

Proof. First take differences of nonnegative integrable functions. Addition
of two differences adds their two positive contributions and their two
negative contributions separately. This computes the same signed integral
because equal differences give equal cross-sums, all finite. Positive scaling
distributes over the two integrals and a negative factor exchanges the roles
of the contributions.
-/

theorem integral_linear {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (a b : ℝ) :
    (∫ x, a * f x + b * g x ∂μ) = a * (∫ x, f x ∂μ) + b * (∫ x, g x ∂μ) := by
  rw [integral_add (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul]

/-!
Example. Alarms A and B cost a and b respectively, with both charges incurred
if both ring. Find the expected bill.

Proof. The cost is a times the first indicator plus b times the second. Both
indicators are integrable because their absolute values are bounded by one on
a probability space. Linearity and the indicator identity give aP(A) + bP(B).
This calculation explicitly charges the overlap twice.
-/

theorem two_alarm_cost [IsProbabilityMeasure μ] {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (a b : ℝ) :
    (∫ x, a * A.indicator (1 : Ω → ℝ) x + b * B.indicator (1 : Ω → ℝ) x ∂μ) =
      a * μ.real A + b * μ.real B := by
  have ha : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hA
  have hb : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hB
  rw [integral_linear ha hb, expectation_indicator hA, expectation_indicator hB]

/-!
Theorem. The joint law of two measurable readings on a probability space is
the product of their laws exactly when the readings are independent.

Proof. On a measurable rectangle the joint law gives the probability of both
hits and the product law multiplies the separate probabilities. Thus equality
implies independence. Conversely, independence gives equality on all
rectangles. They contain the whole space, form a π-system and generate the
product σ-algebra. Apply Chapter 2 to the two finite laws.
-/

variable {E G : Type*} [MeasurableSpace E] [MeasurableSpace G]

theorem independent_joint_law [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) :
    IndepFun X Y μ ↔ μ.map (fun ω ↦ (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
  indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

/-!
Exercise. Compute the probability that a pair of independent readings falls
in an arbitrary measurable region B using only the two marginal laws.

Hint. For each first reading x, consider which second readings y satisfy
that the pair belongs to B.

Solution. Replace the event mass by the joint law of B and factor the law.
Integrating the indicator of B over the second coordinate gives the second
law's mass of the section at x. Integrate this number against the first law.
The nonnegative product formula of Chapter 3 justifies the calculation.
-/

theorem independent_joint_event [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → G}
    (hX : Measurable X) (hY : Measurable Y) (hi : IndepFun X Y μ)
    {B : Set (E × G)} (hB : MeasurableSet B) :
    μ ((fun ω ↦ (X ω, Y ω)) ⁻¹' B) =
      ∫⁻ x, (μ.map Y) ((fun y ↦ (x, y)) ⁻¹' B) ∂μ.map X := by
  have hprob : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  rw [← Measure.map_apply (hX.prodMk hY) hB, (independent_joint_law hX hY).mp hi,
    Measure.prod_apply hB]

/-!
Lemma. Markov’s inequality bounds the size of a high-cost event. For an
integrable real cost X nonnegative almost everywhere and any real a, the
integral of X is at least a times the real mass of the set where X ≥ a.

Proof. Replace X by a measurable version. This changes neither its integral
nor the outer mass of its threshold set, since any discrepancy is confined
to a null set. For positive a the cost dominates a times the threshold
indicator almost everywhere. The threshold set must have finite mass, since
otherwise the nonnegative integral of the absolute cost would be infinite.
Integrating gives the bound. For a ≤ 0 the left side is nonpositive and the
integral nonnegative, even if the threshold set has infinite mass and μ.real
returns zero.
-/

theorem markov {X : Ω → ℝ} (hn : 0 ≤ᵐ[μ] X) (hi : Integrable X μ) (a : ℝ) :
    a * μ.real {x | a ≤ X x} ≤ ∫ x, X x ∂μ :=
  mul_meas_ge_le_integral_of_nonneg hn hi a

/-!
Theorem. Chebyshev’s inequality states that for a square-integrable reading
on a probability space and a positive threshold a, the probability of an
absolute deviation of at least a from the mean is at most the variance
divided by a².

Proof. Square integrability implies integrability since the absolute value
is bounded by one plus its square. The squared deviation is integrable by
the bound twice the squared reading plus twice the squared mean. Apply the
preceding lemma to this cost with threshold a². Its expectation is the
variance, and squaring preserves order on nonnegative numbers. Divide by a².
-/

theorem chebyshev [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ |X ω - ∫ x, X x ∂μ|} ≤ ENNReal.ofReal (variance X μ / a ^ 2) :=
  meas_ge_le_variance_div_sq hX ha

/-!
Workshop. Double the tolerance a in the last theorem. What happens to the
upper bound on the probability of a false alarm?

Hint. Square the entire new threshold.

Solution. The new tolerance 2a is positive. Its square is 4a², so the new
bound is one quarter of the old one. This concerns the numerical bound. The
actual probability can fall by a different factor.
-/

theorem double_tolerance [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {a : ℝ} (ha : 0 < a) :
    μ {ω | 2 * a ≤ |X ω - ∫ x, X x ∂μ|} ≤
      ENNReal.ofReal (variance X μ / (4 * a ^ 2)) := by
  have h := chebyshev hX (mul_pos (by norm_num : (0 : ℝ) < 2) ha)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  exact h

end Moments

/-!
## 5. Convergence of laws

Weak convergence of probability laws means convergence of the integrals of
every bounded continuous real test function. We write νₙ for the approximating
laws and μ for the limiting law. The lower limit of a sequence is the supremum
of its tail infima. The upper limit is the infimum of its tail suprema.

Scope. We work with Borel probability measures on metric spaces. For a set A,
its interior is the largest open set it contains and its closure the smallest
closed set containing it. The boundary, called frontier in Lean, is the closure
minus the interior. For a law on the real line the cumulative distribution
function F at x is the probability of the half-line ending at x, including x.
-/

section Limits

variable {E G : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : ProbabilityMeasure E} {ν : ℕ → ProbabilityMeasure E}

/-!
Lemma. Convergence in the topology on probability measures is equivalent to
weak convergence as defined above.

Proof. A basic neighborhood of a law imposes finitely many open interval
constraints on test integrals. Convergence implies each individual constraint
eventually holds. Conversely, for finitely many constraints take the largest
of the finitely many required cutoffs, or zero for an empty list.
-/

theorem weak_iff_bounded_continuous_integrals :
    Tendsto ν atTop (𝓝 μ) ↔
      ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun n ↦ ∫ x, f x ∂(ν n : Measure E)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure E))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

/-!
Theorem. The closed-set criterion for weak convergence, one form of the
Portmanteau theorem, is that for every closed F the upper limit of νₙ(F) is
at most μ(F). Each condition implies the other.

Proof. The empty set is immediate. Otherwise, approximate its indicator from
above by the positive part of one minus k times the distance to F. Distance
is continuous by the triangle inequality and positive off a closed set.
For fixed k, pass to the limit in the approximating integral, then let k
increase using dominated convergence under μ with bound one.

Conversely, take complements to get the corresponding lower inequality on
open sets. For a bounded continuous test function, cut its bounded range
into finitely many intervals of arbitrarily small mesh with endpoints of
zero mass under the test's limiting law. This is possible because at most
finitely many values have mass at least 1/k for each positive integer k,
so the exceptional values are countable. The preimage of each interval
lies between its open and closed versions, which have the same limiting
mass. The two inequalities squeeze its mass to that limit. The resulting
finite step sums converge and approximate all test integrals within the mesh.
Let the mesh shrink to zero.
-/

theorem weak_iff_closed_limsup :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ F : Set E, IsClosed F →
      limsup (fun n ↦ (ν n : Measure E) F) atTop ≤ (μ : Measure E) F :=
  ⟨fun h _ hF ↦ ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF,
    tendsto_of_forall_isClosed_limsup_le'⟩

/-!
Lemma. Under weak convergence, any set with boundary of limiting mass zero
has convergent masses, including outer masses.

Proof. Its interior and closure differ only by a null set. The open lower
bound from taking complements and the closed upper bound from the theorem
squeeze the masses to the common value.
-/

theorem weak_continuity_set (h : Tendsto ν atTop (𝓝 μ))
    {A : Set E} (hA : (μ : Measure E) (frontier A) = 0) :
    Tendsto (fun n ↦ (ν n : Measure E) A) atTop (𝓝 ((μ : Measure E) A)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hA

/-!
Theorem. A measurable map continuous almost everywhere for the limiting law
preserves weak convergence under pushforward.

Proof. For closed F in the target let A be its inverse image. At a continuity
point in the closure of A, the image belongs to the closure of F and therefore
to F. Thus closure adds only a null set under the limiting law. Bound the
approximating masses of A by the masses of its closure, apply the closed-set
inequality, then remove the closure. The pushforward formula turns this into
the desired closed-set inequality on the target.
-/

theorem weak_mapping (h : Tendsto ν atTop (𝓝 μ)) {f : E → G} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure E), ContinuousAt f x) :
    Tendsto (fun n ↦ (ν n).map f) atTop (𝓝 (μ.map f)) := by
  apply (weak_iff_closed_limsup (E := G)).mpr
  intro F hF
  simp_rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hF.measurableSet]
  have heq : (μ : Measure E) (closure (f ⁻¹' F)) = (μ : Measure E) (f ⁻¹' F) := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact ⟨fun hx' ↦
      closure_minimal (image_preimage_subset f F) hF (mem_closure_image hx hx'),
      fun hy ↦ subset_closure (show x ∈ f ⁻¹' F from hy)⟩
  calc
    _ ≤ limsup (fun n ↦ (ν n : Measure E) (closure (f ⁻¹' F))) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ measure_mono subset_closure)
    _ ≤ (μ : Measure E) (closure (f ⁻¹' F)) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h isClosed_closure
    _ = _ := heq

/-!
Example. For any probability law on the real line its cumulative
distribution function is continuous at x exactly when the law gives zero
mass to the singleton consisting of x.

Proof. The closed half-lines ending at x + 1/(n + 1) decrease to the closed
half-line ending at x. Continuity from above and monotonicity of the
distribution function give right continuity. The closed half-lines ending at
x − 1/(n + 1) increase to the open half-line ending at x. Their
probabilities tend to its probability by the disjoint increment argument.
Thus the difference between the value and the left limit is exactly the
singleton mass. Continuity is equivalent to that difference being zero.
-/

theorem cdf_continuous_iff_atom_free (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    ContinuousAt (cdf (μ : Measure ℝ)) x ↔ (μ : Measure ℝ) {x} = 0 := by
  let F := cdf (μ : Measure ℝ)
  change ContinuousAt F x ↔ (μ : Measure ℝ) {x} = 0
  have hbelow : Function.leftLim F x ≤ F x := F.mono.leftLim_le le_rfl
  rw [F.mono.continuousAt_iff_leftLim_eq_rightLim, F.rightLim_eq,
    ← measure_cdf (μ : Measure ℝ), StieltjesFunction.measure_singleton]
  change Function.leftLim F x = F x ↔ ENNReal.ofReal (F x - Function.leftLim F x) = 0
  rw [ENNReal.ofReal_eq_zero, sub_nonpos]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hbelow h⟩

/-!
Exercise. Suppose the probability laws νₙ converge weakly to μ.
Prove convergence of the cumulative probabilities at every
continuity point of the limiting distribution function.

Hint. Locate the boundary of the half-line.

Solution. The boundary is contained in the singleton consisting of its
endpoint. Its limiting mass vanishes by the preceding equivalence. Apply the
boundary lemma and convert the finite masses to real numbers, a continuous
operation at a finite limit.
-/

theorem weak_implies_cdf_convergence {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : Tendsto ν atTop (𝓝 μ)) {x : ℝ} (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x)) := by
  have hb : (μ : Measure ℝ) (frontier (Iic x)) = 0 :=
    measure_mono_null (frontier_Iic_subset x) ((cdf_continuous_iff_atom_free μ x).mp hx)
  have hl := weak_continuity_set h hb
  simpa only [cdf_eq_real, measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) (Iic x))).comp hl

/-!
Workshop. Conversely, assume convergence of distribution functions at each
continuity point of the limit. Prove weak convergence.

Hint. Use differences of two cumulative probabilities on half-open intervals.

Solution. Only countably many points can have positive mass, as in the
closed-set proof. The remaining points are dense. On every interval open
at the left and closed at the right with both endpoints in this dense set,
the mass is the difference of the two cumulative probabilities. These
interval masses therefore converge. Choose a countable dense subset of the
allowed endpoints by taking one in each rational open interval. Each open
set is a countable union of the resulting intervals contained inside it.
Masses of their finite unions converge by splitting at the finitely many
endpoints. The lower limit of the masses of the open set dominates each such
finite limiting mass. Increase the finite unions to the full open set and
take complements to apply the closed-set criterion.
-/

theorem cdf_convergence_implies_weak {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
    (h : ∀ x, ContinuousAt (cdf (μ : Measure ℝ)) x →
      Tendsto (fun n ↦ cdf (ν n : Measure ℝ) x) atTop (𝓝 (cdf (μ : Measure ℝ) x))) :
    Tendsto ν atTop (𝓝 μ) := by
  let C : Set ℝ := {x | ContinuousAt (cdf (μ : Measure ℝ)) x}
  have hd : Dense C := by
    have hc := Set.Countable.dense_compl ℝ (monotone_cdf (μ : Measure ℝ)).countable_not_continuousAt
    simpa only [C, Set.compl_ofPred, not_not] using hc
  apply (isPiSystem_Ioc_mem C C).tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro U hU x hx
    obtain ⟨l, u, hx', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
    obtain ⟨a, ha, haC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.1)
    obtain ⟨b, hb, hbC⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hx'.2)
    exact ⟨Ioc a b, ⟨a, haC, b, hbC, ha.2.trans hb.1, rfl⟩,
      Ioc_mem_nhds ha.2 hb.1, fun y hy ↦ hsub ⟨ha.1.trans hy.1, hy.2.trans_lt hb.2⟩⟩
  · rintro _ ⟨a, ha, b, hb, hab, rfl⟩
    have hmass (ρ : ProbabilityMeasure ℝ) :
        cdf (ρ : Measure ℝ) b - cdf (ρ : Measure ℝ) a = (ρ : Measure ℝ).real (Ioc a b) := by
      rw [cdf_eq_real, cdf_eq_real, ← Iic_sdiff_Iic,
        measureReal_sdiff (Set.Iic_subset_Iic.mpr hab.le) measurableSet_Iic]
    have hl := (h b hb).sub (h a ha)
    simp_rw [hmass] at hl
    simpa only [Function.comp_def, measureReal_def, ENNReal.toNNReal_toReal_eq,
      ProbabilityMeasure.coeFn_def] using (continuous_real_toNNReal.tendsto _).comp hl

end Limits

/-!
## 6. Densities and conditional information

A density w relative to ν is a measurable nonnegative weight. It assigns
each measurable A the integral of w over A. A measure μ is absolutely
continuous with respect to ν, written μ ≪ ν, if every ν-null set is μ-null.
Weighting ν cannot give positive mass to a ν-null set. Can every absolutely
continuous measure be obtained by weighting?

Scope. Both measures are σ-finite in the existence theorem. Only the base
measure needs to be σ-finite in the uniqueness argument. We then turn to
probability P and a smaller σ-algebra m representing the events an observer
can distinguish. A conditional mean is determined only up to almost sure
equality, even though a particular choice can have additional pointwise
properties.
-/

section Densities

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}

/-!
Theorem. If μ ≪ ν and both measures are σ-finite, there is a measurable
nonnegative extended weight whose ν-integral over every event A gives μ(A).

Proof. First assume both totals are finite. Consider all measurable
nonnegative functions whose ν-integrals over every event A are at most μ(A).
Zero is one candidate. The maximum of two candidates is another, by
splitting A according to which function is larger. The supremum of the total
integrals is finite, bounded by μ(Ω). Choose a sequence of candidates with
totals approaching this supremum and take successive maxima. The resulting
sequence increases, so monotone convergence on each event gives a candidate
w attaining the supremum.

For each event A subtract the integral of w over A from μ(A). The remainder
r is a nonnegative measure by countable additivity and finiteness. It is
absolutely continuous with respect to ν. Suppose r(Ω) is positive. Choose a
small c > 0 with r(Ω) > cν(Ω). We seek a set B of positive ν-mass on which
we can raise w by c without exceeding any of our bounds.

Write d(A) = cν(A) − r(A). Starting with Ω, at each step remove a measurable
piece whose d-value is at least half the supremum of d over all measurable
subsets of what remains. If this supremum is zero, remove the empty set.
These pieces are disjoint, and the sum of their nonnegative d-values is at
most cν(Ω). Hence the successive suprema tend to zero. On the final
remainder B we have d(A) ≤ 0 for every measurable subset A of B, while d(B)
≤ d(Ω) < 0. Thus r(B) > 0 and absolute continuity gives ν(B) > 0.

Raise w by c on B. On any event A the extra integral is cν(A ∩ B), at most
r(A ∩ B) and hence at most r(A). This gives a candidate with strictly larger
total, a contradiction. So r vanishes. For σ-finite measures intersect the
two countable finite-mass covers, enumerate the intersections and remove
earlier pieces to make them disjoint. Apply the finite argument on each
piece and combine the weights. Countable additivity gives the identity on
every event. Lean uses Mathlib’s chosen weight, the Radon–Nikodym
derivative.
-/

theorem radon_nikodym [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) :
    ∃ f : Ω → ℝ≥0∞, Measurable f ∧ ∀ A, MeasurableSet A →
      μ A = ∫⁻ x in A, f x ∂ν := by
  refine ⟨μ.rnDeriv ν, μ.measurable_rnDeriv ν, fun A hA ↦ ?_⟩
  calc
    μ A = ν.withDensity (μ.rnDeriv ν) A := congrArg (fun m : Measure Ω ↦ m A)
      (Measure.withDensity_rnDeriv_eq μ ν h).symm
    _ = _ := withDensity_apply _ hA

/-!
Lemma. Two measurable weights producing the same measure over a σ-finite
base agree almost everywhere.

Proof. If one weight exceeds the other on a positive-mass set, then on a
positive-mass subset the smaller is below a rational a and the larger above
a rational b greater than a, by countability. Intersect with one member of a
finite-mass cover retaining positive mass. The first integral on this set
is bounded above by a times its mass and the second below by b times its mass.
This contradicts agreement. Exchange the weights for the other inequality.
-/

theorem density_unique [SigmaFinite ν] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (he : ν.withDensity f = ν.withDensity g) :
    f =ᵐ[ν] g := by
  have H := ν.rnDeriv_withDensity hf
  rw [he] at H
  exact H.symm.trans (ν.rnDeriv_withDensity hg)

end Densities

section Information

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : MeasurableSpace Ω}

/-!
Definition. For an integrable real X its conditional expectation given m is
an integrable m-measurable forecast with the same integral as X on every
m-event. We write this forecast as E(X given m).

To see why a forecast exists, first take a nonnegative measurable version of
the positive part of X. On m-events its integrals form a finite measure by
countable additivity of nonnegative integrals. This measure is absolutely
continuous with respect to P restricted to m. The theorem above supplies a
density whose integral on each m-event has precisely the desired value. Its
total is finite, so the density is finite almost everywhere. Replace
infinite values by zero to get a real m-measurable function. Repeat for the
negative part and subtract the two densities. The resulting forecast has the
required integrals. Since simple m-measurable functions integrate
identically under both versions of P, increasing approximation gives the
same conclusion for each nonnegative density.

Lemma. Integrating the conditional expectation over a given m-event A yields
the integral of X over A.

Proof. The defining restricted integration identity tests the forecast
against every observable event. Apply that identity to the given event A,
which belongs to the ambient σ-algebra because m is smaller. The finite
probability measure remains finite when restricted to the observer's events.
-/

theorem cond_exp_integral_identity (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Integrable X P)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    (∫ x in A, P[X | m] x ∂P) = ∫ x in A, X x ∂P :=
  setIntegral_condExp hm hX hA

/-!
Theorem. For integrable X, an integrable m-measurable forecast Y satisfying
all these integration tests agrees almost surely with the conditional
expectation of X given m.

Proof. Both forecasts integrate to the same value over the observable set
where the first exceeds the second. Their nonnegative difference there has
integral zero. If positive on a set of positive mass, it would exceed 1/n
on a positive-mass subset for some positive n, contradicting zero integral.
Reverse their roles to eliminate the opposite strict inequality.
-/

theorem cond_exp_unique (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hYm : StronglyMeasurable[m] Y)
    (h : ∀ A, MeasurableSet[m] A → (∫ x in A, Y x ∂P) = ∫ x in A, X x ∂P) :
    Y =ᵐ[P] P[X | m] :=
  ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hY.integrableOn)
    (fun A hA _ ↦ h A hA) hYm.aestronglyMeasurable

/-!
Example. Conditioning a constant real forecast on any smaller σ-algebra
returns the same constant at every outcome for Lean’s chosen version.

Proof. A constant is measurable for every observer and already has the desired
integrals. Uniqueness gives almost sure equality. For an already measurable
integrable input Mathlib's chosen version returns the input itself, yielding
the pointwise equality here.
-/

theorem cond_exp_constant (hm : m ≤ mΩ) (c : ℝ) :
    P[(fun _ : Ω ↦ c) | m] = fun _ ↦ c :=
  condExp_const hm c

/-!
Exercise. Define conditional probability by conditioning the indicator of an
ambient event. Show that its values lie between zero and one almost surely.

Hint. Compare the indicator with both constants before testing integrals.

Solution. The indicator is integrable and bounded by zero from below and one
from above. A negative conditional forecast on a positive-mass observable set
would give a negative integral there, contrary to the indicator identity.
Likewise, on a set where it exceeded one, subtracting one would give a
strictly positive integral contrary to the upper bound. Discard both null
sets simultaneously.
-/

theorem cond_probability_bounds (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ x ∂P, 0 ≤ P[A.indicator (1 : Ω → ℝ) | m] x ∧ P[A.indicator (1 : Ω → ℝ) | m] x ≤ 1 := by
  let f : Ω → ℝ := A.indicator 1
  have hf : Integrable f P := (integrable_const 1).indicator hA
  have h₀ : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg (Eventually.of_forall fun x ↦ by
    change 0 ≤ A.indicator (1 : Ω → ℝ) x
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h₁ : P[f | m] ≤ᵐ[P] P[(fun _ : Ω ↦ (1 : ℝ)) | m] :=
    condExp_mono hf (integrable_const 1) (Eventually.of_forall fun x ↦ by
      change A.indicator (1 : Ω → ℝ) x ≤ 1
      by_cases hx : x ∈ A <;> simp [Set.indicator, hx])
  rw [condExp_const hm] at h₁
  exact h₀.and h₁

/-!
Theorem. Suppose every event visible to the first observer is also visible
to the second. For integrable X, conditioning first on the second observer
and then on the first agrees almost surely with conditioning directly on the
first. This is the tower property.

Proof. Test the doubly conditioned forecast on any first-observer event.
Remove the outer conditioning by its integration identity. This event also
belongs to the second observer, so remove the inner conditioning in the same
way. The resulting integral is that of the original input. Use uniqueness
for the first observer.
-/

theorem tower {m₁ m₂ : MeasurableSpace Ω} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ mΩ)
    {X : Ω → ℝ} (hX : Integrable X P) :
    P[P[X | m₂] | m₁] =ᵐ[P] P[X | m₁] := by
  let : MeasurableSpace Ω := mΩ
  refine cond_exp_unique (mΩ := mΩ) (hle.trans hm₂) hX
    integrable_condExp stronglyMeasurable_condExp ?_
  intro A hA
  exact (setIntegral_condExp (hle.trans hm₂) integrable_condExp hA).trans
    (setIntegral_condExp hm₂ hX (hle A hA))

/-!
Workshop. Average an observer's conditional probability over all outcomes.
What number is recovered?

Hint. Every observer can distinguish the whole space as an event.

Solution. Use the whole space in the integration identity for the indicator.
The restricted integrals become ordinary integrals, and the original
indicator integrates to the event probability. Thus the average forecast
recovers the unconditional probability.
-/

theorem recover_probability (hm : m ≤ mΩ) {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    (∫ x, P[A.indicator (1 : Ω → ℝ) | m] x ∂P) = P.real A := by
  let : MeasurableSpace Ω := mΩ
  rw [integral_condExp hm, integral_indicator_one hA]

end Information

/-!
## 7. Processes and sample paths

A stochastic process is a family of readings Xₜ indexed by times in T.
Fixing the outcome ω gives a path, the function sending t to Xₜ at ω.
The path space carries the product σ-algebra generated by cylinders. A
cylinder tests a measurable condition on the values at finitely many times.
The finite-dimensional law is the law of this finite vector of values.

Scope. We consider real readings. When comparing path laws we assume each
map from outcomes to full paths agrees almost everywhere with a measurable
map. This assumption concerns the entire record at once. The last argument
imposes continuity on almost every outcome in the original sample space. We
will see why one cannot simply assume the continuous paths form a measurable
subset of the entire product space.
-/

section Paths

variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : T → Ω → ℝ}

/-!
Lemma. The finite-dimensional laws of a process with almost everywhere
measurable coordinates are consistent. Restricting a larger vector to a
smaller set of times produces the law of the smaller vector.

Proof. A finite list of coordinates admits measurable versions simultaneously
off a finite union of null sets. Projection onto a smaller list is measurable.
Apply the processing identity from Chapter 2 to these versions. The composite
is exactly the smaller list, and changing the versions on null sets leaves
all the laws unchanged.
-/

theorem process_laws_consistent (hX : ∀ t, AEMeasurable (X t) P) :
    IsProjectiveMeasureFamily (fun I : Finset T ↦ P.map (fun ω ↦ I.restrict (X · ω))) :=
  isProjectiveMeasureFamily_map_restrict hX

/-!
Theorem. Under a finite measure, two processes with almost everywhere
measurable path maps have the same path law exactly when all their
finite-dimensional laws agree.

Proof. Choose measurable versions of both path maps. Changing a map on a
null set leaves every event probability unchanged. Equal path laws stay
equal after restriction to any finite list of times, because this projection
is measurable. Conversely, the finite laws give the masses of every
cylinder. Intersect two cylinders by taking the union of their time lists
and requiring both tests on the resulting vector. Thus cylinders form a
generating π-system containing the whole space. The finite-measure
uniqueness theorem in Chapter 2 applies.
-/

theorem process_law_iff_finite_laws [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) ↔
      ∀ I : Finset T, P.map (fun ω ↦ I.restrict (X · ω)) =
        P.map (fun ω ↦ I.restrict (Y · ω)) :=
  map_eq_iff_forall_finset_map_restrict_eq hX hY

/-!
Example. Suppose two processes with almost everywhere measurable path maps
agree almost surely at each fixed time. Such processes are called
modifications. They have the same path law under a finite measure.

Proof. For any one finite list of times discard the union of the corresponding
null exceptions. The vectors agree on the remaining outcomes, so their
laws agree. Apply the finite-dimensional criterion. The exceptional set can
still depend on the chosen list.
-/

theorem modification_same_law [IsFiniteMeasure P]
    (hX : AEMeasurable (fun ω ↦ (X · ω)) P)
    (hY : AEMeasurable (fun ω ↦ (Y · ω)) P)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    P.map (fun ω ↦ (X · ω)) = P.map (fun ω ↦ (Y · ω)) :=
  (process_law_iff_finite_laws hX hY).mpr (map_restrict_eq_of_forall_ae_eq h)

/-!
Theorem. For each measurable set A of paths there is a countable set D of
times such that any two paths agreeing on D are either both in A or both
outside it. D may depend on A.

Proof. Cylinders have this property with their finite time lists. The empty
set needs no times and taking a complement preserves the same test times.
For a countable union take the union of all the countable test lists.
Agreement there decides membership in every constituent and hence their union.
These closure rules cover the generated σ-algebra.
-/

theorem measurable_event_countable_coordinates {A : Set (T → ℝ)} (hA : MeasurableSet A) :
    ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A) := by
  rw [← generateFrom_measurableCylinders (α := fun _ : T ↦ ℝ)] at hA
  refine MeasurableSpace.generateFrom_induction _
    (fun A _ ↦ ∃ D : Set T, D.Countable ∧
      ∀ f g : T → ℝ, EqOn f g D → (f ∈ A ↔ g ∈ A)) ?_ ?_ ?_ ?_ A hA
  · intro A h _
    obtain ⟨I, U, _, rfl⟩ := (mem_measurableCylinders A).mp h
    refine ⟨I, I.countable_toSet, fun f g he ↦ ?_⟩
    have hrestrict : I.restrict f = I.restrict g := funext fun i ↦ he i.property
    change I.restrict f ∈ U ↔ I.restrict g ∈ U
    rw [hrestrict]
  · exact ⟨∅, countable_empty, fun _ _ _ ↦ Iff.rfl⟩
  · intro A _ ih
    obtain ⟨D, hc, he⟩ := ih
    exact ⟨D, hc, fun f g h ↦ not_congr (he f g h)⟩
  · intro A _ ih
    choose D hc he using ih
    refine ⟨⋃ n, D n, countable_iUnion hc, fun f g h ↦ ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun n ↦ he n f g (h.mono (subset_iUnion D n))

/-!
Exercise. On all real functions of real time, show that the set of continuous
paths is not measurable for the product σ-algebra.

Hint. A countable set of observation times misses at least one real time.

Solution. If the set were measurable, choose its countable determining set
and a time outside it. Compare the zero path with the path equal to one only
at that time and zero elsewhere. The test times cannot distinguish the two.
Yet a continuous function equal to zero on the dense complement of a point
must vanish everywhere, by continuity at the missing point. The second path
violates this conclusion. Thus continuity cannot be detected by any such
countable test on the full path space.
-/

theorem continuous_paths_not_cylinder_measurable :
    ¬ MeasurableSet {f : ℝ → ℝ | Continuous f} := by
  classical
  intro h
  obtain ⟨D, hc, he⟩ := measurable_event_countable_coordinates h
  have hnot : D ≠ univ := fun hD ↦ (not_countable_univ (α := ℝ)) (hD ▸ hc)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ D := by
    by_contra! hall
    exact hnot (eq_univ_of_forall hall)
  let spike : ℝ → ℝ := fun t ↦ if t = x then 1 else 0
  have hagree : EqOn (fun _ ↦ 0) spike D := by
    intro t ht
    have ht' : t ≠ x := fun e ↦ hx (e ▸ ht)
    simp [spike, ht']
  have hcont : Continuous spike := (he _ _ hagree).mp (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
  have heq : spike = fun _ ↦ 0 :=
    Continuous.ext_on (dense_compl_singleton x) hcont continuous_const (by
      intro t ht
      have ht' : t ≠ x := ht
      simp [spike, ht'])
  have := congrFun heq x
  simp [spike] at this

/-!
Lemma. If time is countable, modifications are indistinguishable, meaning
that almost every outcome gives equal paths for all times at once.

Proof. Unite the exceptional null sets over all times. Countable
subadditivity makes that union null. Each remaining outcome works
simultaneously for all coordinates.
-/

theorem countable_modifications [Countable T] (h : ∀ t, X t =ᵐ[P] Y t) :
    Indistinguishable P X Y :=
  ae_all_iff.mpr h

/-!
Workshop. Let the times form a topological space with a countable dense
subset D, meaning that every nonempty open set meets D. Both detectors have
almost surely continuous paths. At each time in D they agree almost surely.
Show that they are indistinguishable, even with uncountably many times.

Hint. First make agreement simultaneous only on the chosen dense set.

Solution. Remove the two exceptional sets for continuity and the countably
many exceptional sets for agreement. For any remaining outcome the equality
set of the two continuous paths is closed because distinct real values can
be separated by disjoint open intervals. The equality set contains the dense
set and therefore its closure, the entire time domain. The one exceptional
set discarded at the start works for all times.
-/

theorem continuous_modifications_indistinguishable [TopologicalSpace T] {D : Set T} (hc : D.Countable) (hd : Dense D)
    (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) (hY : ∀ᵐ ω ∂P, Continuous (Y · ω))
    (h : ∀ t ∈ D, X t =ᵐ[P] Y t) : Indistinguishable P X Y := by
  have := hc.to_subtype
  have ht : ∀ᵐ ω ∂P, ∀ t : D, X t ω = Y t ω :=
    ae_all_iff.mpr (fun t ↦ h t t.2)
  filter_upwards [hX, hY, ht] with ω hxc hyc hw t
  have hs : IsClosed {s | X s ω = Y s ω} := isClosed_eq hxc hyc
  have hsub : D ⊆ {s | X s ω = Y s ω} := fun s hD ↦ hw ⟨s, hD⟩
  have hall := closure_minimal hsub hs
  exact hall (hd t)

end Paths

/-!
## 8. Event algebra and countable evidence

Why did countably many observations suffice for each measurable path event?
The answer is a property of generation itself. We first translate set
operations into arithmetic. The indicator of a set takes value one on the
set and zero elsewhere. The symmetric difference A ∆ B consists of points
belonging to exactly one of A and B. It records disagreements between their
indicators.

Scope. The pointwise calculations hold on an arbitrary type, before any
choice of measure. Only the last part needs a σ-algebra. A countable
family in this chapter may be finite or empty.
-/

/-!
Exercise. Express the indicator of the union of A and B using only the two
indicator values at each outcome.

Hint. For a fixed outcome write the possible pairs of values in four rows.

Solution. For the input pairs (0,0), (0,1), (1,0) and (1,1) the union column
reads 0,1,1,1. In every row this is the maximum of the two inputs. The
formula holds even if some rows never occur.
-/

section EventLogic

open scoped symmDiff

variable {Ω : Type*}

noncomputable def flag (A : Set Ω) (ω : Ω) : ℝ :=
  A.indicator (fun _ ↦ 1) ω

theorem flag_union (A B : Set Ω) (ω : Ω) :
    flag (A ∪ B) ω = max (flag A ω) (flag B ω) := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]

/-!
Exercise. Which operation on indicator values represents intersection?

Hint. Determine when the output equals one.

Solution. Both inputs must be one for membership in the intersection. In the
other three rows at least one input vanishes. The outputs 0,0,0,1 are
exactly the minima.
-/

theorem flag_inter (A B : Set Ω) (ω : Ω) :
    flag (A ∩ B) ω = min (flag A ω) (flag B ω) := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]

/-!
Exercise. Express the indicator of the complement of A using the indicator
of A.

Hint. Only two possible input values remain.

Solution. Membership in A gives input one and output zero. Nonmembership
gives input zero and output one. Subtracting the input from one performs
both exchanges.
-/

theorem flag_compl (A : Set Ω) (ω : Ω) :
    flag Aᶜ ω = 1 - flag A ω := by
  by_cases ha : ω ∈ A <;> simp [flag, Set.indicator, ha]

/-!
Exercise. Express the indicator of A ∆ B as a distance between the two
indicators.

Hint. A distance vanishes precisely when the inputs agree.

Solution. For equal inputs the absolute difference is zero. For opposite
inputs it is one, regardless of which indicator is larger. These are
precisely the values of the disagreement indicator.
-/

theorem flag_disagreement (A B : Set Ω) (ω : Ω) :
    flag (A ∆ B) ω = |flag A ω - flag B ω| := by
  by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;>
    simp [flag, Set.indicator, Set.mem_symmDiff, ha, hb]

/-!
Lemma. Inclusion A ⊆ B holds exactly when the first indicator is everywhere
at most the second.

Proof. The forbidden pair of values is (1,0). Inclusion excludes it. In
the reverse direction, any point of A outside B would realize that pair.
-/

theorem flag_order (A B : Set Ω) : A ⊆ B ↔ ∀ ω, flag A ω ≤ flag B ω := by
  constructor
  · intro h ω
    by_cases ha : ω ∈ A
    · simp [flag, Set.indicator, ha, h ha]
    · by_cases hb : ω ∈ B <;> simp [flag, Set.indicator, ha, hb]
  · intro h ω ha
    by_contra hb
    exact one_pos.not_ge (show (1 : ℝ) ≤ 0 by simpa [flag, Set.indicator, ha, hb] using h ω)

/-!
Theorem. Taking the minimum with a fixed real x distributes over the maximum
of two reals y and z. In symbols, min(x, max(y, z)) = max(min(x, y), min(x,
z)).

Proof. If y ≤ z then min(x, y) ≤ min(x, z), so the right side equals min(x,
z). The left side has the same value since max(y, z) = z. If z ≤ y exchange
the roles of y and z.
-/

theorem clip_max (x y z : ℝ) :
    min x (max y z) = max (min x y) (min x z) := by
  rcases le_total y z with h | h
  · rw [max_eq_right h, max_eq_right (inf_le_inf_left x h)]
  · rw [max_eq_left h, max_eq_left (inf_le_inf_left x h)]

/-!
Theorem. Intersection distributes over union. For any sets A, B and C, the
set A ∩ (B ∪ C) equals (A ∩ B) ∪ (A ∩ C).

Proof. At any outcome the indicator on the left is the minimum of the first
indicator and the maximum of the other two. Distribute this minimum using
the preceding theorem. The result is the indicator on the right. Equal
indicators give both inclusions by the order criterion.
-/

theorem inter_distributes (A B C : Set Ω) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  have he (ω : Ω) : flag (A ∩ (B ∪ C)) ω = flag ((A ∩ B) ∪ (A ∩ C)) ω := by
    rw [flag_inter, flag_union, clip_max, flag_union, flag_inter, flag_inter]
  exact Set.Subset.antisymm ((flag_order _ _).mpr fun ω ↦ (he ω).le)
    ((flag_order _ _).mpr fun ω ↦ (he ω).ge)

/-!
Theorem. Union distributes over intersection. For any sets A, B and C, we
have A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C).

Proof. Apply the first distributive law to the complements of A, B and C.
Take complements again. Being outside a union means missing both sets, while
being outside an intersection means missing at least one. These two rules
exchange unions and intersections and give the displayed identity.
-/

theorem union_distributes (A B C : Set Ω) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  union_inter_distrib_left A B C

/-!
Example. If two sensors A and C disagree, at least one of them disagrees
with a third sensor B.

Proof. At the outcome in question, B agrees with at most one of the opposite
values. Hence the disagreement event is contained in the union of the two
comparison events.
-/

theorem disagreement_triangle (A B C : Set Ω) :
    A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) :=
  symmDiff_triangle A B C

/-!
Lemma. The complement of a countable union is the intersection of the
complements. The complement of a countable intersection is their union.

Proof. An outcome outside the union belongs to none of the events, so it
belongs to all the complements. Reversing this argument gives the converse.
An outcome outside the intersection misses at least one event, so it belongs
to at least one complement. Conversely such a missing event prevents
membership in the intersection.
-/

theorem countable_complements (A : ℕ → Set Ω) :
    (⋃ n, A n)ᶜ = (⋂ n, (A n)ᶜ) ∧ (⋂ n, A n)ᶜ = ⋃ n, (A n)ᶜ :=
  ⟨compl_iUnion A, compl_iInter A⟩

/-!
Workshop. Suppose an event A belongs to the σ-algebra generated by a
possibly uncountable collection C. Show that some countable subcollection
of C already generates a σ-algebra containing A.

Hint. Track the number of generators needed as a set is constructed.

Solution. A generator uses its singleton family. The empty event needs none.
Taking complements keeps the same family. For a countable union, choose one
witnessing family for each event and unite them. This union of families is
countable and each constituent event is measurable in the larger generated
σ-algebra by monotonicity. These are precisely the generation rules.
-/

theorem countable_witness {C : Set (Set Ω)} {A : Set Ω}
    (h : MeasurableSet[generateFrom C] A) :
    ∃ D ⊆ C, D.Countable ∧ MeasurableSet[generateFrom D] A := by
  refine generateFrom_induction C (fun A _ ↦
    ∃ D ⊆ C, D.Countable ∧ MeasurableSet[generateFrom D] A) ?_ ?_ ?_ ?_ A h
  · intro B hB _
    exact ⟨{B}, singleton_subset_iff.mpr hB, countable_singleton B,
      measurableSet_generateFrom (mem_singleton B)⟩
  · exact ⟨∅, empty_subset _, countable_empty, measurableSet_empty _⟩
  · rintro B _ ⟨D, hs, hc, hm⟩
    exact ⟨D, hs, hc, hm.compl⟩
  · intro B _ ih
    choose D hs hc hm using ih
    exact ⟨⋃ n, D n, iUnion_subset hs, countable_iUnion hc,
      MeasurableSet.iUnion fun n ↦ generateFrom_mono (subset_iUnion D n) _ (hm n)⟩

end EventLogic

/-!
## 9. Removing the finite mass assumption

A probability measure has finite total mass. Length on the real line does
not, although every bounded interval has finite length. To carry arguments
from finite pieces to a whole space we first need a precise description of
the events visible inside a piece. The trace of an event on S consists of
its points in S, regarded as elements of the smaller space S. A σ-finite
measure admits a countable cover by measurable sets of finite mass.

Scope. All measures below are defined on σ-algebras. Countability of
positive disjoint pieces also holds for an s-finite measure, which by
definition is a countable sum of finite measures. Every σ-finite measure
has such a representation by restriction to a disjointified cover.
-/

/-!
Theorem. For any subset S, a set of points of S belongs to the trace
σ-algebra exactly when it is the inverse image of an ambient event under
inclusion.

Proof. The inverse image of an event under inclusion consists precisely of
its points in S. The whole space pulls back to S and inverse images preserve
complements and countable unions. Thus the collection of traces is already a
σ-algebra. In Lean this collection is the definition of the comap along
inclusion.
-/

section LocalMeasures

open scoped Function

variable {Ω : Type*}

theorem trace_events (m : MeasurableSpace Ω) (S : Set Ω) (B : Set S) :
    MeasurableSet[m.comap (Subtype.val : S → Ω)] B ↔
      ∃ A : Set Ω, MeasurableSet[m] A ∧ (Subtype.val : S → Ω) ⁻¹' A = B :=
  Iff.rfl

/-!
Theorem. If C generates the ambient σ-algebra, the traces of C generate the
trace σ-algebra on S.

Proof. Each generator has measurable trace, so the σ-algebra generated by
the smaller tests lies in the trace σ-algebra. Conversely, the ambient sets
whose traces are generated by the smaller tests form a σ-algebra containing
C. They therefore include every ambient event, giving the reverse inclusion.
-/

theorem trace_of_generated_sigma_algebra (C : Set (Set Ω)) (S : Set Ω) :
    (generateFrom C).comap (Subtype.val : S → Ω) =
      generateFrom (preimage (Subtype.val : S → Ω) '' C) :=
  comap_generateFrom

variable [MeasurableSpace Ω] {μ ν : Measure Ω}

/-!
Lemma. For an increasing sequence of arbitrary subsets, the outer masses
converge to the outer mass of the union.

Proof. In the increasing measurable case sum the disjoint increments. For
arbitrary increasing sets choose measurable envelopes of equal outer mass.
Replace each envelope by its intersection with all later ones. This smaller
envelope still contains the original set because the original sequence
increases. Its mass is unchanged by monotonicity, and the new envelopes
increase.

To see the squeeze explicitly, the union of the original sets contains every
original set and lies inside the union of the new envelopes. Both bounds
therefore equal the supremum of the individual masses.
-/

theorem continuity_from_below {A : ℕ → Set Ω} (hA : Monotone A) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
  tendsto_measure_iUnion_atTop hA

/-!
Lemma. For a decreasing sequence of measurable sets, their masses tend to
the mass of their intersection as soon as one term has finite mass.

Proof. Discard terms before the first finite one. Neither the intersection
nor the limit changes. Inside this finite set, the parts removed form an
increasing sequence with union equal to the part outside the final
intersection. Apply the preceding lemma to those parts, subtract their
masses from the finite initial mass and pass to the limit.
-/

theorem one_finite_term {A : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (A n))
    (hA : Antitone A) (hf : ∃ n, μ (A n) < ∞) :
    Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
  tendsto_measure_iInter_atTop (fun n ↦ (hm n).nullMeasurableSet) hA
    (hf.imp fun _ h ↦ h.ne)

/-!
Exercise. Construct a decreasing sequence of infinite-mass events with
empty intersection. Explain why this defeats continuity from above.

Hint. Use counting measure on the natural numbers and keep moving the
first permitted index.

Solution. The nth tail contains all natural numbers at least n. Raising n
shrinks it, and every tail is unbounded, hence infinite. For any proposed
common element k, the tail starting at k + 1 excludes k. All masses are
infinite while the intersection has mass zero.
-/

theorem counting_tails :
    Antitone (fun n : ℕ ↦ Ici n) ∧ (⋂ n : ℕ, Ici n) = ∅ ∧
      ∀ n : ℕ, Measure.count (Ici n) = ∞ := by
  refine ⟨fun _ _ h ↦ Ici_subset_Ici.mpr h, ?_, ?_⟩
  · exact eq_empty_iff_forall_notMem.mpr fun k hk ↦
      (Nat.not_succ_le_self k) (mem_iInter.mp hk (k + 1))
  · intro n
    apply Measure.count_apply_infinite
    exact Set.infinite_iff_exists_gt.mpr fun k ↦
      ⟨max n (k + 1), mem_Ici.mpr (le_max_left n (k + 1)),
        lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right n (k + 1))⟩

/-!
Theorem. In an s-finite space a disjoint measurable family has at most
countably many positive-mass members.

Proof. For one finite component and any positive integer k only finitely
many disjoint members can have component mass at least 1/k. Otherwise
finite subfamilies would exceed the total component mass. Union these
finite lists over all k and all components. Every member of positive mass
appears, since a sum of zero components vanishes.
-/

theorem countable_positive_disjoint_sets [SFinite μ] {ι : Type*}
    {A : ι → Set Ω} (hm : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    Set.Countable { i | 0 < μ (A i) } :=
  Measure.countable_meas_pos_of_disjoint_iUnion hm hd

/-!
Theorem. Let C be a generating π-system covering the whole space by
countably many members. If two measures agree on C and each member of
the chosen cover has finite mass, the measures agree everywhere.

Proof. Restrict both measures to a single cover member B. Their finite
totals agree, and testing any generator now tests its intersection with B.
That intersection lies in C or is empty. Adjoin the whole space as one
extra test and apply the finite uniqueness theorem. Thus the restrictions
agree on all events. Partition the cover by removing earlier members and
sum the resulting equal masses to recover the original measures.
-/

theorem agreement_on_generating_pi_system {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (hfinite : ∀ n, μ (B n) < ∞) (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  Measure.ext_of_generateFrom_of_iUnion C B hgen hC hcover hB (fun n ↦ (hfinite n).ne) heq

/-!
Example. Suppose a generating π-system contains a sequence covering Ω. If
one measure is finite and a second measure agrees with it on each generator,
then they agree everywhere.

Proof. Bound each mass by the total mass. Apply the preceding theorem, which
also forces the other measure to be finite.
-/

theorem finite_measure_agreement_on_generators [IsFiniteMeasure μ]
    {C : Set (Set Ω)} {B : ℕ → Set Ω}
    (hgen : ‹MeasurableSpace Ω› = generateFrom C) (hC : IsPiSystem C)
    (hcover : ⋃ n, B n = univ) (hB : ∀ n, B n ∈ C)
    (heq : ∀ A ∈ C, μ A = ν A) : μ = ν :=
  agreement_on_generating_pi_system hgen hC hcover hB (fun _ ↦ measure_lt_top _ _) heq

/-!
Workshop. Enlarge the σ-algebra so that every subset of a null set becomes
measurable. Keep every original event measurable and preserve the outer mass
of every subset of Ω.

Hint. Include all sets differing from a measurable event by a null set.

Solution. Use all sets differing from a measurable event by a null set.
Complements preserve this property, and countable unions do too because a
countable union of null sets remains null. Assign each new event its
original outer mass. For disjoint new events their measurable
representatives overlap only on null sets. Removing earlier representatives
therefore leaves their masses unchanged and permits countable additivity.

Every old event represents itself. Any subset of a null set is represented
by the empty set, proving completeness. For an arbitrary subset, all old
measurable covers are still allowed, so the new outer mass can only
decrease. Conversely every new measurable cover has original outer mass at
least that of the subset, by monotonicity. Taking the infimum over these
covers gives the reverse inequality.
-/

theorem complete_extension (μ : Measure Ω) :
    μ.completion.IsComplete ∧ (∀ A : Set Ω, MeasurableSet A → NullMeasurableSet A μ) ∧
      ∀ A : Set Ω, μ.completion A = μ A :=
  ⟨inferInstance, fun _ h ↦ h.nullMeasurableSet, μ.completion_apply⟩

end LocalMeasures

/-!
## 10. Building measurable observations

A sensor can report one coordinate or a whole vector. Which events can be
decided from its output? Given T from Ω to E, the pullback of a σ-algebra n
on E consists of the inverse images of its events. Lean writes n.comap T. In
the other direction m.map T selects all target sets with inverse image in
the input σ-algebra m. These are operations on σ-algebras. The pushforward
of a measure, introduced in Chapter 2, assigns numerical masses.

Scope. Both constructions work without assuming that T is onto or one-to-one.
For real-valued functions the output σ-algebra is Borel. A product uses
the σ-algebra generated by all the coordinate observations.
-/

/-!
Exercise. Let a countable family of measurable regions cover Ω, allowing
overlap. Prove that a reading is measurable exactly when its restriction
to each region is measurable for the trace σ-algebra.

Hint. Recover an inverse image by uniting its pieces in the regions.

Solution. Restriction composes with the measurable inclusion. Conversely
fix a target event. In each region the inverse image is the trace of an
ambient event. Its image under inclusion is the intersection of this event
with the region, hence measurable. The countable union of those images
is exactly the required inverse image by the cover condition.
-/

section Sensors

variable {Ω E : Type*}

theorem measurable_by_pieces [MeasurableSpace Ω] [MeasurableSpace E]
    (T : Ω → E) (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (cover : ⋃ n, A n = univ) :
    Measurable T ↔ ∀ n, Measurable (fun x : A n ↦ T x) := by
  refine ⟨fun h _ ↦ h.comp measurable_subtype_coe, ?_⟩
  intro h B hB
  have he : T ⁻¹' B = ⋃ n, (Subtype.val : A n → Ω) ''
      ((fun x : A n ↦ T x) ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, A n by rw [cover]; exact mem_univ _)
      exact mem_iUnion.mpr ⟨n, ⟨x, hn⟩, hx, rfl⟩
    · intro hx
      obtain ⟨n, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun n ↦ (hA n).subtype_image (h n hB)

/-!
Exercise. For input and output σ-algebras m and n, characterize
measurability of T by two inclusions, one in each space.

Hint. The same inverse image can be viewed as an input event or as the test
for admitting an output event.

Solution. Inverse images commute with complements and countable unions. Thus
both the collection of pullbacks and the collection of target events with
measurable pullback are σ-algebras. Measurability says exactly that n.comap
T is contained in m. Equivalently, n is contained in m.map T. The least
possible input σ-algebra is therefore n.comap T.

Here the order on σ-algebras is inclusion of their collections of events. A
larger σ-algebra distinguishes at least as many events.
-/

theorem admissible_observation (m : MeasurableSpace Ω) (n : MeasurableSpace E)
    (T : Ω → E) :
    (Measurable[m, n] T ↔ n.comap T ≤ m) ∧ (Measurable[m, n] T ↔ n ≤ m.map T) :=
  ⟨measurable_iff_comap_le, measurable_iff_le_map⟩

/-!
Workshop. What is the smallest σ-algebra of inputs that makes a vector of
arbitrary real readings measurable for the product σ-algebra?

Hint. Test one coordinate at a time, even if the collection of coordinates
is uncountable.

Solution. Any admissible σ-algebra must make each coordinate measurable,
since projection is measurable. Conversely, the least σ-algebra containing
all individual pullbacks suffices. It makes the inverse images of all
coordinate tests measurable, and these tests generate the product. This
least σ-algebra is the supremum of the separate coordinate σ-algebras.
-/

theorem vector_information {ι : Type*} (X : ι → Ω → ℝ) :
    (inferInstance : MeasurableSpace (ι → ℝ)).comap (fun ω i ↦ X i ω) =
      ⨆ i, (inferInstance : MeasurableSpace ℝ).comap (X i) := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]

/-!
Exercise. Prove that pulling back a generated σ-algebra gives the σ-algebra
generated by the pulled-back tests.

Hint. Compare the two σ-algebras by inclusion.

Solution. Each pulled-back generator belongs to the pullback σ-algebra.
Conversely the target sets whose inverse images belong to the σ-algebra
generated by the smaller tests form a σ-algebra containing every generator.
This gives the reverse inclusion. Using inclusion of S as the map recovers
Chapter 9’s trace formula.
-/

theorem pullback_tests (T : Ω → E) (C : Set (Set E)) :
    (generateFrom C).comap T = generateFrom (preimage T '' C) :=
  comap_generateFrom

/-!
Theorem. Given any map T into a measurable space E, a real statistic Y is
measurable for the information generated by T exactly when Y equals g
composed with T for a measurable g on E. The equality holds at every
outcome.

Proof. For each rational q choose a measurable target set Bq whose inverse
image is the event Y < q. At each target point take the infimum of all q
whose sets contain it. Use positive infinity for an empty list and negative
infinity for a list unbounded below. This extended value is less than a real
number a exactly on the union of Bq over q < a. The union is countable. Both
infinite level sets are measurable by testing all integer thresholds, so
replacing infinite values by zero gives a measurable real function g. At a
point T(ω) the selected rationals are precisely those above Y(ω). Density of
the rationals gives g(T(ω)) = Y(ω). Conversely, T is measurable for the
pullback by definition. Compose with g.
-/

theorem recover_from_observation [m : MeasurableSpace E] (T : Ω → E) (Y : Ω → ℝ) :
    Measurable[m.comap T] Y ↔ ∃ g : E → ℝ, Measurable g ∧ Y = g ∘ T := by
  constructor
  · exact fun h ↦ h.exists_eq_measurable_comp
  · rintro ⟨g, hg, rfl⟩
    exact hg.comp (comap_measurable T)

/-!
Example. A continuous map between finite-dimensional real coordinate spaces
is measurable for the product σ-algebras.

Proof. In finite dimensions the product σ-algebra is the Borel σ-algebra.
Each coordinate projection is continuous, giving one inclusion, and every
open set is a countable union of boxes with rational endpoints, giving the
other. Pull back open sets under the continuous map and then generate all
Borel tests.
-/

variable [MeasurableSpace Ω]

theorem continuous_euclidean_measurable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → (κ → ℝ)} (hf : Continuous f) : Measurable f :=
  hf.measurable

/-!
Lemma. A vector of real measurements with any index set is measurable for
the product σ-algebra exactly when each coordinate is measurable.

Proof. Composing with measurable coordinate projections proves necessity.
For sufficiency, pull back any test on one coordinate through the vector.
The resulting event is measurable by the corresponding coordinate
hypothesis. Apply the generator criterion of Chapter 2.
-/

theorem measurable_coordinates {ι : Type*} {f : Ω → ι → ℝ} :
    Measurable f ↔ ∀ i, Measurable (fun ω ↦ f ω i) :=
  measurable_pi_iff

/-!
Example. Apply a real function measurable for the product σ-algebra to any
family of measurable real readings. The output is measurable.

Proof. The preceding lemma first assembles the readings into one measurable
vector. Composition with the given function preserves measurability. The
argument does not require the index set to be finite.
-/

theorem process_vector {ι : Type*} (X : ι → Ω → ℝ) (h : ∀ i, Measurable (X i))
    {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ g (fun i ↦ X i ω)) :=
  hg.comp (measurable_pi_iff.mpr h)

/-!
Exercise. Show that for real numbers u, v and x the inequality u + v < x
holds precisely when u and v have strictly larger rational approximants r
and s with r + s < x.

Hint. Choose the first approximant below x − v and then use the remaining gap.

Solution. Density of the rationals gives r between u and x − v. Now v lies
below x − r, so choose s in that interval. Then r + s < x. Conversely, if
the approximants exist, adding the strict inequalities gives u + v < r + s <
x.
-/

theorem rational_margin (u v x : ℝ) :
    u + v < x ↔ ∃ r s : ℚ, u < r ∧ v < s ∧ (r : ℝ) + s < x := by
  constructor
  · intro h
    obtain ⟨r, hr, hrv⟩ := exists_rat_btwn (show u < x - v by linarith)
    obtain ⟨s, hs, hsr⟩ := exists_rat_btwn (show v < x - r by linarith)
    exact ⟨r, s, hr, hs, by linarith⟩
  · rintro ⟨r, s, hr, hs, h⟩
    linarith

/-!
Exercise. Use the rational approximants to prove that the sum of two
measurable real functions is measurable.

Hint. A union over all rational pairs is countable.

Solution. For each x the set where u + v < x is the union, over all rational
pairs with r + s < x, of the intersections where u < r and v < s. This
countable union is measurable. Strict lower rays generate the Borel sets,
since taking intersections at endpoints approaching from above produces
closed lower rays, and differences then give open intervals. The intervals
with rational endpoints form a countable base.
-/

theorem measurable_sum_by_rationals {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun ω ↦ u ω + v ω) := by
  apply measurable_of_Iio
  intro x
  have he : (fun ω ↦ u ω + v ω) ⁻¹' Iio x =
      ⋃ r : ℚ, ⋃ s : ℚ, ⋃ (_ : (r : ℝ) + s < x), (u ⁻¹' Iio (r : ℝ)) ∩ (v ⁻¹' Iio (s : ℝ)) := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff]
    rw [rational_margin (u ω) (v ω) x]
    exact exists_congr fun _ ↦ exists_congr fun _ ↦
      ⟨fun h ↦ ⟨h.2.2, h.1, h.2.1⟩, fun h ↦ ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ (hu measurableSet_Iio).inter (hv measurableSet_Iio)

/-!
Exercise. Which σ-algebras on the real line make every continuous real
function measurable into the Borel line?

Hint. Include the identity among the continuous functions you test.

Solution. Any σ-algebra containing the Borel sets works, since inverse
images of open sets are open and these tests generate the target. Conversely
pulling back by the identity recovers every Borel set. Each of them must
therefore be in the input σ-algebra.
-/

theorem continuous_test (m : MeasurableSpace ℝ) :
    borel ℝ ≤ m ↔ ∀ f : ℝ → ℝ, Continuous f → Measurable[m, borel ℝ] f := by
  constructor
  · intro h f hf
    exact hf.borel_measurable.mono h le_rfl
  · intro h
    exact fun _ hA ↦ h id continuous_id hA

/-!
Exercise. Prove that every upper semicontinuous real function on the line is
Borel measurable.

Hint. Upper semicontinuity means that near x the function stays below any
strict upper bound on its value at x.

Solution. At each point of a strict sublevel set, upper semicontinuity
supplies a neighborhood contained in that same sublevel set. The set is
therefore open and hence Borel. Strict lower rays generate the target Borel
sets, so these inverse images suffice.
-/

theorem upper_semi_measurable {f : ℝ → ℝ} (hf : UpperSemicontinuous f) :
    Measurable f :=
  hf.measurable

end Sensors

/-!
## 11. Measuring the set where a limit exists

Suppose a measuring instrument provides a sequence of finer readings.
One event of interest is convergence to a prescribed target. Another is
convergence to some value, which can vary from outcome to outcome.

Scope. Extended real values include both infinities. Convergence to positive
infinity means eventually exceeding every real bound. Convergence to
negative infinity reverses that inequality. For simple approximations and
uniform convergence we use finite real values. The limit in each result is
required at every point of the indicated set.
-/

/-!
Lemma. The pointwise supremum of a sequence of measurable extended real
readings is measurable.

Proof. A supremum exceeds a real threshold exactly when some term exceeds
it. Thus each strict upper ray has measurable inverse image by countable
union. These rays generate the Borel σ-algebra on the extended line, since
complements and countable intersections also recover the closed rays and the
two infinite endpoints.
-/

section ObservedLimits

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_extended_real_sup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨆ n, f n ω) :=
  Measurable.iSup hf

/-!
Lemma. The pointwise infimum of a sequence of measurable extended real
readings is measurable.

Proof. An infimum falls strictly below a threshold exactly when some term
does. Its strict sublevel sets are countable unions of the corresponding
measurable sublevel sets. These tests generate the Borel σ-algebra.
-/

theorem measurable_extended_real_inf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ ⨅ n, f n ω) :=
  Measurable.iInf hf

/-!
Lemma. The pointwise upper limit of a sequence of measurable extended real
readings is measurable.

Proof. Take the supremum of each tail, which is measurable by the first
lemma. The upper limit is the infimum of these functions over the countable
set of cutoffs, hence measurable by the second lemma.
-/

theorem measurable_extended_real_limsup {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ limsup (fun n ↦ f n ω) atTop) :=
  Measurable.limsup hf

/-!
Lemma. The pointwise lower limit of a sequence of measurable extended real
readings is measurable.

Proof. Take the infimum of each tail and then the supremum over cutoffs. The
two countable operations preserve measurability in this order as well.
-/

theorem measurable_extended_real_liminf {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    Measurable (fun ω ↦ liminf (fun n ↦ f n ω) atTop) :=
  Measurable.liminf hf

/-!
Theorem. If measurable extended real functions converge at every point to g,
then g is measurable.

Proof. At each point, every strict upper bound on the limit eventually
bounds the terms from above. Every strict lower bound eventually bounds them
from below. Thus the tail suprema have infimum equal to the limit, including
when that limit is infinite. This identifies g with the measurable upper
limit.
-/

theorem measurable_pointwise_limit {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ ω, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Measurable g :=
  measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hg)

/-!
Theorem. For a sequence of measurable extended real functions, the set of
outcomes where some extended real limit exists is measurable.

Proof. Where a limit exists it equals both tail limits. Conversely, if the
upper and lower limits agree, each strict lower bound on their common value
eventually bounds the terms from below by the definition of the lower limit.
The upper limit gives matching upper bounds. At either infinite endpoint
only one direction is needed. This proves convergence.

Two extended reals differ exactly when a rational strictly separates them in
one order or the other. The event of inequality of the two tail limits is
therefore a countable union of measurable intersections. Taking its
complement proves the claim.
-/

theorem measurable_convergence_locus {f : ℕ → Ω → EReal} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | ∃ a, Tendsto (fun n ↦ f n ω) atTop (𝓝 a)} :=
  measurableSet_exists_tendsto hf

/-!
Theorem. For a sequence of measurable extended real functions and a
prescribed measurable target g, the set of outcomes where the sequence
converges to g is measurable.

Proof. Intersect the convergence event with the event where the upper limit
equals g. The first is measurable by the preceding theorem, and the second
by the same rational separation test. On the first event the upper limit is
the actual limit, so the intersection is exact.
-/

theorem measurable_target_locus {f : ℕ → Ω → EReal} {g : Ω → EReal}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    MeasurableSet {ω | Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))} :=
  measurableSet_tendsto_fun hf hg

/-!
Example. Approximate a measurable real signal pointwise by measurable
functions of finite range. Where the signal is nonnegative, require
nonnegative approximations increasing to its value. Where it is nonpositive,
require nonpositive approximations decreasing to its value.

Proof. Approximate the positive part and the negative magnitude separately
by increasing nonnegative simple functions. For example, truncate at n and
round down to the nearest multiple of 2⁻ⁿ. Each grid refines the one before
it. At a fixed input the truncation eventually has no effect, and the
rounding error tends to zero. A zero input stays zero. Subtract the
approximations. At a positive input only the increasing term remains. At a
negative input only the subtracted term remains. At zero both vanish. Taking
limits recovers the signal.
-/

theorem signed_monotone_simple_approximation {f : Ω → ℝ} (hf : Measurable f) :
    ∃ s : ℕ → SimpleFunc Ω ℝ,
      (∀ ω, Tendsto (fun n ↦ s n ω) atTop (𝓝 (f ω))) ∧
      (∀ ω, 0 ≤ f ω → Monotone (fun n ↦ s n ω) ∧ ∀ n, 0 ≤ s n ω) ∧
      (∀ ω, f ω ≤ 0 → Antitone (fun n ↦ s n ω) ∧ ∀ n, s n ω ≤ 0) := by
  let positive := fun ω ↦ ENNReal.ofReal (f ω)
  let negative := fun ω ↦ ENNReal.ofReal (-f ω)
  let make := fun (g : Ω → ℝ≥0∞) (n : ℕ) ↦ (SimpleFunc.eapprox g n).map ENNReal.toReal
  have hlim {g : Ω → ℝ≥0∞} (hg : Measurable g) (ω : Ω) (hfin : g ω ≠ ∞) :
      Tendsto (fun n ↦ make g n ω) atTop (𝓝 (g ω).toReal) := by
    simpa only [make, SimpleFunc.coe_map, Function.comp_def] using
      (ENNReal.tendsto_toReal hfin).comp (SimpleFunc.tendsto_eapprox hg ω)
  have hmono (g : Ω → ℝ≥0∞) (ω : Ω) : Monotone (fun n ↦ make g n ω) :=
    fun m n hmn ↦ ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top g n ω).ne
      (SimpleFunc.monotone_eapprox g hmn ω)
  have hzero {g : Ω → ℝ≥0∞} (hg : Measurable g) {ω : Ω} (hz : g ω = 0) (n : ℕ) :
      make g n ω = 0 := by
    have hle := le_iSup (fun k ↦ SimpleFunc.eapprox g k ω) n
    rw [SimpleFunc.iSup_eapprox_apply hg, hz] at hle
    change (SimpleFunc.eapprox g n ω).toReal = 0
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]
  have hpos : Measurable positive := hf.ennreal_ofReal
  have hneg : Measurable negative := hf.neg.ennreal_ofReal
  have hnn (g : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : 0 ≤ make g n ω :=
    ENNReal.toReal_nonneg
  refine ⟨fun n ↦ make positive n - make negative n, ?_, ?_, ?_⟩
  · intro ω
    have heq : (positive ω).toReal - (negative ω).toReal = f ω := by
      rcases le_total 0 (f ω) with h | h
      · simp [positive, negative, ENNReal.toReal_ofReal h, ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h)]
      · simp [positive, negative, ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_eq_zero.mpr h]
    rw [← heq]
    exact (hlim hpos ω ENNReal.ofReal_ne_top).sub (hlim hneg ω ENNReal.ofReal_ne_top)
  · intro ω hω
    have hz n := hzero hneg (ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hω)) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, sub_zero] using hmono positive ω hmn
    · simpa only [sub_apply, hz, sub_zero] using hnn positive n ω
  · intro ω hω
    have hz n := hzero hpos (ENNReal.ofReal_eq_zero.mpr hω) n
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · simpa only [sub_apply, hz, zero_sub] using neg_le_neg (hmono negative ω hmn)
    · simpa only [sub_apply, hz, zero_sub] using neg_nonpos.mpr (hnn negative n ω)

/-!
Workshop. Prove Egorov’s theorem for measurable real functions converging at
every point of a measurable set A of finite mass to a measurable function.
For each positive ε, remove a measurable subset of A of mass strictly below
ε so that convergence on the remainder is uniform. In other words, each
desired accuracy must have a single cutoff valid at every remaining point.

Hint. Treat each desired accuracy separately and give it a summable
portion of the exceptional mass.

Solution. Choose a finite positive budget b below ε. For each k starting at
zero, consider the points of A where some term from index N onward has
absolute error at least 1/(k + 1). These sets are measurable by countable
unions and decrease to the empty set as N increases. By the one-finite-term
lemma their masses tend to zero. Choose a cutoff for each k with cost at
most b divided by 2 raised to the power k + 1. The geometric series sums to
b, so the union of the chosen bad sets costs at most b. Outside it, any
requested positive accuracy is met by choosing k with 1/(k + 1) below that
accuracy and using the selected cutoff for k.
-/

theorem uniform_after_removal {μ : Measure Ω} {A : Set Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {ε : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hm : MeasurableSet A) (ha : μ A ≠ ∞)
    (h : ∀ ω ∈ A, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) (he : 0 < ε) :
    ∃ B ⊆ A, MeasurableSet B ∧ μ B < ε ∧ TendstoUniformlyOn f g atTop (A \ B) := by
  obtain ⟨δ, hd, he'⟩ := exists_between he
  obtain ⟨B, hs, hb, hm', hu⟩ := tendstoUniformlyOn_of_ae_tendsto
    (fun n ↦ (hf n).stronglyMeasurable) hg.stronglyMeasurable hm ha
    (Eventually.of_forall h) hd
  exact ⟨B, hs, hb, hm'.trans_lt he', hu⟩

end ObservedLimits

/-!
## 12. Uniform accuracy and countable dependence

The cutoff for pointwise convergence may depend on the observation point.
Can the discrepancy between pointwise and uniform convergence persist even
when each point is wrong only once? For our second question we change
perspective. Can a single real reading depend on uncountably many tests in
an essential way?

Scope. We test the two countability arguments from Chapters 8 and 11.
Counting measure on the natural numbers gives each point mass one. Its full
σ-algebra makes every real function measurable. For the second question the
sample space and family of generators are arbitrary.
-/

/-!
Exercise. At stage n, make exactly one natural number carry an error of one
and all others carry zero. Choose the point to be n itself. Show that each
error function is measurable and that this moving pulse tends pointwise to
zero.

Hint. Fix the point before choosing the cutoff.

Solution. The full σ-algebra contains every inverse image. Once a point k is
fixed, every stage n > k has value zero there. This gives pointwise
convergence, with k + 1 as a possible cutoff.
-/

noncomputable def movingPulse (n k : ℕ) : ℝ := if k = n then 1 else 0

theorem pulse_converges :
    (∀ n, Measurable (movingPulse n)) ∧
      ∀ k, Tendsto (fun n ↦ movingPulse n k) atTop (𝓝 0) := by
  refine ⟨fun _ ↦ measurable_of_countable _, fun k ↦ ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [movingPulse, hn.ne]

/-!
Exercise. Can the conclusion of Egorov’s theorem fail on an infinite-mass
space? For the moving pulse show that no set of counting measure below one
can be removed to obtain uniform convergence to zero.

Hint. What does it cost to discard a single point?

Solution. The whole space has infinite mass. Any exceptional set of mass
below one must be empty, since each point already costs one unit. Uniform
convergence would eventually force the error at every point below one. At
the point n and stage n the error is exactly one, a contradiction.
-/

theorem pulse_defeats_uniformity :
    Measure.count (univ : Set ℕ) = ∞ ∧
      ∀ B : Set ℕ, Measure.count B < 1 →
        ¬ TendstoUniformlyOn movingPulse (fun _ ↦ 0) atTop (univ \ B) := by
  refine ⟨Measure.count_apply_infinite Set.infinite_univ, ?_⟩
  intro B hB hu
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 one_pos).exists
  have hnB : n ∉ B := by
    intro h
    have hh := measure_mono (μ := Measure.count) (singleton_subset_iff.mpr h)
    rw [Measure.count_singleton] at hh
    exact hB.not_ge hh
  have h := hn n ⟨mem_univ _, hnB⟩
  simp [movingPulse] at h

/-!
Workshop. Suppose a real observation is measurable for the σ-algebra
generated by a possibly uncountable class C. Show that a countable
subclass already suffices for that observation.

Hint. Test strict sublevel sets at rational thresholds and use the
countable witness result of Chapter 8 on each event.

Solution. For every rational q choose a countable subclass generating
the event that the value is less than q. Their union is a countable
subclass of C and generates every one of these events. A strict sublevel
set at an arbitrary real threshold is the union of the rational ones
below it, by density. These half-lines generate the Borel σ-algebra.
The same subclass therefore works for every Borel test on the reading.
-/

theorem observable_countable_witness {Ω : Type*} {C : Set (Set Ω)} {f : Ω → ℝ}
    (hf : Measurable[generateFrom C] f) :
    ∃ D ⊆ C, D.Countable ∧ Measurable[generateFrom D] f := by
  have h (q : ℚ) := countable_witness (hf (show MeasurableSet (Iio (q : ℝ)) from measurableSet_Iio))
  choose D hs hc hm using h
  refine ⟨⋃ q, D q, iUnion_subset hs, countable_iUnion hc, ?_⟩
  change Measurable[generateFrom (⋃ q, D q), borel ℝ] f
  rw [Real.borel_eq_generateFrom_Iio_rat, iUnion_singleton_eq_range]
  let : MeasurableSpace Ω := generateFrom (⋃ q, D q)
  apply measurable_generateFrom
  rintro _ ⟨q, rfl⟩
  exact generateFrom_mono (subset_iUnion D q) _ (hm q)

/-!
## 13. When can an integral detect a difference?

If two integrable readings have the same mean, positive and negative
discrepancies may cancel. To measure a disagreement without cancellation,
integrate its magnitude. We first determine when this procedure detects a
nonzero signal, then ask how much a small exceptional set can contribute.

Scope. Nonnegative functions may take the value infinity. For signed
integrals we use integrable real functions and allow spaces of infinite
mass. The nonzero set of f, called Function.support in Lean, is the set
where f differs from zero. It need not be closed.
-/

/-!
Example. For a nonnegative measurable function with finite range, compute
the integral using exactly one summand for each distinct output.

Proof. Partition the sample space by the sets on which the function has
a given value. These sets are measurable, pairwise disjoint and cover the
space. Each piece contributes its value times its measure by the definition
of a simple integral. Combining equal values is legitimate by additivity,
including on the zero level where zero times infinity gives zero.
-/

section Detection

open scoped Function

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem simple_integral (f : SimpleFunc Ω ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑ y ∈ f.range, y * μ (f ⁻¹' {y}) := by
  rw [f.lintegral_eq_lintegral μ]
  rfl

/-!
Theorem. A nonnegative measurable function integrates to zero exactly when
it vanishes almost everywhere.

Proof. By almost everywhere monotonicity, a function vanishing almost
everywhere integrates to zero. Conversely, the nonzero set is the union over
positive integers k of the events where the function exceeds 1/k. If the
union has positive measure, some such event has positive measure by
countable subadditivity. The integral is at least the mass of that event
divided by k, contradicting zero integral.
-/

theorem nonnegative_integral_zero_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
  lintegral_eq_zero_iff hf

/-!
Corollary. A nonnegative measurable function has positive integral exactly
when its nonzero set has positive measure.

Proof. The preceding theorem identifies zero integral with zero measure of
the nonzero set. Both numbers are nonnegative, so negating this equivalence
gives the claim, even when either is infinite.
-/

theorem nonnegative_integral_positive_iff {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (0 < ∫⁻ x, f x ∂μ) ↔ 0 < μ (Function.support f) :=
  lintegral_pos_iff_support hf

/-!
Lemma. A nonnegative measurable function with finite integral is finite
almost everywhere.

Proof. On its infinite level set the function exceeds each positive integer
k. Its integral is therefore at least k times the mass of that set for every
k. Positive mass would force an infinite integral.
-/

theorem finite_integral_finite_ae {f : Ω → ℝ≥0∞} (hf : Measurable f)
    (hi : (∫⁻ x, f x ∂μ) < ∞) : ∀ᵐ x ∂μ, f x < ∞ :=
  ae_lt_top hf hi.ne

/-!
Lemma. Two nonnegative functions agreeing almost everywhere have equal lower
integrals, even without measurability.

Proof. Almost everywhere equality supplies both pointwise inequalities off a
null set. Applying Chapter 3’s monotonicity result in each direction gives
both integral inequalities.
-/

theorem nonnegative_integral_congr {f g : Ω → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    (∫⁻ x, f x ∂μ) = ∫⁻ x, g x ∂μ :=
  lintegral_congr_ae h

/-!
Theorem. If integrable real functions satisfy f ≤ g almost everywhere, their
integrals have the same order.

Proof. The difference g − f agrees almost everywhere with the difference of
measurable versions. Its magnitude is bounded by the sum of two integrable
magnitudes. Thus it is integrable. Since its negative part vanishes almost
everywhere, its integral is nonnegative. By linearity this integral equals
the integral of g minus that of f.
-/

theorem integral_monotone {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : f ≤ᵐ[μ] g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg h

/-!
Lemma. Every real linear combination of two integrable real functions is
integrable.

Proof. The combination agrees almost everywhere with the corresponding
combination of measurable versions. Its absolute value is bounded by the sum
of the two absolute values weighted by the absolute coefficients. This bound
has finite integral by nonnegative linearity.
-/

theorem integrable_combination {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (a b : ℝ) :
    Integrable (fun x ↦ a * f x + b * g x) μ :=
  (hf.const_mul a).add (hg.const_mul b)

/-!
Exercise. For two integrable real functions f and g, show that the absolute
difference of their integrals is at most the integral of the pointwise
absolute error.

Hint. Integrate both inequalities bounding a real number by its magnitude
and the negative of its magnitude.

Solution. Apply these inequalities to f − g, whose absolute value is
integrable. Monotonicity puts the difference of the integrals between
the negative integral of the absolute error and the positive one.
This is exactly the desired absolute bound.
-/

theorem integrated_error {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ) (fun x ↦ f x - g x))

/-!
Workshop. Given an integrable real function f and a positive tolerance ε,
find a positive mass threshold δ such that the integral of the magnitude of
f over any set of outer mass below δ is less than ε. The set need not be
measurable.

Hint. Split off a bounded approximation before choosing the threshold.

Solution. Choose a finite number b with 0 < b < ε. Take a measurable version
of the magnitude. Its truncations at positive integer levels increase to it.
By monotone convergence and finiteness of the total integral, choose K ≥ 1
such that the integral of the excess above K is below b/2. Set δ = b/(2K).
For any set of outer mass below δ, take a measurable envelope of the same
mass. On this envelope the bounded part contributes less than Kδ = b/2. The
excess costs at most its integral on the whole space. The integral on the
original set is at most that on the envelope, since restriction to a smaller
set decreases the measure. Changing versions has no effect because null sets
remain null under restriction.
-/

theorem small_sets_small_integrals {f : Ω → ℝ} (hf : Integrable f μ)
    {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ δ > 0, ∀ A, μ A < δ → (∫⁻ x in A, ‖f x‖ₑ ∂μ) < ε :=
  exists_pos_setLIntegral_lt_of_measure_lt hf.hasFiniteIntegral.ne he.ne'

end Detection

/-!
## 14. Sums, partitions and changing the space

A series is an integral in which each natural number carries unit mass. This
viewpoint lets us use the convergence theorems of Chapter 3 to exchange
summation and limits. Next we change the information, the measure, or the
space itself and ask what a fixed integrand records.

Scope. A nonnegative sum may be infinite. For an arbitrary index set it
means the supremum of sums over finite subsets. Signed sums below are
absolutely convergent when computed using an integrable function. For signed
transport we also explain Lean’s convention outside the integrable case.
-/

/-!
Example. For a nonnegative sequence, integration against counting measure on
the natural numbers gives the sum of the sequence, possibly infinite.

Proof. Each singleton has mass one, so truncation to the first n coordinates
gives the sum of those coordinates. These truncations increase pointwise to
the full sequence. Monotone convergence identifies its integral with the
supremum of the partial sums.
-/

theorem counting_sum (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, f n ∂Measure.count) = ∑' n, f n :=
  lintegral_count f

/-!
Lemma. A real sequence is integrable for counting measure exactly when the
series of its absolute values converges.

Proof. Every sequence is measurable on the full σ-algebra. Apply the
preceding formula to the absolute values. Their integral is finite exactly
when the increasing partial sums are bounded, which is equivalent to
convergence of this nonnegative real series.
-/

theorem counting_integrability (f : ℕ → ℝ) :
    Integrable f Measure.count ↔ Summable (fun n ↦ |f n|) := by
  simp only [integrable_count_iff, Real.norm_eq_abs]

/-!
Theorem. For an integrable real sequence its integral against counting
measure equals its real series sum.

Proof. The positive and negative parts are bounded by the magnitude and have
finite sums. The nonnegative counting formula computes both integrals.
Subtract the series term by term, justified by absolute convergence, to
obtain the signed series.
-/

theorem counting_signed_sum {f : ℕ → ℝ} (hf : Integrable f Measure.count) :
    (∫ n, f n ∂Measure.count) = ∑' n, f n := by
  simpa only [count_real_singleton, one_smul] using integral_countable hf

/-!
Exercise. For an array of nonnegative entries increasingly approaching
a limit in each column, show that the supremum of the row sums equals
the sum of the column limits.

Hint. Write each infinite row sum as an integral.

Solution. Regard the nth row as a measurable function of the column
index. At each index its values are increasing, so the pointwise limit
is the supremum over n. Integrate that supremum against counting measure.
Monotone convergence moves the supremum outside the integral, giving the
desired supremum of sums, including the case of infinite total.
-/

theorem increasing_rows (f : ℕ → ℕ → ℝ≥0∞)
    (h : ∀ k, Monotone (fun n ↦ f n k)) :
    (∑' k, ⨆ n, f n k) = ⨆ n, ∑' k, f n k := by
  simpa only [lintegral_count] using
    (monotone_convergence (μ := Measure.count) (f := f)
      (fun _ ↦ measurable_of_countable _) (Eventually.of_forall h))

/-!
Workshop. In a real array, assume the entries in each column converge as the
row index increases. Suppose a single summable sequence bounds their
absolute values, with one bound per column. Prove convergence of the row
sums to the sum of the column limits.

Hint. Integrate the majorant with counting measure.

Solution. The majorant is nonnegative by the bound applied to the first
row. Thus its absolute series converges and it is integrable. The
dominated convergence argument of Chapter 3 now gives integrability of
all rows and of the limiting row, together with convergence of their
integrals. Each integral is its absolutely convergent row sum.
-/

theorem dominated_rows {f : ℕ → ℕ → ℝ} {M g : ℕ → ℝ}
    (hM : Summable M) (h : ∀ n k, |f n k| ≤ M k)
    (hl : ∀ k, Tendsto (fun n ↦ f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n ↦ ∑' k, f n k) atTop (𝓝 (∑' k, g k)) := by
  have hi : Integrable M Measure.count := by
    apply (counting_integrability M).mpr
    have hpos : ∀ k, 0 ≤ M k := fun k ↦ (abs_nonneg _).trans (h 0 k)
    simpa only [abs_of_nonneg (hpos _)] using hM
  obtain ⟨hr, hg, ht⟩ := dominated_convergence (f := f) (g := g)
    (fun n ↦ (measurable_of_countable (f n)).aestronglyMeasurable) hi
    (fun n ↦ Eventually.of_forall fun k ↦ by simpa only [Real.norm_eq_abs] using h n k)
    (Eventually.of_forall hl)
  simpa only [counting_signed_sum hg, counting_signed_sum (hr _)] using ht

/-!
Theorem. On a finite measure space let real functions, each measurable up to
a null set, converge almost everywhere to g. If one constant bounds their
absolute values almost everywhere, their integrals converge to the integral
of g.

Proof. The constant function with that value has absolute integral equal
to its magnitude times the mass of the space. This is finite. Apply
dominated convergence with this integrable majorant.
-/

section Transport

open scoped Function

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem bounded_convergence [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (c : ℝ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ c)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
  (dominated_convergence hf (integrable_const c) hbound hlim).2.2

/-!
Example. Restrict a measure to a smaller σ-algebra. The integral of
a nonnegative function already measurable for this smaller σ-algebra
is unchanged.

Proof. For an indicator this is the defining equality of masses on
the smaller σ-algebra. Finite linear combinations give the same rule
for nonnegative simple functions. Increasing simple approximations in
the smaller σ-algebra and monotone convergence finish the argument.
-/

theorem integrate_with_less_information {m : MeasurableSpace Ω} (hle : m ≤ mΩ)
    {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    (∫⁻ x, f x ∂μ.trim hle) = ∫⁻ x, f x ∂μ :=
  lintegral_trim hle hf

/-!
Example. For any family of measures on the same measurable space, the lower
integral of a nonnegative function against their sum equals the sum of the
individual lower integrals. The index set may be uncountable and the
function need not be measurable.

Proof. For a simple function the identity follows by summing over its
finitely many level sets and using the definition of the sum measure. Now
take a general nonnegative f. Each simple function below f gives a sum
bounded by the sum of the individual lower integrals. Taking the supremum
gives the upper bound.

For the converse, fix a finite set of indices. For each selected measure
choose a simple function below f. Their pointwise maximum, taken to be zero
for an empty selection, is still simple and below f. Its integral against
the full sum dominates the sum of the selected integrals. Take the supremum
over each choice independently, obtaining the sum of the individual lower
integrals for this finite set. This works even if a supremum is infinite,
since the finite lower bounds are then arbitrarily large. Taking the
supremum over all finite sets proves the reverse bound.
-/

theorem integration_sum_measure {ι : Type*} (ν : ι → Measure Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ x, f x ∂Measure.sum ν) = ∑' i, ∫⁻ x, f x ∂ν i :=
  lintegral_sum_measure f ν

/-!
Theorem. The lower integral of any nonnegative function over a countable
disjoint union of measurable sets equals the sum of its lower integrals over
those sets.

Proof. Restrict the measure to the union and test it on a measurable set.
The test splits into disjoint intersections with the pieces. Countable
additivity therefore identifies the restriction with the sum of the
individual restrictions. The preceding result applies to any nonnegative
integrand.
-/

theorem integrate_disjoint_union {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A)) (f : Ω → ℝ≥0∞) :
    (∫⁻ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫⁻ x in A n, f x ∂μ :=
  lintegral_iUnion hm hd f

/-!
Theorem. For a real function integrable on a countable disjoint union of
measurable sets, its integral over the union is the sum of the integrals
over those sets.

Proof. Apply the nonnegative formula to the positive and negative parts.
Both totals are finite, and the series of absolute contributions is bounded
by the integral of the absolute value on the union. Subtraction is
legitimate.
-/

theorem integrate_disjoint_union_signed {A : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (A n)) (hd : Pairwise (Disjoint on A))
    {f : Ω → ℝ} (hf : IntegrableOn f (⋃ n, A n) μ) :
    (∫ x in ⋃ n, A n, f x ∂μ) = ∑' n, ∫ x in A n, f x ∂μ :=
  integral_iUnion hm hd hf

/-!
Theorem. Let T be a measurable transformation and f a measurable real output
function. Integrating f against the transported measure gives the same real
value as integrating the composition with T against the original measure.

Proof. For an indicator, both sides measure the same inverse image.
Linearity and monotone approximation extend the formula to nonnegative
functions as in Chapter 3. Apply this formula to the magnitude to obtain the
integrability equivalence. In the integrable case subtract the finite
integrals of the positive and negative parts. If integrability fails, both
signed integrals return zero by Lean’s convention. This zero carries no
claim of finite expectation.
-/

theorem integrate_against_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} (hT : Measurable T) (hf : Measurable f) :
    (∫ y, f y ∂Measure.map T μ) = ∫ x, f (T x) ∂μ :=
  integral_map hT.aemeasurable hf.aestronglyMeasurable

/-!
Lemma. A measurable real f is integrable under the law of a measurable T
exactly when its composition with T is integrable under the original
measure.

Proof. Both functions are measurable in their respective spaces. The
nonnegative transport identity applied to the magnitude equates their
absolute integrals. Finiteness therefore holds on one side exactly when it
holds on the other.
-/

theorem integrable_pushforward {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} (hT : Measurable T) (hf : Measurable f) :
    Integrable f (Measure.map T μ) ↔ Integrable (f ∘ T) μ :=
  integrable_map_measure hf.aestronglyMeasurable hT.aemeasurable

/-!
Theorem. Let T and a nonnegative output function f be measurable.
Integrating f over a measurable output event under the law of T gives the
integral of its composition with T over the inverse image of that event.

Proof. Set f to zero outside the output event. After composition the new
function equals f evaluated at T inside the inverse image and vanishes
elsewhere. The nonnegative transport formula gives the identity, even with
infinite totals.
-/

theorem localized_nonnegative_transport {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ≥0∞} {A : Set E}
    (hT : Measurable T) (hf : Measurable f) (hA : MeasurableSet A) :
    (∫⁻ y in A, f y ∂Measure.map T μ) = ∫⁻ x in T ⁻¹' A, f (T x) ∂μ :=
  setLIntegral_map hA hf hT

/-!
Theorem. For measurable T and measurable real f the same restriction formula
holds. The output event must be measurable.

Proof. Again set f to zero outside the chosen event. The signed transport
formula applies to this modified function. On either side, integrating the
modified function over the whole space gives precisely the restricted
integral. This also handles a function that becomes integrable only after
restriction. If the restricted functions still fail to be integrable, both
signed values are zero by convention.
-/

theorem localized_real_transport {E : Type*} [MeasurableSpace E]
    {T : Ω → E} {f : E → ℝ} {A : Set E}
    (hT : Measurable T) (hf : Measurable f) (hA : MeasurableSet A) :
    (∫ y in A, f y ∂Measure.map T μ) = ∫ x in T ⁻¹' A, f (T x) ∂μ :=
  setIntegral_map hA hf.aestronglyMeasurable hT.aemeasurable

end Transport

/-!
## 15. Bayes' rule for measurable events

A scanner produces a flag F. A technician wants to know whether a defect D
caused it. The fraction of defective units that trigger a flag is measured
among defective units. The fraction the technician wants is measured among
flagged units. Both counts contain the same joint event, so changing the
denominator is the whole issue.

Definition. For an event A with positive probability, restrict P to A and
divide every mass by P(A). The resulting measure is written P\[|A\] in Lean.
Its value on B is P\[B | A\]. This single number differs from the random
variable of Chapter 6, which gives a forecast at each information state.

Scope. P is a probability measure. The formal identities extend to null
conditioning events by assigning the zero measure there. We give that
extension its own exercise. All numerical posteriors use positive evidence.
-/

section Evidence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D F : Set Ω}

/-!
Lemma. Restricting and rescaling on a set of positive probability gives
a probability measure.

Proof. The restriction has total mass P(D), since intersecting the whole
space with D gives D. This mass is finite and nonzero. Its reciprocal
therefore scales the total to one.
-/

theorem normalized_evidence (hd : P D ≠ 0) : IsProbabilityMeasure P[|D] :=
  cond_isProbabilityMeasure hd

/-!
Lemma. Multiply the conditional flag rate by the prevalence of defects to
recover the probability of a flagged defective unit.

Proof. If the conditioning event has positive mass, its reciprocal cancels
that mass. If it has zero mass, the joint event lies inside a null set and
the product also vanishes. Measurability of D suffices for the restriction
formula, even for the outer mass of an arbitrary F.
-/

theorem joint_from_rate (hD : MeasurableSet D) (F : Set Ω) :
    P[F | D] * P D = P (D ∩ F) :=
  cond_mul_eq_inter hD F P

/-!
Theorem. The overall flag rate is the sum of the two conditional rates
weighted by the masses of the defective and sound populations.

Proof. Apply the lemma to D and its complement. The two intersections are
disjoint and cover F. Splitting along the measurable set D adds their
masses, even when F is an arbitrary subset.
-/

theorem flag_rate (hD : MeasurableSet D) :
    P[F | D] * P D + P[F | Dᶜ] * P Dᶜ = P F := by
  rw [joint_from_rate hD, joint_from_rate hD.compl, inter_comm D F, inter_comm Dᶜ F]
  exact measure_inter_add_sdiff F hD

/-!
Theorem. The posterior probability of a defect given a flag is the
sensitivity times the prior probability of a defect, divided by the flag rate.

Proof. Write out the definition with F in the denominator. Exchange the
order of the two sets in the numerator and apply the joint mass lemma.
With zero evidence the same algebraic identity holds because the joint
mass is zero and extended multiplication sets infinity times zero to zero.
-/

theorem reverse_evidence (hD : MeasurableSet D) (hF : MeasurableSet F) :
    P[D | F] = (P F)⁻¹ * (P[F | D] * P D) := by
  rw [joint_from_rate hD, inter_comm D F, cond_apply hF]

/-!
Exercise. Condition on a null observation. What measure does Lean return?
Can it be used as a probability distribution?

Hint. Compute its total mass on the whole space.

Solution. The restriction is the zero measure. Scalar multiplication by the
extended reciprocal still gives zero, so the total mass is zero. A probability
measure must instead have mass one. Conditioning on a point of a continuous
distribution needs additional structure for a probabilistic interpretation.
-/

theorem null_observation (h : P F = 0) :
    P[|F] = 0 ∧ ¬ IsProbabilityMeasure P[|F] := by
  have he : P[|F] = 0 := cond_eq_zero_of_meas_eq_zero h
  refine ⟨he, ?_⟩
  intro hp
  have hu := hp.measure_univ
  rw [he] at hu
  simp at hu

/-!
Example. One unit in a hundred is defective. A scanner flags nine tenths
of defective units and one tenth of sound units. Among flagged units the
posterior defect rate is one twelfth.

Proof. In a reference population of 1,000 with these exact proportions,
there are 10 defective units, 9 of which get flagged. Of the 990 sound
units, 99 get flagged. Thus the relevant fraction is 9 divided by 108.
This frequency table represents probability masses scaled by 1,000.
-/

theorem scanner_fraction :
    (9/10 : ℝ) * (1/100) / (9/10 * (1/100) + 1/10 * (99/100)) = 1/12 := by
  norm_num

/-!
Workshop. Keep the two flag rates fixed. At what prevalence p does a
flag make a defect at least as likely as a sound unit? Include the endpoints
of the range of possible prevalences.

Hint. Compare the two contributions to the flag rate before dividing.

Solution. Write the two contributions as 9p/10 and (1−p)/10. Their sum
is (1+8p)/10, positive for every p between zero and one. The posterior
is at least one half precisely when the first contribution is at least the
second. This reduces to 10p ≥ 1. At p = 0 the posterior is zero and at
p = 1 it is one, in agreement with the same test.
-/

theorem scanner_threshold {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 < 9/10 * p + 1/10 * (1-p) ∧ 0 ≤ 1/10 * (1-p) ∧
    (1/2 ≤ (9/10 * p) / (9/10 * p + 1/10 * (1-p)) ↔ 1/10 ≤ p) := by
  have hd : 0 < 9/10 * p + 1/10 * (1-p) := by linarith
  refine ⟨hd, by linarith, ?_⟩
  rw [le_div_iff₀ hd]
  constructor <;> intro h <;> linarith

end Evidence

/-!
## 16. Sample means and the laws of large numbers

A detector is read n times. A single value is noisy, so the engineer averages
the readings. Should a tenfold increase in the sample size give tenfold
accuracy? First decide whether accuracy means a small variance, a small
chance of crossing a fixed threshold, or a guarantee along a single long run.

Definition. Write Xᵢ for reading i and Sₙ for the sum from i = 0 to n − 1.
The sample mean Mₙ is Sₙ/n for n positive. We set M₀ = 0 to give the sequence
a value at every natural number. Lean writes the first n indices as Finset.range n.
Use m for the common expectation and v for the common variance when they exist.

Scope. Equal laws mean equal probabilities for every Borel test, with
measurability up to null sets. Pairwise independence means independence of Xᵢ
and Xⱼ for each i ≠ j. We work on a probability space. The finite variance bound
uses a second moment. The two limit laws only need a finite first absolute
moment. Their common law can be discrete, continuous or a mixture.
-/

section Sampling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ}

noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, X i ω) / n

/-!
Example. A broken sampler copies its first reading Z into every later slot.
What does the mean display after any positive number of readings?

Proof. At outcome ω all n terms have the same value Z(ω). The display shows
nZ(ω)/n = Z(ω). This identity holds for any function Z. Copying produces
identical laws but leaves the original error unchanged.
-/

theorem repeated_reading (Z : Ω → ℝ) {n : ℕ} (hn : 0 < n) :
    sampleMean (fun _ ↦ Z) n = Z := by
  funext ω
  simp [sampleMean, mul_div_cancel_left₀, hn.ne']

/-!
Lemma. With a common integrable law, every nonempty sample mean has
expectation m, even when the readings depend on one another.

Proof. Each reading is integrable because its absolute integral is computed
from the same law. The integral of the finite sum equals the sum of the
integrals by repeated linearity. The n equal terms give nm. Division by
the positive integer n gives m.
-/

theorem sample_mean_integral (h₁ : Integrable (X 0) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : 0 < n) :
    (∫ ω, sampleMean X n ω ∂P) = ∫ ω, X 0 ω ∂P := by
  unfold sampleMean
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ (hd i).integrable_iff.mpr h₁)]
  simp [fun i ↦ (hd i).integral_eq, mul_div_cancel_left₀, hn.ne']

/-!
Theorem. For pairwise independent readings of common square-integrable
law, the variance of Mₙ is v/n for n positive. The formal equality also holds
at zero using Lean’s convention for division by zero.

Proof. Center the sum by subtracting nm. The square expands into n centered
squares and a cross term for each ordered pair of distinct indices. The
products are integrable since twice the absolute product is bounded by the
sum of the two squares. Independence factors each cross expectation into two
zero means. The squares contribute nv. Scaling by 1/n multiplies variance by
1/n², giving v/n. At zero the statistic is identically zero.
-/

theorem sample_mean_variance (h₂ : MemLp (X 0) 2 P)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (n : ℕ) :
    variance (sampleMean X n) P = variance (X 0) P / n := by
  have he : sampleMean X n = fun ω ↦ (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i) ω := by
    funext ω
    simp [sampleMean, div_eq_inv_mul]
  rw [he, variance_const_mul, IndepFun.variance_sum
    (fun i _ ↦ (hd i).memLp_iff.mpr h₂) (fun _ _ _ _ h ↦ hi h)]
  simp only [fun i ↦ (hd i).variance_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [pow_two, mul_assoc, inv_mul_cancel_left₀ hn', div_eq_inv_mul]

variable [hP : IsProbabilityMeasure P]

/-!
Exercise. Under the same assumptions, bound the chance that the sample
mean of n observations misses m by at least a, where n and a are positive.
The observations may have either sign.

Hint. Apply the deviation bound of Chapter 4 to a single random variable,
the entire sample mean.

Solution. A finite linear combination of square-integrable functions is
square-integrable. The sample mean therefore qualifies for Chebyshev’s
inequality. Its expectation is m by the lemma and its variance is v/n by
the theorem. Substitution gives P(|Mₙ − m| ≥ a) ≤ v/(na²). For fixed a,
multiplying n by ten divides this upper bound by ten.
-/

theorem sample_mean_error (h₂ : MemLp (X 0) 2 P)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |sampleMean X n ω - ∫ w, X 0 w ∂P|} ≤
      ENNReal.ofReal (variance (X 0) P / (n * a ^ 2)) := by
  have h : MemLp (sampleMean X n) 2 P :=
    by
      unfold sampleMean
      simp only [div_eq_inv_mul]
      exact (memLp_finsetSum (Finset.range n) (fun i _ ↦ (hd i).memLp_iff.mpr h₂)).const_mul _
  have bound := meas_ge_le_variance_div_sq h ha
  rw [sample_mean_integral (h₂.integrable (by norm_num)) hd hn,
    sample_mean_variance h₂ hi hd, div_div] at bound
  exact bound


/-!
Theorem. For integrable, identically distributed, pairwise independent
readings, Mₙ converges to m almost surely. This is the strong law of large
numbers. There is one exceptional set of probability zero outside which
the entire sequence converges.

Proof. We explain the truncation argument underlying the imported strong
law. First assume the readings are nonnegative. Replace Xᵢ by Yᵢ, equal
to Xᵢ when Xᵢ < i and zero otherwise. For any x ≥ 0 the number of positive
integers i with i ≤ x is at most x. Integrating this count shows that the
sum of the probabilities of a change, starting at i = 1, is at most m.
Chapter 1 gives only finitely many changes almost surely, so the difference
between the two averages tends to zero.

Fix c > 1 and put Nₖ = ⌊cᵏ⌋. At these sample sizes Chebyshev bounds the chance
that the truncated average differs from its own mean by at least a > 0 by
the sum of Var(Yᵢ) for i < Nₖ, divided by a²Nₖ². Pairwise independence survives
truncation, so again the cross terms vanish. The sum of these bounds over k
is finite. To see why, interchange the nonnegative sums. For i ≥ 1 the
coefficient of Var(Yᵢ), apart from 1/a², is bounded by C/i² because
Nₖ ≥ cᵏ/2 and cᵏ > i when i < Nₖ. Here C depends only on c.

Use Var(Yᵢ) ≤ E\[Yᵢ²\] and the common law. For a fixed value x, its contribution
to the resulting sum is x² times the sum of 1/i² over positive i > x. This
is at most 2x. For x < 1 bound the series by 2. For x ≥ 1 compare the tail
with the integral of 1/t² from ⌊x⌋ to infinity. Integration against the
common law now gives the required finite bound.

Apply Chapter 1 to each tolerance 1/j for positive integers j. The centered
averages converge to zero along Nₖ almost surely. The truncated expectations
tend to m by dominated convergence against the common law, and so do their
averages, since any finite initial segment has vanishing weight. This gives
the desired limit along Nₖ for the original readings.

Between Nₖ and Nₖ₊₁ the original sums increase. Divide the earlier sum by the
later index for a lower bound, and the later sum by the earlier index for
an upper bound. Since the ratio of successive indices tends to c, the lower
and upper limits lie between m/c and cm. Repeat on the intersection of the
probability-one events for c = 1 + 1/j and let j increase. For signed data
apply this argument to the positive and negative parts and subtract.
-/

set_option linter.unusedSectionVars false in
theorem sample_mean_strong_law (h₁ : Integrable (X 0) P)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMean X n ω) atTop (𝓝 (∫ w, X 0 w ∂P)) :=
  strong_law_ae_real X h₁ hi hd

/-!
Lemma. Under the same first-moment assumptions, the means converge to
m in probability. This is the weak law of large numbers.

Proof. Each mean is measurable up to a null set by closure under finite
linear combinations. For any fixed positive tolerance, the indicator of
missing m by at least that tolerance eventually vanishes on every path
where the strong law holds. The indicators are bounded by the integrable
constant one. Dominated convergence sends their probabilities to zero.
-/

theorem sample_mean_weak_law (h₁ : Integrable (X 0) P)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInMeasure P (sampleMean X) atTop (fun _ ↦ ∫ w, X 0 w ∂P) := by
  refine tendstoInMeasure_of_tendsto_ae ?_ (sample_mean_strong_law h₁ hi hd)
  intro n
  exact ((Finset.aemeasurable_fun_sum (Finset.range n)
    fun i _ ↦ (hd i).aemeasurable_fst).div_const _).aestronglyMeasurable

/-!
Workshop. A detector raises a warning if the absolute error of its mean
reaches a fixed level a > 0. Only the common first absolute moment is known
to be finite. Assuming pairwise independence and identical laws, what is the
limiting warning probability?

Hint. Keep the tolerance fixed as the sample size increases.

Solution. The distance from Mₙ to m on the real line is |Mₙ − m|.
The warning event is precisely the event in the definition of convergence
in probability, so its probability tends to zero by the weak law. The proof
gives no deadline for meeting a specified reliability target.
-/

theorem sample_mean_risk_limit (h₁ : Integrable (X 0) P)
    (hi : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ P {ω | a ≤ |sampleMean X n ω - ∫ w, X 0 w ∂P|}) atTop (𝓝 0) := by
  simpa only [Real.norm_eq_abs] using
    (tendstoInMeasure_iff_norm.mp (sample_mean_weak_law h₁ hi hd) a ha)

end Sampling

/-!
## 17. Fluctuations and the central limit theorem

A fixed tolerance eventually hides most of the variation in a sample mean.
The variance formula in Chapter 16 suggests a different experiment. Multiply
the centered error by √n and call the result Zₙ. Its scale now stays fixed.
What shape does the distribution of Zₙ approach?

Definition. A centered Gaussian law with variance v > 0 has density
exp(−x²/(2v)) / √(2πv) on the real line. At v = 0 the law puts all its mass
at zero. Convergence in distribution means weak convergence of the laws,
as defined by the bounded continuous tests in Chapter 5.

Scope. We require independence of every finite collection, expressed by
iIndepFun, identical laws and a finite second moment. The Gaussian parameter
is the variance. In Lean, id under the Gaussian measure realizes the limiting
random variable on a separate space. No coupling to the sample is needed.
The central limit theorem gives a limit without a finite-sample error rate.
-/

section Fluctuations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-!
Lemma. For a sum s and a proposed mean m, multiplying s/n − m by √n
is equivalent to dividing s − nm by √n.

Proof. For n positive multiply both sides by √n. The left becomes
n(s/n − m) = s − nm and the right becomes the same expression. Cancel
the positive factor. At n = 0 both formal expressions evaluate to zero.
-/

theorem centered_mean_identity (s m : ℝ) (n : ℕ) :
    Real.sqrt n * (s / n - m) = (Real.sqrt n)⁻¹ * (s - n * m) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
    apply (eq_inv_mul_iff_mul_eq₀ hr.ne').mpr
    rw [← mul_assoc, Real.mul_self_sqrt hn'.le, mul_sub, mul_div_cancel₀ _ hn'.ne']

/-!
Theorem. For independent identically distributed real readings with mean
m and finite second moment, √n(Mₙ − m) converges in distribution to the
centered Gaussian law with variance v = Var(X₀).

Proof. The preceding identity gives Zₙ = (Sₙ − nm)/√n. Apply the centered
sum form of the central limit theorem to the readings and choose the
identity function on the limiting Gaussian space. Its law is the required
Gaussian because taking the inverse image under the identity changes no set.
The conversion to a nonnegative variance leaves v unchanged.

Here is the analytic argument behind the imported sum theorem. Write U for
X₀ − m. Its characteristic function is φ(t) = E\[exp(itU)\], where i² = −1.
For real y, integrating the derivative of exp(iy) twice gives
|exp(iy) − 1 − iy| ≤ y²/2. Hence the quotient
(exp(itU) − 1 − itU)/t² is bounded in absolute value by U²/2 and converges
to −U²/2 as t tends to zero. Apply dominated convergence to real and
imaginary parts. Since E\[U\] = 0, we get φ(t) = 1 − vt²/2 + o(t²).
The remainder divided by t² tends to zero.

Independence turns the expectation of the product of exponentials into a
product of expectations. Identical laws turn the product into φ(t/√n)ⁿ.
For fixed t this tends to exp(−vt²/2), using the exponential limit for
powers of 1 + bₙ/n when bₙ converges. The value at t = 0 is always one.
This is the characteristic function of the centered Gaussian. The Gaussian
transform formula and Lévy’s continuity theorem are the analytic inputs
from Mathlib. The latter turns pointwise convergence to a probability law’s
characteristic function into weak convergence to that law.
-/

theorem sample_mean_clt (h₂ : MemLp (X 0) 2 P)
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt n * (sampleMean X n ω - ∫ w, X 0 w ∂P)) atTop id
      (fun _ ↦ P) (gaussianReal 0 (variance (X 0) P).toNNReal) := by
  simp_rw [sampleMean, centered_mean_identity]
  exact tendstoInDistribution_inv_sqrt_mul_sum_sub HasLaw.id h₂ hi hd

/-!
Example. If v is zero, every nonempty sample mean equals m almost surely,
simultaneously for all sample sizes. This conclusion needs only the common
square-integrable law.

Proof. For each reading the squared deviation is nonnegative with integral
zero, hence vanishes almost surely. The countable union of the exceptional
sets is null. Off this union we average n copies of m and obtain m whenever
n is positive. Division by a standard deviation would be meaningless here.
-/

theorem sample_mean_flat (h₂ : MemLp (X 0) 2 P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (hv : variance (X 0) P = 0) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → sampleMean X n ω = ∫ w, X 0 w ∂P := by
  have hf : ∀ᵐ ω ∂P, ∀ i, X i ω = ∫ w, X 0 w ∂P := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have h := ae_eq_integral_of_variance_eq_zero ((hd i).memLp_iff.mpr h₂)
      ((hd i).variance_eq.trans hv)
    simpa only [(hd i).integral_eq] using h
  filter_upwards [hf] with ω hω
  intro n hn
  simp [sampleMean, hω, mul_div_cancel_left₀, hn.ne']

/-!
Exercise. Under the central limit hypotheses, identify the limiting law
of n(Mₙ − m)².

Hint. Apply one fixed continuous function after the rescaling.

Solution. The square of Zₙ equals n(Mₙ − m)². Squaring is continuous on the
whole line. Composing any bounded continuous test with squaring therefore
gives another bounded continuous test. The limit is the law of G², where G
has the centered Gaussian law of variance v.
-/

theorem sample_mean_square_limit (h₂ : MemLp (X 0) 2 P)
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * (sampleMean X n ω - ∫ w, X 0 w ∂P) ^ 2) atTop
      (fun x : ℝ ↦ x ^ 2) (fun _ ↦ P) (gaussianReal 0 (variance (X 0) P).toNNReal) := by
  have h := (sample_mean_clt h₂ hi hd).continuous_comp (g := fun x : ℝ ↦ x ^ 2)
    (continuous_id.pow 2)
  simpa only [Function.comp_def, id_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] using h

/-!
Workshop. A quality test passes when √n(Mₙ − m) ≤ t. If v > 0 and t
is fixed, prove that the pass probability tends to the Gaussian mass of
the half-line ending at t.

Hint. The indicator of a half-line jumps at one point. Check the limiting
mass of that point before passing to the limit.

Solution. The half-line has boundary \{t\}. A positive-variance Gaussian has
a density and gives that singleton mass zero. The continuity-set result of
Chapter 5 applies to the weak convergence just proved. Evaluating each law
on the half-line is the same as taking the probability of its inverse image,
exactly the pass event. This explains the role of the variance assumption
in this argument at a boundary point.
-/

theorem sample_mean_cutoff (h₂ : MemLp (X 0) 2 P)
    (hi : iIndepFun X P) (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hv : 0 < variance (X 0) P) (t : ℝ) :
    Tendsto (fun (n : ℕ) ↦ P {ω | Real.sqrt n * (sampleMean X n ω - ∫ w, X 0 w ∂P) ≤ t})
      atTop (𝓝 (gaussianReal 0 (variance (X 0) P).toNNReal (Iic t))) := by
  have h := sample_mean_clt h₂ hi hd
  have hn : (variance (X 0) P).toNNReal ≠ 0 :=
    fun hz ↦ hv.not_ge (Real.toNNReal_eq_zero.mp hz)
  have := nullSingletonClass_gaussianReal (μ := 0) hn
  have hb : (gaussianReal 0 (variance (X 0) P).toNNReal).map id (frontier (Iic t)) = 0 := by
    rw [Measure.map_id, frontier_Iic, measure_singleton]
  have hw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := Iic t) hb
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hw
  refine hw.congr' ?_
  filter_upwards with n
  exact Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic

end Fluctuations

/-!
## 18. Forecasts that respect the past

Imagine a sequence of inspections of the same shipment. At time i we know
which events in a σ-algebra ℱᵢ occurred. Every test available today will
still be available tomorrow. Such an increasing family of σ-algebras inside
the ambient one is a filtration. The report at time i must be measurable for
ℱᵢ. A process with that property is adapted.

Definition. A real martingale is an adapted integrable process M for which
the conditional expectation of Mⱼ given ℱᵢ equals Mᵢ almost surely whenever
i ≤ j. Its future values can vary. The defining condition controls what
we expect, knowing only the current information.

Scope. Time runs through the natural numbers. The measure is a probability.
All comparisons in this chapter concern fixed times. A random deadline
chosen after observing the process requires a separate argument.
-/

section Reports

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {M N : ℕ → Ω → ℝ} {i j : ℕ}

/-!
Example. A report that always announces the same real number c is a
martingale for every filtration.

Proof. A constant is measurable at every time. Its absolute integral is
finite since the total mass is one. On each event the integral of the
constant already agrees with itself, so uniqueness of conditional
expectation leaves the announcement unchanged.
-/

theorem fixed_report (c : ℝ) (ℱ : Filtration ℕ m) (P : Measure Ω)
    [IsProbabilityMeasure P] : Martingale (fun _ _ => c) ℱ P :=
  martingale_const ℱ P c

/-!
Theorem. Successive conditional forecasts of the same integrable payoff
form a martingale. The formal statement also covers Mathlib's default
conditional expectation of a nonintegrable function.

Proof. For an integrable payoff each forecast is measurable at its own
time and integrable. Conditioning tomorrow's forecast on today's information
gives today's forecast by the tower law of Chapter 6. For a nonintegrable
input the convention gives the zero process, a special case of the example.
-/

theorem forecast_process (X : Ω → ℝ) (ℱ : Filtration ℕ m) (P : Measure Ω)
    [IsProbabilityMeasure P] : Martingale (fun i => P[X | ℱ i]) ℱ P :=
  martingale_condExp X ℱ P

/-!
Lemma. On any group A identifiable by time i, the integrated forecasts
at i and j agree whenever i ≤ j.

Proof. Replace the earlier report by the conditional expectation of the later
one. The change is confined to a null set. The defining property of conditional
expectation gives the same integral on each earlier measurable event A.
-/

theorem known_group (h : Martingale M ℱ P) (hij : i ≤ j)
    {A : Set Ω} (ha : MeasurableSet[ℱ i] A) :
    (∫ ω in A, M i ω ∂P) = ∫ ω in A, M j ω ∂P :=
  h.setIntegral_eq hij ha

/-!
Exercise. Prove that the unconditional mean of a martingale is constant
from time zero onward.

Hint. Which group of outcomes is always identifiable?

Solution. The whole space belongs to the initial σ-algebra. Apply the
lemma with i equal to zero and remove both restrictions to the whole space.
No assumptions about independence enter the proof.
-/

theorem report_mean (h : Martingale M ℱ P) (j : ℕ) :
    (∫ ω, M 0 ω ∂P) = ∫ ω, M j ω ∂P := by
  simpa only [setIntegral_univ] using known_group h (Nat.zero_le j) MeasurableSet.univ

/-!
Theorem. The difference of two martingales for the same filtration is
a martingale.

Proof. Subtraction preserves measurability and integrability. At time i
take the conditional expectation of the difference at j. Linearity gives
the difference of the two conditional expectations. Outside the union of
two null sets those equal the respective time i reports.
-/

theorem report_gap (hM : Martingale M ℱ P) (hN : Martingale N ℱ P) :
    Martingale (M - N) ℱ P :=
  hM.sub hN

/-!
Workshop. A trader chooses at time i whether to hold a single unit until
time j. Let A be the event of buying. When the quoted price is a martingale
and i ≤ j, prove that the expected gain is zero.

Hint. Integrate the price change only over A. The decision must already
be measurable at time i.

Solution. Write the gain as the indicator of A times the price change.
On A its integral is the integral of the later price minus that of the
earlier price, since both prices are integrable. The two integrals agree
by the known group lemma. Outside A the position earns zero. Allowing a
decision based on the later price would remove the hypothesis used here.
-/

theorem one_trade (h : Martingale M ℱ P) (hij : i ≤ j)
    {A : Set Ω} (ha : MeasurableSet[ℱ i] A) :
    ∫ ω, A.indicator (fun x => M j x - M i x) ω ∂P = 0 := by
  rw [integral_indicator (ℱ.le i A ha)]
  rw [integral_sub (h.integrable j).integrableOn (h.integrable i).integrableOn,
      known_group h hij ha, sub_self]

end Reports

/-!
## 19. What the detector can miss

We can now answer both questions from the opening page. With many tests,
what matters is how the error events overlap. With many observation times,
what matters is whether one exceptional set works for all times at once.

Scope. In the first two results time is discrete. Independence means joint
independence of every finite collection of distinct tests. In the last
example time ranges over all real numbers. We sample one location from the
uniform law of Chapter 1.
-/

section Detector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-!
Theorem. If independent measurable error events have infinite total
probability sum, almost surely infinitely many errors occur.

Proof. Fix a starting index m. Independence makes the probability of missing
every error from m to n the product of the complementary probabilities.
Since 1 − x ≤ exp(−x), this product is bounded by the exponential of the
negative sum of the probabilities in the block. Each omitted initial segment
has finite sum. The remaining partial sums therefore tend to infinity, and
the upper bound tends to zero. Continuity from above shows that the chance
of no error after m is zero. Taking the countable union over m proves the
claim. The formal proof uses Mathlib's second Borel–Cantelli theorem.
-/

theorem recurring_failures {A : ℕ → Set Ω} (ha : ∀ n, MeasurableSet (A n))
    (hi : iIndepSet A P) (hs : (∑' n, P (A n)) = ∞) :
    P (limsup A atTop) = 1 :=
  measure_limsup_eq_one ha hi hs

/-!
Exercise. A single fault event A has probability strictly between zero and
one. The same fault is reported at every inspection. Show that the sum of
the probabilities diverges even though recurrence has probability below one.

Hint. Write out the union of the events after any starting time.

Solution. Every tail union is A. Their intersection is A too, so the mass
of the limsup is strictly below one. The partial sums of the positive
constant P(A) grow without bound. The set identity and sum calculation
even work with arbitrary subsets measured by their outer mass.
-/

theorem repeated_fault {A : Set Ω} (hp : 0 < P A) (hl : P A < 1) :
    (∑' _ : ℕ, P A) = ∞ ∧ P (limsup (fun _ : ℕ => A) atTop) < 1 :=
  ⟨ENNReal.tsum_const_eq_top_of_ne_zero hp.ne', by rw [limsup_const]; exact hl⟩

end Detector

noncomputable def flash (t ω : ℝ) : ℝ := if ω = t then 1 else 0

/-!
Example. A detector flashes at a uniformly chosen instant ω in the interval
from zero to one. A second detector stays dark. For each fixed time t the two
readings agree almost surely.

Proof. At the specified time a discrepancy requires ω = t. A singleton has
zero length, and restriction to the sampling interval preserves this null
set. The exceptional set can change when we choose another time.
-/

theorem fixed_time_dark (t : ℝ) :
    flash t =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] (fun _ => 0) := by
  have hn : ∀ᵐ ω : ℝ ∂volume, ω ≠ t := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hn] with ω h
  simp [flash, h]

/-!
Lemma. For every outcome the two entire paths disagree.

Proof. Having fixed the outcome, choose t equal to that outcome. At that time
the first reading is one and the other is zero.
-/

theorem flash_seen (ω : ℝ) : ∃ t, flash t ω ≠ 0 :=
  ⟨ω, by simp [flash]⟩

/-!
Workshop. Decide whether the detectors are indistinguishable. Compare the
result with the continuity condition in Chapter 7.

Hint. To refute simultaneous agreement, compute the set on which all
coordinates are equal.

Solution. The lemma gives a witness of disagreement for every outcome.
Consequently the simultaneous agreement set is empty. The sampling interval
has mass one, so this agreement cannot hold almost surely. The spike path
fails continuity at its sole bright instant. Observing only a countable dense
schedule misses a flash that may occur between observations.
-/

theorem flash_records_differ :
    ¬ Indistinguishable (volume.restrict (Ioc (0 : ℝ) 1)) flash (fun _ _ => 0) := by
  letI : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := unit_interval_probability
  intro h
  have hagree : ∀ᵐ ω ∂volume.restrict (Ioc (0 : ℝ) 1), ∀ t, flash t ω = 0 := h
  obtain ⟨ω, hω⟩ := hagree.exists
  obtain ⟨t, ht⟩ := flash_seen ω
  exact ht (hω t)

end MathBooks.Probability

noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators Topology
namespace MathBooks.Probability

/-!
## 20. A finite probability space

A coin lands bright side up three times in five on average. A second coin always
lands bright side up. Both descriptions use the words bright and dark. What
distinguishes them mathematically is the mass assigned to each outcome.

Start with a finite set Ω of mutually exclusive, exhaustive outcomes. Give i a
real weight wᵢ ≥ 0, with ∑\_(i ∈ Ω)wᵢ = 1. The pair is a probability law. An
event A is a subset of outcomes, and its probability is P(A) = ∑\_(i ∈ A)wᵢ. An
empty sum equals zero. The same outcome can belong to many events.

In Lean, a type carries the possible outcomes. Fintype supplies a list without
repetition of all its elements, and DecidableEq lets us test whether two
outcomes agree. We write univ for all outcomes and m.pr A for the probability of
A under law m.

Scope. Finite sample spaces with real weights. Outcomes of weight zero are
allowed.
-/

/-!
Theorem. The sure event. Every finite probability law gives the whole sample
space probability one.

Proof. The event Ω contains each outcome once. Substituting it into the
definition of event probability produces the sum of all weights, exactly the sum
constrained by normalization. P(Ω) = ∑\[i ∈ Ω\] wᵢ = 1. In Lean, the field total
holds the evidence that the sum equals one. The two sides of the desired
assertion reduce to the type of this evidence, so the proof can supply that
field directly.

Reading note. A law is data together with proofs of its required properties. A
collection of arbitrary scores becomes a candidate law only after the two checks
on its weights.
-/

variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def Law.pr (m : Law Ω) (A : Finset Ω) := ∑ i ∈ A, m.w i

theorem sure (m : Law Ω) : m.pr univ = 1 := m.total

/-!
Lemma. An empty event. For any finite probability law, P(⌀) = 0.

Proof. Write the probability as a sum. There is no i with i ∈ ⌀, so there are no
summands. A finite sum starts with the additive identity and adds each summand
in turn. Here that procedure leaves the initial zero untouched. This convention
makes it possible to remove the last element of an event and still use the same
summation rule at the next step. Lean applies the empty-sum rule after unfolding
the definition of probability.

Reading note. A set with probability zero need not be empty. A model can assign
weight zero to individual outcomes.
-/

lemma voidMass (m : Law Ω) : m.pr ∅ = 0 := by
  simp [Law.pr]

/-!
Lemma. Probability has a lower bound. For every event A, 0 ≤ P(A).

Proof. Enumerate the elements of A in any order. Start a running total at zero.
Each addition increases the total or leaves it unchanged because the weight of
the element is nonnegative. By induction the final total is nonnegative as well.
0 ≤ ∑\[i ∈ A\] wᵢ. The finite-sum lemma used below asks for the bound on each
index belonging to A. The field pos gives the bound on every index, so no
additional information about membership is necessary.

Reading note. Normalization plays no part in this argument. The same proof
applies to a finite pile of unnormalized nonnegative weights.
-/

lemma massPos (m : Law Ω) (A : Finset Ω) : 0 ≤ m.pr A :=
  sum_nonneg fun i _ => m.pos i

/-!
Theorem. Enlarging an event. If A ⊆ B, then P(A) ≤ P(B).

Proof. Keep all the terms of the sum for A. To obtain the sum for B, append
exactly the terms indexed by B\\A. No original term disappears because of the
inclusion, and no new term is counted twice. P(B) − P(A) = ∑\[i ∈ B\\A\] wᵢ ≥ 0.
The last comparison follows term by term. Lean’s sum comparison takes an
inclusion and a nonnegativity proof for each additional term. Both are available
directly.

Reading note. Strict inclusion alone cannot force a strict increase. An
additional outcome may have weight zero.
-/

theorem nested (m : Law Ω) {A B : Finset Ω} (h : A ⊆ B) :
    m.pr A ≤ m.pr B :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => m.pos i)

/-!
Example. A coin with unequal faces. Give bright probability 3/5 and dark the
remaining mass. Construct a valid law and evaluate the event consisting only of
bright.

Proof. Use the Boolean values true for bright and false for dark. More
generally, let p lie between zero and one. Put weight p at true and 1 − p at
false. The lower bound on p handles the first weight and the upper bound handles
the second. Their sum is one. Now set p = 3/5. The event contains just the true
outcome. Its sum has one term and equals 3/5.

Reading note. Keeping p as a parameter in the construction also handles coins
for which one of the two faces has probability zero.
-/

def coin (p : ℝ) (h : 0 ≤ p) (k : p ≤ 1) : Law Bool where
  w b := if b then p else 1 - p
  pos b := by cases b <;> simp [h, k]
  total := by simp

theorem biased : (coin (3/5) (by norm_num) (by norm_num)).pr {true}
    = 3/5 := by simp [Law.pr, coin]

/-!
Exercise. A ceiling for every event. Show that an event under a finite law can
never have probability greater than one.

Hint. Which event contains every event, including itself?

Solution. Every element of A belongs to the sample space by definition, giving A
⊆ Ω. The comparison theorem therefore gives P(A) ≤ P(Ω). The right side equals
one by normalization. Chaining the inequality and equality gives the claim. 0 ≤
P(A) ≤ 1. The left inequality here recalls the earlier lemma. The code below
proves the new upper bound.

Reading note. A useful check when counting is to test the largest possible event
first. Even before computing its probability, every proposed answer must satisfy
this ceiling.
-/

theorem massBound (m : Law Ω) (A : Finset Ω) : m.pr A ≤ 1 :=
  (nested m (subset_univ A)).trans_eq (sure m)

/-!
Exercise. Recovering the weights. Given the probability of each event, recover
the original weight wᵢ of a specified outcome i.

Hint. Choose an event whose sum has only one summand.

Solution. Take the singleton \{i\}. An index contributes to its sum precisely when
it equals i. Thus the sum reduces to one copy of the value at i. P(\{i\}) = ∑\[j ∈
\{i\}\] wⱼ = wᵢ. This also works for an outcome with weight zero. No division or
positivity assumption is needed to recover an individual weight.

Reading note. The indices are the outcomes. Equal numerical weights at two
distinct indices still represent two separate contributions to a larger event.
-/

theorem atomic (m : Law Ω) (i : Ω) : m.pr {i} = m.w i := by
  simp [Law.pr]

/-!
Workshop. When counting is justified. A finite law assigns the same real weight
c to every outcome. Derive a probability formula for every event using only
cardinalities.

Hint. Work out what normalization says about c before dividing by the size of
the sample space.

Solution. Put n = |Ω|. Summing the constant weight over Ω gives nc = 1. In
particular n cannot be zero, since that would give 0 = 1. For k = |A|, summing
over A gives P(A) = kc. nP(A) = nkc = k(nc) = k, P(A) = k/n. The formal proof
first clears the now legitimate denominator. The cardinalities are cast into the
real numbers so division retains fractional values.

Reading note. The hypothesis concerns the elementary outcomes you decide to
count. Categories obtained by grouping unequal numbers of outcomes may have
unequal probabilities.
-/

theorem uniformRule (m : Law Ω) (c : ℝ) (h : ∀ i, m.w i = c)
    (A : Finset Ω) : m.pr A = A.card / (Fintype.card Ω : ℝ) := by
  have H := m.total
  simp [h] at H
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by
    intro hz
    simp [hz] at H
  apply (eq_div_iff hp).2
  simp only [Law.pr, h, sum_const, nsmul_eq_mul]
  rw [mul_assoc, mul_comm c, H, mul_one]

/-!
## 21. Combining events

Two alarms share a power supply. A report lists the fraction of times each alarm
rings. To find the fraction on which at least one rings, we need to account for
simultaneous alarms. The same difficulty arises when counting students enrolled
in two courses.

Write A ∪ B for outcomes belonging to either event or both, and A ∩ B for
outcomes in both. The difference A\\B contains the outcomes in A that lie outside
B. The complement A^(c) abbreviates Ω\\A. Two events are disjoint if their
intersection is empty.

Imagine keeping one receipt for each contributing weight. Adding two
probabilities can leave you with two receipts for one outcome. The identities in
this chapter record exactly where to return the extra receipt. They work for any
nonnegative weights with total one.

Scope. Two events under one finite law. No independence assumption.
-/

/-!
Theorem. Paying once for an overlap. For every pair of events, P(A ∪ B) + P(A ∩
B) = P(A) + P(B).

Proof. Look at one outcome of weight w. Outside both sets its contribution is
zero on both sides. In exactly one set it contributes w to the union and to
exactly one summand on the right. In both sets it contributes w twice on both
sides, once to the union and once to the intersection on the left. Every outcome
contributes equally to both totals, so summing gives equality. The finite-sum
identity in Lean packages precisely this counting argument.

Reading note. Subtracting the overlap gives the usual two-event inclusion and
exclusion formula.
-/

section
variable [DecidableEq Ω]

theorem inclusion (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∪ B) + m.pr (A ∩ B) = m.pr A + m.pr B :=
  sum_union_inter

/-!
Lemma. Split an event by a test. For arbitrary A,B, P(A ∩ B) + P(A\\B) = P(A).

Proof. Take an outcome in A. Membership in B has exactly two possible answers. A
yes assigns it to A ∩ B, while a no assigns it to A\\B. The two assignments
exclude one another and together account for all of A. Adding the weights in the
two groups therefore adds every original weight exactly once. Outcomes in B but
outside A contribute to neither group. This proves the claimed equality even if
one of the two groups is empty.

Reading note. We will reuse this split when a test changes the distribution we
see.
-/

lemma pieces (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∩ B) + m.pr (A \ B) = m.pr A := by
  unfold Law.pr
  have h : A \ (A ∩ B) = A \ B := by ext; simp
  rw [add_comm, ← h, sum_sdiff inter_subset_left]

/-!
Theorem. Complementation. For every event A, the probability of its complement
is 1 − P(A).

Proof. Apply the splitting identity with Ω as the event and A as the test. The
part inside the test is Ω ∩ A = A, and the other part is Ω\\A = A^(c). The sure
event has probability one, so P(A) + P(A^(c)) = 1. Subtract P(A) from both
sides. The proof uses real subtraction, and the previous upper bound guarantees
the resulting value is nonnegative.

Reading note. Whenever the description of failure is shorter than that of
success, consider counting failures first.
-/

theorem otherSide (m : Law Ω) (A : Finset Ω) :
    m.pr (univ \ A) = 1 - m.pr A := by
  have h := pieces m univ A
  rw [univ_inter, sure] at h
  linarith

/-!
Example. Two sensors. The probabilities that sensors A and B fire are 3/5 and
1/2. Both fire with probability 1/4. Find the probability of at least one
signal.

Proof. The separate rates total 3/5 + 1/2 = 11/10, which exceeds the probability
of the entire space. The double signals account for the excess counting.
Inclusion and exclusion requires removing one copy of their full probability.
P(A ∪ B) = (12/20) + (10/20) − (5/20) = (17/20). The given intersection supplies
the correction directly. Multiplying the marginal rates would introduce a new
assumption about how the sensors interact.

Reading note. The answer lies above each individual rate and below one, as
required by monotonicity.
-/

theorem overlapExample (m : Law Ω) (A B : Finset Ω)
    (a : m.pr A = 3/5) (b : m.pr B = 1/2)
    (c : m.pr (A ∩ B) = 1/4) : m.pr (A ∪ B) = 17/20 := by
  linarith [inclusion m A B]

/-!
Exercise. A safe upper estimate. Prove that P(A ∪ B) ≤ P(A) + P(B) without
knowing the intersection probability.

Hint. Start with the exact identity and check the sign of the correction.

Solution. Solve inclusion and exclusion for the union. This gives P(A ∪ B) =
P(A) + P(B) − P(A ∩ B). The subtracted number is the probability of an event,
hence is nonnegative. Dropping this subtraction can only increase the
expression. The right side is therefore an upper bound regardless of the
relationship between the events.

Reading note. A bound above one is still valid. The general upper bound of one
will be more useful in that case.
-/

theorem unionBound (m : Law Ω) (A B : Finset Ω) :
    m.pr (A ∪ B) ≤ m.pr A + m.pr B := by
  linarith [inclusion m A B, massPos m (A ∩ B)]

/-!
Exercise. How little overlap is possible?. Derive the lower estimate P(A ∩ B) ≥
P(A) + P(B) − 1.

Hint. Instead of dropping the intersection, bound the union.

Solution. Rearrange the exact identity to isolate P(A ∩ B). In the resulting
difference, replacing P(A ∪ B) by a larger number can only reduce the result.
The sure-event bound allows the replacement by one. P(A ∩ B) = P(A) + P(B) − P(A
∪ B) ≥ P(A) + P(B) − 1. All terms are real numbers, so the rearrangement remains
valid even when the last expression is negative.

Reading note. For small marginal probabilities, the lower bound zero can give
more information.
-/

theorem overlapFloor (m : Law Ω) (A B : Finset Ω) :
    m.pr A + m.pr B - 1 ≤ m.pr (A ∩ B) := by
  linarith [inclusion m A B, massBound m (A ∪ B)]

/-!
Workshop. A service guarantee. Two services are available on at least 7/8 and
4/5 of requests respectively, under a common distribution of requests. Prove
that both are available on at least 27/40 of requests.

Hint. Treat availability as an event. Do the data tell you whether the services
fail independently?

Solution. Write A and B for availability. The intersection estimate uses only
their two individual rates. Substituting lower bounds into terms with positive
signs preserves the direction of the estimate. P(A ∩ B) ≥ P(A) + P(B) − 1 ≥ ((35
+ 32 − 40)/40) = (27/40). This guarantees simultaneous service even when
failures are related. Both rates must refer to the same experiment for the
intersection to describe a single request.

Reading note. A change of denominator between the two reports could invalidate
the model before any arithmetic begins.
-/

theorem sharedFault (m : Law Ω) (A B : Finset Ω)
    (a : 7/8 ≤ m.pr A) (b : 4/5 ≤ m.pr B) :
    27/40 ≤ m.pr (A ∩ B) := by
  linarith [overlapFloor m A B]

/-!
## 22. Updating after evidence

A sorting line handles boxes from two suppliers. One supplier sends fewer boxes
but more of its boxes trigger a scanner. Among the flagged boxes, how much of
the stream comes from that supplier? The denominator has changed from all boxes
to just those with a flag.

For P(B) > 0, define P(A ∣ B) = P(A ∩ B)/P(B). Restrict attention to B and scale
its probability to one. In P(A ∣ B) read what follows the bar first. It
describes the information you have. The event before the bar is what you want to
predict.

Conditional probability is undefined here if the conditioning event has
probability zero. Lean gives division a value even at zero. We state
positive-denominator hypotheses wherever a ratio is used as a conditional
probability and justify cancellation explicitly.

Scope. Finite laws. Use a conditional probability only with a positive
denominator.
-/

/-!
Lemma. Rebuilding joint mass. If P(B) > 0, then P(A ∣ B)P(B) = P(A ∩ B).

Proof. Substitute the definition into the left-hand side. Write x = P(A ∩ B) and
b = P(B). The product becomes (x/b)b. As b > 0, we have b ≠ 0. Its
multiplicative inverse exists and the product reduces to x. Restoring the
original notation gives the joint probability. Lean converts strict positivity
into the nonzero condition required for division followed by multiplication.

Reading note. In a probability tree, the first edge selects a population and the
second edge selects a fraction within it. Their product is a fraction of the
original population.
-/

def Law.given (m : Law Ω) (A B : Finset Ω) :=
  m.pr (A ∩ B) / m.pr B

lemma rebuild (m : Law Ω) (A B : Finset Ω) (b : 0 < m.pr B) :
    m.given A B * m.pr B = m.pr (A ∩ B) :=
  div_mul_cancel₀ _ b.ne'

/-!
Theorem. A fraction of the new population. If P(B) > 0, then P(A ∣ B) ≤ 1.

Proof. Every outcome of A ∩ B belongs to B. Monotonicity gives P(A ∩ B) ≤ P(B).
Divide this inequality by the strictly positive quantity P(B). Its sign ensures
that the inequality keeps the same direction. ((P(A ∩ B))/(P(B))) ≤
((P(B))/(P(B))) = 1. In the formal proof we clear the denominator first, which
returns us to the original comparison of sets.

Reading note. If your computed conditional probability exceeds one, check that
you have counted the joint event in the numerator.
-/

theorem conditionalBound (m : Law Ω) (A B : Finset Ω)
    (b : 0 < m.pr B) : m.given A B ≤ 1 := by
  apply (div_le_iff₀ b).2
  rw [one_mul]
  exact nested m inter_subset_right

/-!
Theorem. Bayes' rule. For P(A),P(B) > 0, P(B ∣ A) = ((P(A ∣ B)P(B))/(P(A))).

Proof. Both conditioning orders recover the same set of outcomes. Multiplying
P(B ∣ A) by P(A) gives P(B ∩ A). Multiplying P(A ∣ B) by P(B) gives P(A ∩ B).
Intersection is symmetric, so the two products agree. Divide by the positive
probability P(A) to isolate the desired quantity. The denominator is the overall
probability of seeing the evidence, including cases in which B fails.

Reading note. The prior P(B) weights how frequently the proposed explanation
occurs before you see any evidence.
-/

theorem bayes (m : Law Ω) (A B : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) :
    m.given B A = m.given A B * m.pr B / m.pr A := by
  rw [rebuild m A B b]
  exact (eq_div_iff a.ne').2 (by rw [rebuild m B A a, inter_comm])

/-!
Theorem. Total probability for a split. If B and B^(c) both have positive
probability, then P(A) = P(A ∣ B)P(B) + P(A ∣ B^(c))P(B^(c)).

Proof. Divide the outcomes in A according to whether B occurs. The two parts are
disjoint, and the second can be written as A\\B = A ∩ B^(c). Their probabilities
sum to P(A) by the splitting lemma. Use the multiplication rule on each part.
Its hypotheses hold separately on the two sides. This gives the two products in
the display.

Reading note. The coefficients are the population shares. Averaging the two
conditional rates with equal weights is justified only under further conditions.
-/

theorem binaryTotal (m : Law Ω) (A B : Finset Ω)
    (b : 0 < m.pr B) (c : 0 < m.pr (univ \ B)) :
    m.pr A = m.given A B * m.pr B +
      m.given A (univ \ B) * m.pr (univ \ B) := by
  rw [rebuild m A B b, rebuild m A _ c]
  have e : A ∩ (univ \ B) = A \ B := by ext; simp
  rw [e, pieces]

/-!
Example. The scanner's workload. A supplier B provides 1/4 of the boxes. The
scanner flags 3/5 of its boxes and 1/5 of all remaining boxes. Find the overall
probability of a flag A.

Proof. The remaining share is 1 − 1/4 = 3/4. Both shares are positive, so use
total probability. The supplier contributes (3/5)(1/4) = 3/20 of all boxes as
flags. The rest contribute (1/5)(3/4) = 3/20. P(A) = (3/20) + (3/20) = (3/10).
The higher flag rate and smaller volume exactly offset one another in this
example.

Reading note. Keep all contributions on a common scale. Each product here
measures a fraction of the full incoming stream.
-/

theorem sortingLine (m : Law Ω) (A B : Finset Ω)
    (b : m.pr B = 1/4) (x : m.given A B = 3/5)
    (y : m.given A (univ \ B) = 1/5) : m.pr A = 3/10 := by
  have c := otherSide m B
  rw [binaryTotal m A B (by linarith) (by linarith), x, y, c, b]
  norm_num

/-!
Exercise. From flag to supplier. On the same line, P(A) = 3/10, P(B) = 1/4 and
P(A ∣ B) = 3/5. What fraction of the flagged boxes come from B?

Hint. The event after the conditional bar must describe the boxes already
selected.

Solution. We want P(B ∣ A). The numerator is the incoming fraction both flagged
and supplied by B. The multiplication rule gives (3/5)(1/4) = 3/20. The
denominator is the total flagged fraction, 3/10. P(B ∣ A) = ((3/20)/(3/10)) =
(1/2). The two positive marginal probabilities justify applying Bayes’ rule. The
flag has raised the supplier’s share from one quarter to one half.

Reading note. Reversing the bar changes the question even though both fractions
count the same boxes in their numerators.
-/

theorem reverseLine (m : Law Ω) (A B : Finset Ω)
    (a : m.pr A = 3/10) (b : m.pr B = 1/4)
    (x : m.given A B = 3/5) : m.given B A = 1/2 := by
  rw [bayes m A B (by linarith) (by linarith), x, a, b]
  norm_num

/-!
Exercise. Evidence that forces an event. Suppose B ⊆ A and P(B) > 0. Show that
P(A ∣ B) = 1.

Hint. Simplify the intersection before using any arithmetic.

Solution. Because B ⊆ A, every outcome of B is already in A. Thus A ∩ B = B.
Replacing the numerator by the probability of B gives P(A ∣ B) = P(B)/P(B) = 1.
The last equality uses positivity to exclude division by zero. The statement
says nothing about the possible size of A outside B.

Reading note. A high conditional probability alone does not tell you how often
the conditioning event occurs.
-/

theorem certainGiven (m : Law Ω) (A B : Finset Ω)
    (s : B ⊆ A) (b : 0 < m.pr B) : m.given A B = 1 := by
  rw [Law.given, inter_eq_right.mpr s, div_self b.ne']

/-!
Workshop. Comparing two explanations. Suppose A,B,C have positive probabilities
and P(A ∣ C) > 0. Express the posterior ratio P(B ∣ A)/P(C ∣ A) in terms of
prior probabilities and likelihoods.

Hint. Write Bayes’ rule twice and locate the common factor.

Solution. Substitute the two posterior expressions. Both have the same
normalizing denominator P(A), which is positive. Cancel this common factor in
the quotient and regroup the other terms. ((P(B ∣ A))/(P(C ∣ A))) = ((P(A ∣
B))/(P(A ∣ C))) ((P(B))/(P(C))). The extra positivity assumption ensures that
P(A ∣ C)P(C) is nonzero. No disjointness between B and C was used.

Reading note. When the explanations are complements, the ratio is the usual
posterior odds.
-/

theorem updateOdds (m : Law Ω) (A B C : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) (c : 0 < m.pr C)
    (d : 0 < m.given A C) :
    m.given B A / m.given C A =
    (m.given A B / m.given A C) * (m.pr B / m.pr C) := by
  rw [bayes m A B a b, bayes m A C a c]
  field_simp

/-!
## 23. What independence means

Two alarms can almost never ring together for very different reasons. Perhaps
one blocks the other. Perhaps each simply rings very rarely. Comparing the joint
rate with the product of the two individual rates separates these questions.

Events A and B are independent when P(A ∩ B) = P(A)P(B). This definition also
applies when one event has probability zero. Where conditioning is possible, we
will prove that the definition means learning one event leaves the probability
of the other unchanged.

For three events, pairwise independence means independence of each of the three
pairs. Mutual independence also requires the probability of the triple
intersection to equal the product of the three probabilities. A four-outcome
experiment at the end of the chapter will separate these two definitions.

Scope. Independence of events. The last problem tests three events on four
outcomes.
-/

/-!
Lemma. Symmetry of independence. If A is independent of B, then B is independent
of A.

Proof. Start with the probability P(B ∩ A). Intersection ignores order, so this
is P(A ∩ B). Independence in the given order lets us replace this number by
P(A)P(B). Real multiplication is commutative, which gives P(B)P(A). We have
reached the defining equation in the reverse order. None of the steps used a
denominator, so events of probability zero require no separate treatment.

Reading note. A statement about conditional probabilities may look asymmetric
even when the underlying independence relation is symmetric.
-/

def Law.indep (m : Law Ω) (A B : Finset Ω) :=
  m.pr (A ∩ B) = m.pr A * m.pr B

theorem swapEvents (m : Law Ω) (A B : Finset Ω) (h : m.indep A B) :
    m.indep B A := by
  unfold Law.indep at *
  rw [inter_comm, h, mul_comm]

/-!
Theorem. The information test. For P(B) > 0, A and B are independent if and only
if P(A ∣ B) = P(A).

Proof. Substitute the ratio defining P(A ∣ B). If the conditional probability
equals the unconditional one, multiply by P(B) to obtain P(A ∩ B) = P(A)P(B).
This is independence. Conversely, starting from the product equality, divide by
the positive number P(B) to recover the conditional equality. Both directions
are contained in the equivalence for division in the code.

Reading note. If P(B) = 0, use the product definition directly. The information
test has no conditional interpretation in that case.
-/

theorem unchanged (m : Law Ω) (A B : Finset Ω) (b : 0 < m.pr B) :
    m.indep A B ↔ m.given A B = m.pr A :=
  (div_eq_iff b.ne').symm

/-!
Theorem. Flipping one event. Independence of A and B implies independence of A
and B^(c).

Proof. Split A according to B. The part outside B is A ∩ B^(c). Subtract the
part inside B and substitute independence. P(A ∩ B^(c)) = P(A) − P(A)P(B) =
P(A)(1 − P(B)). The complement identity identifies the factor in parentheses as
P(B^(c)). This is precisely the required product formula. Even when B is
certain, the argument involves no division by the mass of its complement.

Reading note. A failure indicator can replace a success indicator in this
two-event independence calculation.
-/

theorem flipEvent (m : Law Ω) (A B : Finset Ω) (h : m.indep A B) :
    m.indep A (univ \ B) := by
  have e : A ∩ (univ \ B) = A \ B := by ext; simp
  unfold Law.indep at *
  rw [e, otherSide]
  linarith [pieces m A B]

/-!
Example. Two independent detectors. Independent detectors fire with
probabilities 2/5 and 3/4. Find the probability that at least one fires.

Proof. Write A and B for the firing events. Independence determines the overlap
as (2/5)(3/4) = 3/10. The union formula counts each detector’s probability and
removes one copy of this overlap. P(A ∪ B) = ((8 + 15 − 6)/20) = (17/20). The
two individual probabilities alone would have left the intersection unspecified.
Here the independence assumption is exactly the missing piece of information.

Reading note. The same union probability can arise from different pairs of
marginal rates. The union alone cannot identify independence.
-/

theorem independentRate (m : Law Ω) (A B : Finset Ω)
    (h : m.indep A B) (a : m.pr A = 2/5) (b : m.pr B = 3/4) :
    m.pr (A ∪ B) = 17/20 := by
  unfold Law.indep at h
  rw [a,b] at h
  linarith [inclusion m A B]

/-!
Exercise. Can an event ignore itself?. If A is independent of itself, prove that
its probability is zero or one.

Hint. Rewrite A ∩ A and move both sides to one side of the equation.

Solution. Put p = P(A). The intersection A ∩ A is just A, so independence reads
p = p². Subtracting p and factoring gives p(p − 1) = 0. A product of real
numbers can vanish only if at least one factor vanishes. The first possibility
gives p = 0. The second gives p − 1 = 0, hence p = 1. These exhaust the
alternatives.

Reading note. This reasoning distinguishes probability one from logical
certainty in a space that may contain outcomes of weight zero.
-/

theorem selfEvent (m : Law Ω) (A : Finset Ω) (h : m.indep A A) :
    m.pr A = 0 ∨ m.pr A = 1 := by
  unfold Law.indep at h
  rw [inter_self] at h
  have e : m.pr A * (m.pr A - 1) = 0 := by linarith
  exact (mul_eq_zero.mp e).imp_right sub_eq_zero.mp

/-!
Exercise. Disjoint events of positive mass. Prove that disjoint events of
strictly positive probability cannot be independent.

Hint. Compare two expressions for the probability of the intersection.

Solution. Suppose the events were independent. Their intersection probability
would equal the product of their individual probabilities. That product is
strictly positive because both factors are strictly positive. On the other hand,
disjointness makes the intersection empty, and its probability is zero. The
resulting equality of zero and a positive number is impossible. The assumption
of independence therefore fails.

Reading note. Both strict inequalities matter. If one probability vanishes, this
contradiction disappears.
-/

theorem exclusive (m : Law Ω) (A B : Finset Ω)
    (a : 0 < m.pr A) (b : 0 < m.pr B) (d : Disjoint A B) :
    ¬ m.indep A B := by
  intro h
  unfold Law.indep at h
  rw [disjoint_iff_inter_eq_empty.mp d, voidMass] at h
  exact (mul_pos a b).ne h

/-!
Workshop. A four-outcome trap. On four equally likely outcomes 0,1,2,3, set A =
\{0,1\}, B = \{0,2\} and C = \{0,3\}. Check all pairs and test mutual independence.

Hint. Compare the size of every pairwise intersection with that of the triple
intersection.

Solution. Each event has probability 2/4 = 1/2. All three pairwise intersections
equal \{0\}, of probability 1/4 = (1/2)². Thus every pair passes the product test.
The triple intersection is still \{0\}. Its probability 1/4 differs from (1/2)³ =
1/8. The three events fail the additional test for mutual independence.

Reading note. The four outcomes can encode two fair bits. Two individual bit
tests and a parity test can share information invisible to each pair.
-/

def four : Law (Fin 4) where
  w _ := 1/4
  pos _ := by norm_num
  total := by norm_num

theorem parityTrap :
    four.indep {0,1} {0,2} ∧ four.indep {0,1} {0,3} ∧
    four.indep {0,2} {0,3} ∧
    four.pr ({0,1} ∩ {0,2} ∩ {0,3}) ≠
    four.pr {0,1} * four.pr {0,2} * four.pr {0,3} := by
  have pair : ∀ A : Finset (Fin 4), four.pr A = A.card * (1/4:ℝ) :=
    fun A => by simp [Law.pr, four]
  unfold Law.indep
  simp only [pair]
  norm_num [show ({0,1} : Finset (Fin 4)).card = 2 by decide,
    show ({0,2} : Finset (Fin 4)).card = 2 by decide,
    show ({0,3} : Finset (Fin 4)).card = 2 by decide,
    show ({0,1} ∩ {0,2} : Finset (Fin 4)) = {0} by decide,
    show ({0,1} ∩ {0,3} : Finset (Fin 4)) = {0} by decide,
    show ({0,2} ∩ {0,3} : Finset (Fin 4)) = {0} by decide,
    show ({0} ∩ {0,3} : Finset (Fin 4)) = {0} by decide]
end

/-!
## 24. Sampling without replacement

An inspector opens three sealed cases from a shipment of ten. Four contain
fragile instruments. How likely is it that exactly one opened case contains such
an instrument? Imagine marking the selected cases on a photograph. Their order
of opening has disappeared, yet the photograph still answers the question.

In general let a items be marked and b unmarked, all individually
distinguishable. Choose an unordered sample of n ≤ a + b distinct items
uniformly. Thus every set of size n has probability 1/(((a + b)/n)). Write K for
the number of marks selected. Its law is called hypergeometric. Denote the
probability of K = k by H\_(a,b,n)(k).

The symbol ((m/j)) counts j-element subsets of an m-element set and equals zero
if j > m. There is one empty subset. These conventions let us keep impossible
cases in a sum without changing its value.

Scope. Uniform subsets, with distinct items and 0 ≤ n ≤ a + b.
-/

/-!
Lemma. Erasing order. For integers 0 ≤ k ≤ n, express the number of unordered
selections in factorials. Write n! = n(n − 1)⋯1, with 0! = 1. ((n/k)) =
(n!/(k!(n − k)!)).

Proof. Arrange all n items in a row. There are n choices for the first place, n
− 1 for the second and so on. The product gives n! rows. Record the set of items
occupying the first k places. Fix one possible record. Its members can occupy
those first places in exactly k! orders. Once that order is fixed, the unused
items fill the remaining positions in (n − k)! orders. Consequently every record
occurs k!(n − k)! times. Divide the total number of rows by this common
multiplicity.

Reading note. The same reasoning works at k = 0 and k = n. In each case one
block has exactly one possible ordering, the empty ordering.
-/

theorem sampleFactorial {n k : ℕ} (h : k ≤ n) :
    (n.choose k : ℝ) =
    (n.factorial : ℝ) / (k.factorial * ((n-k).factorial : ℝ)) :=
  Nat.cast_choose ℝ h

/-!
Lemma. Count the same sample twice. For all nonnegative integers a,b,n, show
that ∑\[k = 0 … n\] ((a/k))((b/(n − k))) = (((a + b)/n)).

Proof. Count the size-n subsets of a population split into two labelled groups.
Forgetting the groups immediately gives the right side. To count while
respecting the groups, decide how many members of the first group to take. For a
fixed k, any selection of k of its members can be paired with any selection of n
− k members of the second group. Taking the union maps each such pair to a
sample. Intersecting the sample with the two groups recovers that pair uniquely.
The product therefore counts each sample of that composition once. Summing over
the disjoint compositions proves the identity.

Reading note. Even if n > a + b, this counting identity holds. Both counts are
then zero. A sampling probability would require a positive denominator.
-/

lemma splitSelection (a b n : ℕ) :
    ∑ k ∈ range (n+1), a.choose k * b.choose (n-k) =
      (a+b).choose n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-!
Theorem. Locate the possible counts. Given a valid sample size n, the mass
H\_(a,b,n)(k) is positive precisely when k ≤ n, k ≤ a and n − k ≤ b, for k a
natural number.

Proof. If k > n, the count is impossible. Otherwise choose k marked and n − k
unmarked items. The two selections recover the sample uniquely. Uniformity gives
H\_(a,b,n)(k) = ((((a/k))((b/(n − k))))/((((a + b)/n)))). The denominator is
positive because a sample of size n exists. Both numerator factors are
nonnegative counts, and each is positive exactly when its group has enough
members. This gives both directions of the criterion.

Reading note. Lean subtracts natural numbers with a floor at zero. The explicit
test k ≤ n prevents an impossible count from being mistaken for a request for
zero unmarked items.
-/

def hgMass (a b n k : ℕ) : ℝ :=
  if k ≤ n then
    (a.choose k : ℝ) * b.choose (n-k) / (a+b).choose n
  else 0

theorem hgSupport {a b n k : ℕ} (hn : n ≤ a+b) :
    0 < hgMass a b n k ↔ k ≤ n ∧ k ≤ a ∧ n-k ≤ b := by
  have hd : 0 < ((a+b).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  by_cases hk : k ≤ n
  · rw [hgMass, ite_eq_left hk, lt_div_iff₀ hd, zero_mul]
    simp only [hk, true_and]
    norm_cast
    simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff, Nat.choose_ne_zero_iff]
  · simp [hgMass, hk]

/-!
Theorem. Account for every sample. For 0 ≤ n ≤ a + b, the hypergeometric masses
on 0,…,n sum to one.

Proof. There is a single sample space for all the values of k, so every fraction
has the same denominator. Factor it out of the sum. ∑\[k = 0 … n\] H\_(a,b,n)(k) =
((∑\[k = 0 … n\] ((a/k))((b/(n − k))))/((((a + b)/n)))). The numerator is exactly
the split count just proved. Replacing it by (((a + b)/n)) gives one because the
sample-size hypothesis makes this integer positive. Every summand is
nonnegative, being a count divided by that same positive integer.

Reading note. This also checks the empty sample. Its mass is concentrated at k =
0, even when the population itself is empty.
-/

theorem hgTotal {a b n : ℕ} (hn : n ≤ a+b) :
    ∑ k ∈ range (n+1), hgMass a b n k = 1 := by
  have den : 0 < ((a+b).choose n : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  calc
    _ = ∑ k ∈ range (n+1),
        (a.choose k : ℝ) * b.choose (n-k) / (a+b).choose n := by
      refine sum_congr rfl fun k hk => ?_
      rw [hgMass, ite_eq_left (mem_range_succ_iff.mp hk)]
    _ = 1 := by
      rw [← sum_div, div_eq_iff den.ne', one_mul]
      exact_mod_cast splitSelection a b n

/-!
Example. Three cases from a shipment. Four of ten cases contain fragile
instruments. An inspector selects three uniformly without replacement. Find the
probability of opening exactly one fragile case.

Proof. The population has a = 4 marked and b = 6 unmarked cases. The inspector
must select one from the marked group and two from the other group. There are
four choices for that single marked case. For each choice there are 6⋅5/2 = 15
pairs of unmarked cases. H\_(4,6,3)(1) = ((4⋅15)/(10⋅9⋅8/(3⋅2))) = (60/120) =
(1/2). The denominator counts all unordered triples. The numerator and
denominator thus use the same convention about order.

Reading note. Multiplying the numerator by three for the position of the fragile
case would mix ordered and unordered counts. The photograph in the opening
problem already forgot that position.
-/

theorem hgBatch : hgMass 4 6 3 1 = 1/2 := by
  norm_num [hgMass, Nat.choose]

/-!
Exercise. When no marks are found. A lot contains a marked items and b unmarked
items. Derive a single expression for the chance of finding no marks in n ≤ a +
b draws without replacement, allowing n > b.

Hint. A successful sample lies entirely within one of the two groups.

Solution. To avoid marks, choose all n items from the b unmarked ones. Among the
(((a + b)/n)) equally likely samples this gives H\_(a,b,n)(0) = ((((b/n)))/((((a
+ b)/n)))). In the full formula the missing factor is ((a/0)) = 1, since there
is just one way to select no marked items. For n > b the numerator vanishes
automatically. For n = 0 it agrees with the denominator.

Reading note. The algebraic simplification in Lean holds even for an impossible
sample size. Only valid sample sizes carry the stated probability
interpretation.
-/

theorem hgAllClear (a b n : ℕ) :
    hgMass a b n 0 = (b.choose n : ℝ) / (a+b).choose n := by
  simp [hgMass]

/-!
Exercise. Swap the labels. For 0 ≤ k ≤ n ≤ a + b, show that exchanging the names
of the groups gives H\_(a,b,n)(k) = H\_(b,a,n)(n − k).

Hint. Track the same physical sample after recolouring all the labels.

Solution. Every sample has size n. Thus exactly k marked objects in the original
labelling means exactly n − k in the reversed labelling, and conversely.
Changing the labels leaves the uniform distribution on subsets untouched.
Algebraically, on the right the chosen group sizes are n − k and n − (n − k) =
k. The numerator is therefore ((b/(n − k)))((a/k)). The two factors have simply
exchanged places. The total population is still a + b.

Reading note. This symmetry is useful when one group is much smaller. It can
turn a long lower-tail sum into a short calculation with the opposite colour and
a complement.
-/

theorem hgExchange {n k : ℕ} (a b : ℕ) (hk : k ≤ n) :
    hgMass a b n k = hgMass b a n (n-k) := by
  rw [hgMass, hgMass, ite_eq_left hk, ite_eq_left (Nat.sub_le n k),
    Nat.sub_sub_self hk, add_comm b a, mul_comm]

/-!
Workshop. How success changes the next draw. In a random ordering of a ≥ 1
marked and b > 0 unmarked items, the first item was marked. Compare the chance
of a mark on the next draw with the original first-draw chance.

Hint. Compare the two fractions by cross multiplication. Determine the sign of
each denominator first.

Solution. Given the first mark, the remaining population has a − 1 marks among a
+ b − 1 items. The next item is uniform among these remaining items. Compare (a
− 1)/(a + b − 1) with a/(a + b). The denominators are positive, and the
difference of the cross products is a(a + b − 1) − (a − 1)(a + b) = b > 0. The
conditional chance is strictly smaller. Lean proves the fraction comparison even
for real counts satisfying the same inequalities.

Reading note. The strictness uses the presence of unmarked items. It is the
removal of one mark that creates this dependence between consecutive draws.
-/

theorem hgDepletion {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) :
    (a-1)/(a+b-1) < a/(a+b) := by
  have h : 0 < a+b-1 := by linarith
  have g : 0 < a+b := by linarith
  rw [div_lt_div_iff₀ h g]
  linarith

/-!
## 25. Counting successes

A sensor sends one report in each of four time slots. Each report is
independently lost with probability 1/4. The positions of the losses matter to a
network engineer, but a repair crew only asks how many reports went missing. How
do we combine the probabilities of whole sequences into a distribution on
counts?

A Bernoulli trial returns 1 with probability p and 0 with probability 1 − p,
where 0 ≤ p ≤ 1. Call 1 a success, even when it records a loss. For n mutually
independent trials with the same p, let K be their sum. Its law is binomial.
Every string with k successes has probability pᵏ(1 − p)^(n − k) by independence.
Choosing their k positions specifies the entire string.

Write B\_(n,p)(k) = ((n/k))pᵏ(1 − p)^(n − k) for 0 ≤ k ≤ n, and set B\_(n,p)(k) =
0 for k > n. A factor with exponent zero equals one, including at a boundary
parameter. An empty set of required outcomes contributes no restriction.

Scope. Independent trials with a common p ∈ \[0,1\]. Counts include zero.
-/

/-!
Lemma. Recover a single trial. For one trial, verify the two masses B\_(1,p)(0) =
1 − p and B\_(1,p)(1) = p.

Proof. The event K = 0 requires the sole trial to fail. In the counting formula
its success positions form the empty set, so ((1/0)) = 1. The success factor has
exponent zero and the failure factor has exponent one. Multiplying gives 1 − p.
The event K = 1 requires the sole trial to succeed. Its set of success positions
is the full set and again there is exactly one choice. The factors now
contribute p and 1, respectively. These computations use only powers zero and
one and remain valid at both endpoints of the parameter interval.

Reading note. This check catches a common reversal. If p labels the probability
of loss, a count of zero records a successful delivery.
-/

def binMass (p : ℝ) (n k : ℕ) : ℝ :=
  p^k * (1-p)^(n-k) * n.choose k

lemma binSingle (p : ℝ) :
    binMass p 1 0 = 1-p ∧ binMass p 1 1 = p := by
  simp [binMass]

/-!
Theorem. Impossible counts have zero mass. Assume 0 ≤ p ≤ 1. For every pair of
natural numbers n,k, the mass B\_(n,p)(k) is nonnegative. It vanishes whenever k
> n.

Proof. Both p and 1 − p are nonnegative. Raising either to a natural power
preserves nonnegativity. The remaining factor is the number of k-element subsets
of an n-element set, also nonnegative. This proves the first assertion by
multiplication. If k > n, there is no such subset. The coefficient therefore
vanishes, and multiplying it by the other factors gives zero. Lean uses natural
subtraction for n − k, so in this case its value is zero. The vanishing
coefficient ensures that this convention introduces no spurious mass.

Reading note. The converse needs care. When p = 0, a positive success count is
impossible even if there are enough trials to accommodate it.
-/

theorem binValid {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n k : ℕ) :
    0 ≤ binMass p n k ∧ (n < k → binMass p n k = 0) := by
  constructor
  · have hq := sub_nonneg.mpr hu
    unfold binMass
    positivity
  · intro h
    simp [binMass, Nat.choose_eq_zero_of_lt h]

/-!
Theorem. The binomial sum. For every natural n and real p, the algebraic sum of
the binomial weights from 0 to n is one.

Proof. Expand the product of n identical factors p + (1 − p). A term is obtained
by choosing the first summand from some factors and the second from all others.
If exactly k factors supply the first summand, its value is pᵏ(1 − p)^(n − k).
There are ((n/k)) choices yielding this contribution. ∑\[k = 0 … n\] B\_(n,p)(k) =
(p + (1 − p))ⁿ = 1. The empty product also equals one. Lean reads the binomial
theorem backwards to collect the sum into a power.

Reading note. Normalization alone is insufficient to identify a probability law.
Allowing all real p in this identity makes it clear why nonnegativity required a
separate check.
-/

theorem binTotal (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binMass p n k = 1 := by
  unfold binMass
  rw [← add_pow, show p + (1-p) = 1 by ring, one_pow]

/-!
Example. Two missing reports. Four reports are independently lost with
probability 1/4 each. Compute the probability that exactly two reports are lost.

Proof. Label a loss by 1. A specific pattern, for example 1001, prescribes two
losses and two deliveries. Independence gives it probability (1/4)²(3/4)² =
9/256. There are ((4/2)) = 6 ways to place the two loss symbols. The patterns
are disjoint, so we add their probabilities. B\_(4,1/4)(2) = 6((1/4))²((3/4))² =
(27/128). The formula already includes losses in nonconsecutive time slots. No
extra case for separated losses is needed.

Reading note. A common network outage could introduce dependence. A measured
loss rate for each individual slot would then leave the joint pattern
probabilities undetermined.
-/

theorem binSensor : binMass (1/4) 4 2 = 27/128 := by
  norm_num [binMass, Nat.choose]

/-!
Exercise. Count the failures instead. Show that B\_(n,p)(k) = B\_(n,1 − p)(n − k)
whenever 0 ≤ k ≤ n.

Hint. Replace each success symbol by a failure symbol and each failure by a
success.

Solution. The same string records k successes and n − k failures. Exchanging the
labels changes the success probability to 1 − p. In the new expression the
previous success factor is recovered because 1 − (1 − p) = p and n − (n − k) =
k. B\_(n,1 − p)(n − k) = ((n/(n − k)))(1 − p)^(n − k)pᵏ. Taking complements of
subsets pairs each choice of n − k positions with exactly one choice of k
positions. Thus the coefficient is ((n/k)). Exchanging the order of the two
power factors proves the claim.

Reading note. At p = 1/2 this comparison takes place within a single
distribution. At other parameters it relates two differently labelled
experiments.
-/

theorem binReversal (p : ℝ) {k n : ℕ} (h : k ≤ n) :
    binMass p n k = binMass (1-p) n (n-k) := by
  rw [binMass, binMass, Nat.sub_sub_self h, Nat.choose_symm h,
    sub_sub_cancel, mul_comm (p^k)]

/-!
Lemma. Mark a distinguished success. For natural n,k prove the identity (k +
1)B\_(n + 1,p)(k + 1) = (n + 1)pB\_(n,p)(k).

Proof. For k > n both masses vanish. Otherwise count sets of k + 1 positions
equipped with one distinguished member. Choosing the set and then its special
member gives (k + 1)(((n + 1)/(k + 1))). Choosing that member first and taking
the remaining positions from the other n gives (n + 1)((n/k)). The two
constructions describe exactly the same marked sets. Multiply this equality by
p^(k + 1)(1 − p)^(n − k) and separate one factor of p on the right. This
produces the stated masses. The argument involves no division by p.

Reading note. Weighting a probability by its count makes a string appear once
for each way of marking one of its successes.
-/

theorem binShift (p : ℝ) (n k : ℕ) :
    ((k:ℝ)+1) * binMass p (n+1) (k+1) =
      ((n:ℝ)+1) * p * binMass p n k := by
  have h : ((n:ℝ)+1) * n.choose k =
      ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [binMass, binMass, Nat.add_sub_add_right, pow_succ]
  calc
    _ = ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) *
        (p^k * p * (1-p)^(n-k)) := by ring
    _ = _ := by rw [← h]; ring

/-!
Workshop. Predict a workload. A team handles one task per success. Show directly
from the mass function that the average workload in n trials is ∑\_(k =
0)ⁿkB\_(n,p)(k) = np.

Hint. Discard the zero-count term. For a positive count, mark one success and
apply the preceding lemma.

Solution. With zero trials the sum is zero. For n = m + 1 trials, write the
positive counts as j + 1, where 0 ≤ j ≤ m. The marked-count identity gives ∑\[j =
0 … m\] (j + 1)B\_(m + 1,p)(j + 1) = (m + 1)p∑\[j = 0 … m\] B\_(m,p)(j). The
remaining sum is one by normalization. Hence the average is (m + 1)p = np.

Reading note. The mean can be fractional even when every observed workload is an
integer. It is the probability-weighted average across possible workloads.
-/

theorem binFirstMoment (p : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), (k:ℝ) * binMass p n k = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero,
      Nat.cast_succ, zero_mul, add_zero, binShift]
    rw [← mul_sum, binTotal, mul_one]

/-!
Exercise. At least one success. Find the probability of at least one success in
n independent trials of common success probability p, including the case n = 0.

Hint. Which single count is missing from the event?

Solution. The counts 1,…,n exhaust the requested event. Separate them from the
zero term in the normalization identity. 1 = B\_(n,p)(0) + ∑\[j = 0 … n − 1\]
B\_(n,p)(j + 1). The first term is (1 − p)ⁿ since no success positions need to be
chosen. Subtracting gives 1 − (1 − p)ⁿ. With no trials the positive-count sum is
empty and the formula gives 1 − 1 = 0.

Reading note. For reliability calculations, read success as one backup device
working. The answer depends on the assumption that failures occur independently.
-/

theorem binAtLeastOne (p : ℝ) (n : ℕ) :
    ∑ k ∈ range n, binMass p n (k+1) = 1 - (1-p)^n := by
  have h := binTotal p n
  rw [sum_range_succ'] at h
  have hz : binMass p n 0 = (1-p)^n := by simp [binMass]
  rw [hz] at h
  linarith

/-!
## 26. Waiting for a first success

A call goes through with probability p on each attempt. A customer who has
already made three unsuccessful calls wants to know whether the next few
attempts now have better prospects. We need a distribution that keeps track of
an unbounded waiting time.

Assume independent attempts, all with the same 0 < p ≤ 1. Write q = 1 − p and
let K count the failures before the first success. The event K = k requires k
initial failures followed immediately by a success. This gives geometric masses
w\_(p)(k) = qᵏp for k = 0,1,…. The index of the successful attempt is K + 1.

We will prove these masses exhaust probability one. Before that proof, allow for
the possibility of never succeeding. Write S\_(p)(m) for the probability of at
least m initial failures, including such an infinite wait. The first m attempts
have all failed precisely when none of the counts 0,…,m − 1 occurred.

Scope. Count failures before success, with 0 < p ≤ 1.
-/

/-!
Lemma. Stop after a fixed budget. For m ≥ 0, compute the probability of getting
a success within the first m attempts. ∑\[k = 0 … m − 1\] w\_(p)(k) = 1 − (1 − p)ᵐ.

Proof. Since p = 1 − q, each mass equals qᵏ(1 − q) = qᵏ − q^(k + 1). On summing
consecutive differences, every intermediate power cancels. The initial term q⁰ =
1 survives at the left and −qᵐ survives at the right. If m = 0 there is nothing
to sum. The formula still gives zero. This argument proves a polynomial
identity, so Lean needs no restriction on the real parameter for the
calculation.

Reading note. The index k = m − 1 represents success on attempt m. Including k =
m would grant one extra attempt.
-/

def waitMass (p : ℝ) (k : ℕ) : ℝ := (1-p)^k * p

lemma waitPartial (p : ℝ) (m : ℕ) :
    ∑ k ∈ range m, waitMass p k = 1 - (1-p)^m := by
  unfold waitMass
  rw [← sum_mul]
  simpa only [sub_sub_cancel] using geom_sum_mul_neg (1-p) m

/-!
Theorem. Eventual success. For 0 < p ≤ 1, every w\_(p)(k) is nonnegative and ∑\_(k
= 0)^(∞)w\_(p)(k) = 1.

Proof. The bounds give 0 ≤ q < 1, hence qᵏp ≥ 0. If q = 0, all positive powers
vanish. Otherwise put c = 1/q − 1 > 0. Expanding (1 + c)ᵐ gives at least 1 + mc,
so 0 ≤ qᵐ ≤ 1/(1 + mc) tends to zero. The finite sum is 1 − qᵐ. Its limit is
therefore one. In Lean the geometric series has sum (1 − q)⁻¹. Multiplication by
p = 1 − q gives the same answer.

Reading note. The notation HasSum includes convergence. This matters at p = 0,
where every finite waiting time has zero mass and the formula for a probability
distribution fails.
-/

theorem waitTotal {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    (∀ k, 0 ≤ waitMass p k) ∧ HasSum (waitMass p) 1 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hu
  have hlt : 1-p < 1 := by linarith
  constructor
  · intro k
    unfold waitMass
    positivity
  · have h := (hasSum_geometric_of_lt_one hq hlt).mul_right p
    rw [sub_sub_cancel, inv_mul_cancel₀ hp.ne'] at h
    exact h

/-!
Theorem. Read the tail from the budget. For m a natural number, show that the
probability of at least m failures before success is S\_(p)(m) = qᵐ.

Proof. Exactly one of two events occurs. Either a success appears among the
first m attempts, or every one of those attempts fails. The former event is the
disjoint union of K = k for k = 0,…,m − 1. Subtracting its mass from one gives
S\_(p)(m) = 1 − ∑\[k = 0 … m − 1\] w\_(p)(k) = 1 − (1 − qᵐ) = qᵐ. For m = 0 the
condition places no restriction and S\_(p)(0) = 1. This is a useful check on the
direction and endpoint of the inequality.

Reading note. Here S\_(p)(m) denotes Pr(K ≥ m). Some authors use a strict
inequality in the definition of a survival function, shifting the exponent by
one.
-/

def geoTail (p : ℝ) (m : ℕ) : ℝ :=
  1 - ∑ k ∈ range m, waitMass p k

theorem waitSurvival (p : ℝ) (m : ℕ) :
    geoTail p m = (1-p)^m := by
  rw [geoTail, waitPartial, sub_sub_cancel]

/-!
Theorem. What past failures tell us. Let 0 < p < 1. Given m initial failures,
the probability of at least n additional consecutive failures equals the
original probability of n initial failures.

Proof. The event of surviving m + n attempts is contained in the event of
surviving m. Conditioning on the latter therefore divides the former probability
by S\_(p)(m). Since q > 0, this denominator is positive. ((S\_(p)(m +
n))/(S\_(p)(m))) = ((q^(m + n))/(qᵐ)) = ((qᵐqⁿ)/(qᵐ)) = qⁿ = S\_(p)(n). The strict
upper bound on p ensures that every conditioning event used here is possible.
The power cancellation itself only requires p < 1.

Reading note. This property concerns future waiting. The calls already placed
still count toward total cost.
-/

theorem waitForget {p : ℝ} (hu : p < 1) (m n : ℕ) :
    geoTail p (m+n) / geoTail p m = geoTail p n := by
  have h : 0 < (1-p)^m := pow_pos (sub_pos.mpr hu) m
  rw [waitSurvival, waitSurvival, waitSurvival, pow_add]
  exact mul_div_cancel_left₀ _ h.ne'

/-!
Example. A successful fourth call. Each call succeeds independently with
probability 1/5. What is the probability that the first successful call is the
fourth?

Proof. The variable counts failures. A first success on call four therefore
means K = 3. The calls must follow one particular pattern, three failures and
then one success. Each failure has probability 4/5, so the product is w\_(1/5)(3)
= ((4/5))³(1/5) = (64/625). The mass w\_(1/5)(4) would instead require four
unsuccessful calls before a successful fifth call. Writing the pattern down
removes any ambiguity about the index.

Reading note. Exactly one success in four calls is a different event. That event
permits the success to occur in any of four positions.
-/

theorem waitCall : waitMass (1/5) 3 = 64/625 := by
  norm_num [waitMass]

/-!
Exercise. Set a retry budget. For independent attempts with success probability
1/2, check whether six attempts or seven attempts bring the chance of no success
down to at most 1/100.

Hint. Compare exact fractions using the survival formula. Rounding near the
target can change the decision.

Solution. The chance of no success in m calls is S\_(1/2)(m) = 2⁻ᵐ. With a budget
of six this equals 1/64. With seven it equals 1/128. (1/64) > (1/100), (1/128) ≤
(1/100). Thus seven attempts meet the target while six still leave too much
risk. Lean checks both inequalities together using rational arithmetic over the
real numbers.

Reading note. The budget counts the initial attempt. A system that reports the
number of retries separately must reserve that first attempt as well.
-/

theorem waitDeadline :
    geoTail (1/2) 6 > 1/100 ∧ geoTail (1/2) 7 ≤ 1/100 := by
  norm_num [waitSurvival]

/-!
Exercise. Recognize the geometric tail. Suppose S is a real sequence with S(0) =
1 and S(i + j) = S(i)S(j) for all nonnegative integers i,j. Prove S(n) = S\_(1 −
S(1))(n), using the algebraic formula for the tail.

Hint. Specialize the functional equation to j = 1.

Solution. The formula for the tail on the right is \[1 − (1 − S(1))\]ⁿ = S(1)ⁿ. At
n = 0, this is one by the empty product convention, agreeing with the initial
value. Assume S(n) = S(1)ⁿ. Then S(n + 1) = S(n)S(1) = S(1)ⁿS(1) = S(1)^(n + 1).
Induction now gives the identity for every natural index.

Reading note. The equation alone permits S(1) = 1, giving a constant sequence.
To describe a finite geometric wait with total mass one, require 0 ≤ S(1) < 1.
-/

theorem waitCharacterize (S : ℕ → ℝ) (hz : S 0 = 1)
    (hm : ∀ i j, S (i+j) = S i * S j) (n : ℕ) :
    S n = geoTail (1 - S 1) n := by
  rw [waitSurvival, sub_sub_cancel]
  induction n with
  | zero => rw [pow_zero, hz]
  | succ n ih => rw [hm n 1, ih, pow_succ]

/-!
Workshop. How many failed calls should we expect?. Show that ∑\_(k ≥ 0)k w\_(p)(k)
= (1 − p)/p for 0 < p ≤ 1.

Hint. In a square array put q^(i + j) at position (i,j), starting at (0,0).
Count cells on each diagonal.

Solution. The sum over 0 ≤ i,j ≤ m is (∑\_(i = 0)ᵐqⁱ)², tending to 1/p². The
triangle i + j ≤ m contains the square of side ⌊m/2⌋ + 1 and lies inside the
larger square. Nonnegativity squeezes its sum to the same limit. Diagonal i + j
= d contributes (d + 1)q^(d). Multiplication of the limiting sum by pq gives ∑\[k
≥ 1\] kpqᵏ = pq/p² = q/p. The missing zero term contributes nothing. Lean applies
the corresponding weighted geometric series theorem.
-/

theorem waitMean {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) :
    HasSum (fun k : ℕ => (k:ℝ) * waitMass p k) ((1-p)/p) := by
  have hq : ‖1-p‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_right p
  rw [sub_sub_cancel] at h
  convert h using 1
  · funext k
    unfold waitMass
    ring
  · field_simp

/-!
## 27. Poisson counts

A scanner records the number of tiny flaws on each sheet. Counts are nonnegative
integers with no practical upper bound. How could we construct a model from a
single number r that will turn out to be the mean? An effective starting point
is to make the weight at k + 1 equal to the weight at k multiplied by r/(k + 1).

The resulting relative weights beginning at one are 1,r,r²/2!,r³/3!,…. To turn
them into probabilities use the exponential function, defined by eˣ = ∑\_(k ≥
0)xᵏ/k!. This series converges absolutely for every real x because beyond k >
2|x| the magnitudes decrease at least as fast as a geometric progression with
ratio 1/2.

The Poisson distribution of parameter r ≥ 0 assigns mass Pᵣ(k) = e^(−r)rᵏ/k! to
k. We check that the factor e^(−r) is correct, then ask what happens when two
scanners produce independent counts.

Scope. A Poisson parameter is nonnegative. Some series identities extend to all
reals.
-/

/-!
Lemma. Check the signs. For r ≥ 0 and every natural k, the Poisson weight Pᵣ(k)
is nonnegative.

Proof. First recall why the exponential is positive. Multiplying its two
absolutely convergent series and grouping by total degree gives eˣe^(y) = ∑\[n ≥
0\] ∑\[k = 0 … n\] ((xᵏy^(n − k))/(k!(n − k)!)) = ∑\[n ≥ 0\] (((x + y)ⁿ)/n!) = e^(x +
y). The inner equality is the binomial theorem divided by n!. Absolute
convergence allows the grouping since the corresponding product with |x|,|y| is
finite. Thus e^(−r)e^(r) = e⁰ = 1, and e^(r) is positive by its series for r ≥
0. Finally rᵏ is nonnegative and k! is positive. Multiplying their quotient by
the positive exponential proves the sign claim.

Reading note. When r = 0, the convention 0⁰ = 1 gives all the mass to the zero
count.
-/

def poisMass (r : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-r) * (r^k / k.factorial)

lemma poisSign {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ poisMass r k := by
  unfold poisMass
  positivity

/-!
Theorem. Normalize an infinite support. Prove that the series of Poisson weights
converges to one. The series identity holds even for real r of either sign.

Proof. The common factor e^(−r) is independent of the count. The other factors
are exactly the terms of the absolutely convergent exponential series. Multiply
each finite partial sum by this constant and take the limit. ∑\[k = 0 … ∞\] Pᵣ(k)
= e^(−r)∑\[k = 0 … ∞\] ((rᵏ)/k!) = e^(−r)e^(r) = e⁰ = 1. Here the penultimate step
uses the addition law of the exponential. The proof in Lean first establishes
convergence with the specified sum, then simplifies the sum by that addition
law.

Reading note. For a negative r the odd powers change sign. The identity still
holds algebraically, but such weights cannot serve as probabilities.
-/

theorem poisTotal (r : ℝ) : HasSum (poisMass r) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp r).mul_left
    (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero] at h
  exact h

/-!
Lemma. Move by one count. For every natural k, prove (k + 1)Pᵣ(k + 1) = rPᵣ(k).

Proof. Substitute the definition at index k + 1. Separate the last factor in the
factorial and one factor of the power. (k + 1)e^(−r)((r^(k + 1))/((k + 1)!)) =
(k + 1)e^(−r)((rᵏr)/((k + 1)k!)) = rPᵣ(k). The cancelled factor is a positive
integer because the index k starts at zero. No cancellation of r occurs, so the
recurrence remains true even at r = 0.

Reading note. Starting with Pᵣ(0) = e^(−r), the recurrence generates adjacent
entries without computing large factorials. When implementing it, a very small
starting value can still cause numerical underflow.
-/

lemma poisStep (r : ℝ) (k : ℕ) :
    ((k:ℝ)+1) * poisMass r (k+1) = r * poisMass r k := by
  simp only [poisMass, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have h : (0:ℝ) < k.factorial := by positivity
  field_simp

/-!
Lemma. Separate a fixed total. For 0 ≤ k ≤ n, establish the factorization
Pᵣ(k)P\_(s)(n − k) = ((e^(−(r + s)))/n!)((n/k))rᵏs^(n − k).

Proof. Insert the two masses. The exponential factors depend only on r and s and
multiply to e^(−(r + s)). The remaining denominator is k!(n − k)!. Multiply its
reciprocal by n!/n!, which equals one since the factorial is positive. (1/(k!(n
− k)!)) = (1/n!) (n!/(k!(n − k)!)) = (1/n!)((n/k)). Combining these factors
gives the desired expression. The hypothesis on k justifies the factorial
formula for the coefficient.

Reading note. This form is particularly useful when n stays fixed while k
varies. Only the binomial term and the two powers change from one split to the
next.
-/

theorem poisPair {k n : ℕ} (hk : k ≤ n) (r s : ℝ) :
    poisMass r k * poisMass s (n-k) =
      Real.exp (-(r+s)) / n.factorial *
      (r^k * s^(n-k) * n.choose k) := by
  rw [poisMass, poisMass, neg_add, Real.exp_add, Nat.cast_choose ℝ hk]
  have h : (0:ℝ) < n.factorial := by positivity
  field_simp

/-!
Theorem. Add independent Poisson counts. Two independent counts have masses Pᵣ
and P\_(s), with r,s ≥ 0. Prove the convolution identity giving their total count
mass P\_(r + s)(n).

Proof. If the first count is k, the second must be n − k. These cases are
disjoint, and the joint mass in each case is the product by independence. Factor
each product using the preceding lemma. ∑\[k = 0 … n\] Pᵣ(k)P\_(s)(n − k) =
((e^(−(r + s)))/n!)∑\[k = 0 … n\] ((n/k))rᵏs^(n − k). The last sum is (r + s)ⁿ by
the binomial theorem. Substituting it gives P\_(r + s)(n). Lean verifies the
entire convolution identity for the two mass functions.

Reading note. Independence enters when writing the joint mass as a product. The
algebra of that product needs no extra probability assumptions.
-/

theorem poisConvolution (r s : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), poisMass r k * poisMass s (n-k) =
      poisMass (r+s) n := by
  calc
    _ = ∑ k ∈ range (n+1), Real.exp (-(r+s)) / n.factorial *
        (r^k * s^(n-k) * n.choose k) :=
      sum_congr rfl fun k hk => poisPair (mem_range_succ_iff.mp hk) r s
    _ = _ := by
      rw [← mul_sum, ← add_pow, poisMass]
      ring

/-!
Example. Two flaws on a sheet. A scanner’s count on one sheet follows the
Poisson law of parameter three. Find the probability of exactly two recorded
flaws.

Proof. The input to the mass function is k = 2. Keep the parameter separate,
since it controls the entire distribution. Substitute r = 3 in the exponential
and in the power, then evaluate the factorial at the observed count. P₃(2) =
e⁻³((3²)/2!) = (9/2)e⁻³. The coefficient 9/2 exceeds one, but it multiplies the
normalizing factor. The final product is one nonnegative term in a sum equal to
one, so it is a valid probability.

Reading note. This question concerns one specified count. For at most two flaws
the zero and one terms would have to be included as well.
-/

theorem poisScanner : poisMass 3 2 = 9/2 * Real.exp (-3) := by
  norm_num [poisMass, Nat.factorial]
  ring

/-!
Exercise. Adjacent counts can tie. If the parameter is a positive integer m + 1,
prove that the counts m and m + 1 have equal mass.

Hint. In the adjacent-count identity choose the smaller of the two counts for
the index.

Solution. Put r = m + 1 and k = m into the recursion. It becomes (m + 1)P\_(m +
1)(m + 1) = (m + 1)P\_(m + 1)(m). Since m is a natural number, m + 1 is strictly
positive. Cancelling this factor gives the claim, including the first case m =
0.

Reading note. Equal masses at two specified positions are a local comparison. To
identify a most likely count in general one must also compare with other
positions.
-/

theorem poisTie (m : ℕ) :
    poisMass ((m:ℝ)+1) (m+1) = poisMass ((m:ℝ)+1) m := by
  have h : (m:ℝ)+1 ≠ 0 := by positivity
  exact mul_left_cancel₀ h (poisStep ((m:ℝ)+1) m)

/-!
Exercise. A device with space for one event. A buffer accepts one event in a
window and loses any further events. If the count is Poisson with parameter r ≥
0, compute the chance that the buffer loses at least one event.

Hint. Identify the counts for which no event is lost.

Solution. The buffer fits every arrival exactly when the count is zero or one.
These two events are disjoint. Since 0! = 1! = 1, their respective masses are
e^(−r) and re^(−r). Taking the complement yields 1 − (Pᵣ(0) + Pᵣ(1)) = 1 − (1 +
r)e^(−r). This formula remains valid at r = 0, when the empty interval has
probability one. In Lean, simplifying the two small factorials reduces the
calculation to a distributive identity.

Reading note. Losing at least one event is a yes-or-no outcome. The expected
number lost would instead weight larger counts by their excess over capacity.
-/

theorem poisExcess (r : ℝ) :
    1 - (poisMass r 0 + poisMass r 1) =
      1 - (1+r)*Real.exp (-r) := by
  simp [poisMass]
  ring

/-!
Workshop. Interpret the parameter. Prove that for a Poisson count of parameter
r, the mean ∑\_(k ≥ 0)kPᵣ(k) exists and equals r.

Hint. Omit the zero term, replace k by j + 1, and apply the one-step recursion
before passing to the limit.

Solution. The initial contribution is 0Pᵣ(0) = 0. For every finite cutoff m + 1,
the weighted terms from one up to that cutoff satisfy ∑\[j = 0 … m\] (j + 1)Pᵣ(j +
1) = r∑\[j = 0 … m\] Pᵣ(j). The sum on the right tends to one before
multiplication by r. Consequently the weighted sum converges to r. Restoring the
zero term leaves the limit unchanged.

Reading note. This proves convergence along with the numerical value. The
argument avoids any exchange of infinite sums or differentiation of an infinite
series.
-/

theorem poisMean (r : ℝ) :
    HasSum (fun k : ℕ => (k:ℝ) * poisMass r k) r := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
    Nat.cast_add, Nat.cast_one, poisStep]
  simpa only [mul_one] using (poisTotal r).mul_left r

/-!
## 28. Poisson processes

At a monitoring station, arrivals are timestamped, then grouped into intervals.
Yesterday the operator reported only a total count for four hours. How much can
we infer about the first hour? To answer we need a rule connecting counts on
different windows.

A homogeneous Poisson process of rate a ≥ 0 starts with count zero. The count on
an interval (s,s + t\] of length t ≥ 0 has mass C\_(a)(t,k) = P\_(at)(k), using the
Poisson law from the preceding chapter. Counts on any finite collection of
disjoint intervals are mutually independent. Counts add when adjacent intervals
are joined. The half-open convention assigns each boundary arrival to just one
interval.

We take these properties as model assumptions and work with the resulting mass
functions. Let B\_(n,p)(k) denote the binomial mass for k successes in n
independent trials of success probability p. It will describe both the locations
of events across two windows and a random selection of events within one window.

Scope. Specified increment laws, with no construction of the underlying process.
-/

/-!
Lemma. An empty window. For an interval of length t in a process of rate a,
prove C\_(a)(t,0) = e^(−at).

Proof. The parameter of the count law on the interval is the product of rate and
duration. Insert this parameter into the Poisson mass at zero. C\_(a)(t,0) =
e^(−at)(((at)⁰)/0!) = e^(−at). Both the zeroth power and the empty factorial
equal one. This remains true if a = 0 or t = 0, so either boundary gives a quiet
interval with probability one.

Reading note. A rate carries units of events per unit time. The duration must be
in the matching unit before using this formula. Changing hours to minutes in
just one factor changes the model.
-/

def clockMass (a t : ℝ) (k : ℕ) : ℝ := poisMass (a*t) k

lemma clockQuiet (a t : ℝ) :
    clockMass a t 0 = Real.exp (-(a*t)) := by
  simp [clockMass, poisMass]

/-!
Theorem. Join adjacent intervals. For durations u,v ≥ 0 and rate a ≥ 0, prove
that convolution of the two increment laws gives the count law for duration u +
v. ∑\[k = 0 … n\] C\_(a)(u,k)C\_(a)(v,n − k) = C\_(a)(u + v,n).

Proof. Exactly n arrivals across both windows means k arrivals in the first and
n − k in the second for one possible value of k. Independence of the increments
gives the product on the left for that split. The two Poisson parameters are au
and av. Their convolution has parameter au + av by the independent-sum formula.
Distributivity rewrites this as a(u + v), which defines the law on the right.

Reading note. The calculation checks consistency between fine and coarse time
windows. It says nothing about the independence of overlapping windows.
-/

theorem clockJoin (a u v : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), clockMass a u k * clockMass a v (n-k)
      = clockMass a (u+v) n := by
  unfold clockMass
  rw [mul_add, poisConvolution]

/-!
Theorem. Waiting after a quiet period. Given zero arrivals during the first u
units of time, show that the conditional probability of zero arrivals during the
next v is e^(−av).

Proof. Both quiet periods occur exactly when the entire interval of duration u +
v is quiet. The conditioning probability e^(−au) is strictly positive at every
finite u. Conditional probability therefore gives the ratio ((C\_(a)(u +
v,0))/(C\_(a)(u,0))) = ((e^(−au)e^(−av))/(e^(−au))) = e^(−av) = C\_(a)(v,0). The
middle factorization uses distributivity and the addition law of the
exponential. The cancellation explains why the elapsed duration drops out of the
result.

Reading note. For a positive rate this is the survival form of exponential
waiting. It parallels the geometric calculation, now with time measured
continuously.
-/

theorem clockNoMemory (a u v : ℝ) :
    clockMass a (u+v) 0 / clockMass a u 0 = clockMass a v 0 := by
  simp only [clockQuiet, mul_add, neg_add, Real.exp_add]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

/-!
Lemma. Factor a random split. For 0 ≤ k ≤ n, split a parameter r in proportions
p and 1 − p. Prove P\_(rp)(k)P\_(r(1 − p))(n − k) = Pᵣ(n)B\_(n,p)(k).

Proof. Use the fixed-total factorization for the two Poisson masses. Their
parameters sum to r, so the common factor is e^(−r)/n!. Separate the powers in
the remaining term. (rp)ᵏ\[r(1 − p)\]^(n − k) = rⁿpᵏ(1 − p)^(n − k). This uses k +
(n − k) = n. Multiplying rⁿ by the common factor gives Pᵣ(n). The binomial
coefficient left from the factorials completes B\_(n,p)(k).

Reading note. No division by a probability occurs here. The factorization
survives even when the proposed total has probability zero.
-/

theorem clockSplitPair (r p : ℝ) {k n : ℕ} (h : k ≤ n) :
    poisMass (r*p) k * poisMass (r*(1-p)) (n-k) =
      poisMass r n * binMass p n k := by
  rw [poisPair h, show r*p + r*(1-p) = r by ring,
    mul_pow, mul_pow, poisMass, binMass]
  have hr : r^k * r^(n-k) = r^n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  calc
    _ = Real.exp (-r) / n.factorial * (r^k * r^(n-k)) *
        (p^k * (1-p)^(n-k) * n.choose k) := by ring
    _ = _ := by rw [hr]; ring

/-!
Theorem. Given the total, where were the arrivals?. Assume a > 0, u,v ≥ 0, u + v
> 0. Given n arrivals over adjacent windows of lengths u,v, prove that the first
count has mass B\_(n,u/(u + v))(k) for 0 ≤ k ≤ n.

Proof. Write r = a(u + v) and p = u/(u + v). Then rp = au and r(1 − p) = av. The
joint event of first count k and total n requires second count n − k. By
independent increments its probability is P\_(rp)(k)P\_(r(1 − p))(n − k). The
split lemma turns this into Pᵣ(n)B\_(n,p)(k). As r > 0, the total mass Pᵣ(n) is
positive. Division by that mass gives the claim.

Reading note. The unknown rate cancels. Only the relative lengths of the windows
remain.
-/

theorem clockGivenTotal {a u v : ℝ} (ha : 0 < a) (_hu : 0 ≤ u)
    (_hv : 0 ≤ v) (ht : 0 < u+v) {k n : ℕ} (hk : k ≤ n) :
    clockMass a u k * clockMass a v (n-k) / clockMass a (u+v) n =
      binMass (u/(u+v)) n k := by
  have hd : 0 < clockMass a (u+v) n := by
    unfold clockMass poisMass
    positivity
  rw [div_eq_iff hd.ne', mul_comm (binMass _ _ _)]
  have he := clockSplitPair (a*(u+v)) (u/(u+v)) hk
  have h₁ : a*(u+v)*(u/(u+v)) = a*u := by field_simp
  have h₂ : a*(u+v)*(1-u/(u+v)) = a*v := by field_simp; ring
  rw [h₁, h₂] at he
  exact he

/-!
Example. The first hour of four. A station records arrivals at rate two per hour
under the homogeneous Poisson model. Given three arrivals during four hours,
compute the probability that precisely one came during the first hour.

Proof. The first window has length one and the second has length three. A first
count of one together with the total of three forces a second count of two. Use
the conditional law with p = 1/(1 + 3). ((C₂(1,1)C₂(3,2))/(C₂(4,3))) =
B\_(3,1/4)(1) = 3⋅(1/4)((3/4))² = (27/64). The coefficient three counts the ways
to assign one of the three arrivals to the shorter interval under that binomial
law.

Reading note. The denominator is essential. The numerator alone gives the
probability of both specified counts before we learn the total.
-/

theorem clockQuarter :
    clockMass 2 1 1 * clockMass 2 3 2 / clockMass 2 (1+3) 3 =
      27/64 := by
  rw [clockGivenTotal (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by decide : 1 ≤ 3)]
  norm_num [binMass, Nat.choose]

/-!
Exercise. Combine two arrival streams. Two independent Poisson streams of rates
a and b are observed for duration t. Find the mass at n for the combined count.

Hint. Use the same observation time in both parameters.

Solution. The combined count is the sum of the two counts. For each split k,n −
k, independence across streams gives the product C\_(a)(t,k)C\_(b)(t,n − k).
Summing these disjoint cases and using the Poisson convolution formula yields
∑\[k = 0 … n\] C\_(a)(t,k)C\_(b)(t,n − k) = P\_(at + bt)(n) = C\_(a + b)(t,n). The
last equality uses at + bt = (a + b)t.

Reading note. This calculation identifies the distribution of the combined count
in a single window. The full process definition also requires independence
across disjoint windows.
-/

theorem clockSuperpose (a b t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), clockMass a t k * clockMass b t (n-k)
      = clockMass (a+b) t n := by
  unfold clockMass
  rw [add_mul, poisConvolution]

/-!
Exercise. Compare two quiet probabilities. For a fixed t > 0, prove C\_(a)(t,0) <
C\_(b)(t,0) if and only if a > b.

Hint. Use strict monotonicity of the exponential and keep track of the negative
sign.

Solution. Replace each quiet probability by the exponential of the corresponding
negative parameter. Since the exponential is strictly increasing, e^(−at) <
e^(−bt) is equivalent to −at < −bt. Multiplication by −1 reverses this
inequality, giving at > bt. The common duration is strictly positive, so
dividing through by t preserves the direction and gives a > b. All
transformations were equivalences, proving the converse at the same time.

Reading note. A zero-length monitoring window is uninformative. Every rate gives
quiet probability one in that case, so the strict comparison would fail.
-/

theorem clockRateBound {a b t : ℝ} (ht : 0 < t) :
    clockMass a t 0 < clockMass b t 0 ↔ b < a := by
  rw [clockQuiet, clockQuiet, Real.exp_lt_exp, neg_lt_neg_iff,
    mul_lt_mul_iff_left₀ ht]

/-!
Workshop. Keep a random fraction of events. In a window with Poisson parameter r
≥ 0, independently keep each arrival with probability p ∈ \[0,1\]. Given the
count, the decisions are independent Bernoulli trials. Prove the retained count
has mass P\_(rp)(i).

Hint. Fix i and sum over the possible numbers j discarded.

Solution. For i retained and j discarded, the original total must be i + j. The
joint mass is therefore Pᵣ(i + j)B\_(i + j,p)(i). Apply the split lemma to
rewrite it as P\_(rp)(i)P\_(r(1 − p))(j). The first factor stays fixed while the
second sums to one over j ≥ 0. This gives the retained mass and proves that the
marginal series converges.

Reading note. The argument includes p = 0 and p = 1 because it never conditions
on a particular retention outcome.
-/

theorem clockThinning (r p : ℝ) (i : ℕ) :
    HasSum (fun j => poisMass r (i+j) * binMass p (i+j) i)
      (poisMass (r*p) i) := by
  have h := (poisTotal (r*(1-p))).mul_left (poisMass (r*p) i)
  rw [mul_one] at h
  convert h using 1
  funext j
  have hs := clockSplitPair r p (Nat.le_add_right i j)
  rw [Nat.add_sub_cancel_left] at hs
  exact hs.symm

/-!
## 29. Payoffs and expected values

A machine charges a fee or pays a reward after observing the outcome of an
experiment. A random variable is a function X that assigns a value to each
outcome. The function itself is fixed. Uncertainty enters through the outcome
that will be selected.

For a real payoff on our finite space, the expectation or mean is E\[X\] =
∑ᵢwᵢX(i). Values may be negative. A different description groups the outcomes
that give the same reading t. Their combined weight p\_(X)(t) = P(X = t) is the
probability mass function of X.

We will show that both descriptions give the same answer for a transformed
payoff g(X). Sometimes a more useful description cuts a complicated reward into
many simple ones. This is especially effective when counting how many events
occur.

Scope. Finite sums over outcomes or values. Expectations may include losses.
-/

/-!
Lemma. A fixed payment. A payment of c on every outcome has mean c, for any real
c.

Proof. Substitute the fixed value into the weighted sum. Every term contains the
same factor c. Moving this factor outside gives E\[c\] = ∑\[i\] wᵢc = (∑\[i\] wᵢ)c =
1⋅c = c. The normalization of the weights is what keeps a fixed payment
unchanged. The proof does not compare the payment with zero, so a fixed loss
works equally well.

Reading note. This is a useful test of a proposed averaging rule. If a constant
changes under averaging, first check whether the weights actually sum to one.
-/

def Law.avg (m : Law Ω) (X : Ω → ℝ) := ∑ i, m.w i * X i

lemma avgConst (m : Law Ω) (c : ℝ) : m.avg (fun _ => c) = c := by
  rw [Law.avg, ← sum_mul, m.total, one_mul]

/-!
Theorem. Combining rewards. For any two real payoffs on the same finite space,
E\[X + Y\] = E\[X\] + E\[Y\].

Proof. On outcome i, the combined reward is X(i) + Y(i). Multiply it by wᵢ and
distribute. Each resulting piece has the same weight that the corresponding
variable would have received separately. ∑\[i\] wᵢ(X(i) + Y(i)) = ∑\[i\] wᵢX(i) +
∑\[i\] wᵢY(i). Finite sums allow this rearrangement without any convergence
argument. Both sides use the same outcomes and their original weights. This
proves additivity even for payoffs that move together.

Reading note. Independence is unnecessary. The distinction between adding
payoffs and multiplying payoffs will matter when studying covariance.
-/

theorem avgAdd (m : Law Ω) (X Y : Ω → ℝ) :
    m.avg (fun i => X i + Y i) = m.avg X + m.avg Y := by
  simp [Law.avg, mul_add, sum_add_distrib]

/-!
Theorem. Changing the unit. If c is any fixed real number, then E\[cX\] = cE\[X\].

Proof. The left side assigns the term wᵢ(cX(i)) to outcome i. Reorder the two
real factors wᵢ and c so that this becomes c(wᵢX(i)). This is exactly the term
obtained when multiplying the entire original sum by c. Summing these termwise
equalities proves the result. Negative c reverses the sign of a payoff, but the
equality uses only distributivity and commutativity and so survives the sign
change.

Reading note. Unlike shifting a payment by a fee, changing its unit multiplies
every value by the same conversion factor.
-/

theorem avgScale (m : Law Ω) (c : ℝ) (X : Ω → ℝ) :
    m.avg (fun i => c * X i) = c * m.avg X := by
  unfold Law.avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-!
Theorem. Grouping by the observed value. For a finite-valued X with value set T
and any g:T → ℝ, show that E\[g(X)\] = ∑\[t ∈ T\] p\_(X)(t)g(t).

Proof. Expand p\_(X)(t) on the right as a sum over all outcomes satisfying X(i) =
t. Distribute g(t) inside. For a fixed i, the only inner contribution that
survives across the different t is wᵢg(X(i)). Interchanging the two finite
summations therefore leaves exactly the defining sum for the left side. Values
that X never attains contribute zero.

Reading note. This identity is often called LOTUS. It lets us compute a
transformed mean without deriving the distribution of the transformed variable.
-/

def Law.pmf {T : Type} [DecidableEq T] (m : Law Ω)
    (X : Ω → T) (t : T) := m.pr (univ.filter fun i => X i = t)

theorem regroup {T : Type} [Fintype T] [DecidableEq T]
    (m : Law Ω) (X : Ω → T) (g : T → ℝ) :
    m.avg (fun i => g (X i)) = ∑ t, m.pmf X t * g t := by
  simp only [Law.avg, Law.pmf, Law.pr, sum_mul, sum_filter]
  rw [sum_comm (s := (univ : Finset T))]
  simp

/-!
Example. A contract with a downside. A contract pays 8 with probability 2/5 and
loses 2 otherwise. Find its expected net payment.

Proof. The probability of the loss is the remaining 3/5. Use the gain as the
value at true and the loss as the value at false. Their two weighted
contributions are 16/5 and −6/5. E\[X\] = (2/5)⋅8 + (3/5)⋅(−2) = 2. The answer is
a weighted balance of the two possible payments. Neither of the actual payments
equals that balance.

Reading note. Write losses with their sign before taking an expectation.
Replacing the loss by its magnitude would answer a different question about the
size of the transaction.
-/

theorem twoFees : (coin (2/5) (by norm_num) (by norm_num)).avg
    (fun b => if b then 8 else -2) = 2 := by
  norm_num [Law.avg, coin]

/-!
Exercise. Does grouping lose mass?. For a variable X taking values in a finite
set T, prove ∑\_(t ∈ T)p\_(X)(t) = 1.

Hint. In the grouping formula choose a reward that ignores the observed value.

Solution. Let g be constantly one on T. Then g(X(i)) = 1 for every outcome, and
the expectation of the constant payment is one. On the other side of the
grouping formula, each term becomes p\_(X)(t)⋅1 = p\_(X)(t). Equating the two
descriptions proves normalization. Several original outcomes may yield the same
observed value. All of their mass is carried into that one term, which explains
why grouping creates no loss.

Reading note. This is the basic construction of the law of a random variable
from the law on outcomes.
-/

theorem pmfTotal {T : Type} [Fintype T] [DecidableEq T]
    (m : Law Ω) (X : Ω → T) : ∑ t, m.pmf X t = 1 := by
  simpa [avgConst] using (regroup m X (fun _ => 1)).symm

/-!
Exercise. A probability as a payment. The indicator 1\_(A) is one on A and zero
elsewhere. Prove E\[1\_(A)\] = P(A).

Hint. Separate the terms of the defining sum by membership in A.

Solution. If i∉A, its summand is wᵢ⋅0 = 0 and can be dropped. For i ∈ A the
summand is wᵢ⋅1 = wᵢ. Thus the remaining contributions add up to E\[1\_(A)\] = ∑\[i
∈ A\] wᵢ = P(A). No division is involved. Both the empty event and the entire
space are covered by the same calculation.

Reading note. An indicator lets us translate a question about events into an
algebraic question about random variables.
-/

theorem indicatorAvg [DecidableEq Ω] (m : Law Ω) (A : Finset Ω) :
    m.avg (fun i => if i ∈ A then 1 else 0) = m.pr A := by
  simp [Law.avg, Law.pr]

/-!
Workshop. Counting overlapping successes. A finite family of checks has success
events Aⱼ. Prove that the expected number of checks passed equals the sum of
their individual success probabilities, even when some checks coincide.

Hint. Count the successes on a single outcome before taking an average.

Solution. On outcome i, each successful check contributes one to N(i) =
∑ⱼ1\_(Aⱼ)(i). Take the weighted average and interchange the two finite sums. E\[N\]
= ∑\[j\] ∑\[i\] wᵢ1\_(Aⱼ)(i) = ∑\[j\] P(Aⱼ). The indicator identity gives the last
equality. The outer sum runs over the checks, so even two checks with the same
success event contribute separately when they both pass.

Reading note. A union answers whether any check passes. The sum of indicators
records how many pass, which is why overlap is welcome here.
-/

theorem countAvg {T : Type} [Fintype T] [DecidableEq Ω]
    (m : Law Ω) (A : T → Finset Ω) :
    m.avg (fun i => ∑ j, if i ∈ A j then 1 else 0) =
      ∑ j, m.pr (A j) := by
  simp_rw [← indicatorAvg m, Law.avg, mul_sum]
  rw [sum_comm]

/-!
## 30. The cost of prediction

A contract with average payment two may still produce a large loss on a
particular trial. We need a way to describe the scale of the fluctuations.
Simply averaging signed deviations can hide large positive and negative errors
through cancellation.

For a finite real random variable X let μ = E\[X\]. Its variance is V(X) = E\[(X −
μ)²\]. This is the average squared error of the constant prediction μ. The second
raw moment is E\[X²\]. The standard deviation is the nonnegative square root of
the variance.

We will obtain one formula for the error at every possible prediction c. It will
supply an efficient computation of variance and tell us why the mean is an
especially useful prediction when squared errors are costly.

Scope. Finite real payoffs. Variance uses the probability weights of the law.
-/

/-!
Lemma. Squared errors cannot cancel. For every finite real random variable X,
V(X) ≥ 0.

Proof. For outcome i, subtracting the mean may give a negative number. Squaring
it yields a nonnegative real number whatever the sign. Multiplying by the
nonnegative weight wᵢ preserves that property. V(X) = ∑\[i\] wᵢ(X(i) − E\[X\])² ≥ 0.
The sum of finitely many nonnegative terms is nonnegative. The proof still
applies if a weight vanishes or a prediction happens to be exact.

Reading note. This gives the sign condition needed to regard the positive square
root, or zero in the degenerate case, as a measure of spread.
-/

def Law.variance (m : Law Ω) (X : Ω → ℝ) :=
  m.avg (fun i => (X i - m.avg X)^2)

lemma spreadPos (m : Law Ω) (X : Ω → ℝ) : 0 ≤ m.variance X :=
  sum_nonneg fun i _ => mul_nonneg (m.pos i) (sq_nonneg _)

/-!
Lemma. Subtracting a forecast. Any two real variables satisfy E\[X − Y\] = E\[X\] −
E\[Y\].

Proof. In the weighted sum for X − Y, distribute the weight over the
subtraction. The contribution at i is wᵢX(i) − wᵢY(i). Collecting the first
terms across all outcomes gives E\[X\]. Collecting the second terms gives E\[Y\],
with the minus sign retained. Since both sums are finite, subtracting after
summation and summing the differences produce the same result. Neither forecast
needs to be constant for this identity.

Reading note. In particular the forecast can be based on an observation, a
possibility we will use for grouped data.
-/

theorem avgSub (m : Law Ω) (X Y : Ω → ℝ) :
    m.avg (fun i => X i - Y i) = m.avg X - m.avg Y := by
  simp [Law.avg, mul_sub, sum_sub_distrib]

/-!
Theorem. Error around an arbitrary center. Compute the mean squared error for
any fixed real prediction c. E\[(X − c)²\] = E\[X²\] − 2cE\[X\] + c².

Proof. First work with a single value x and expand (x − c)² = x² − 2cx + c².
Substitute X(i) for x. This gives equality of the two functions on the outcome
space, before taking any averages. Now use additivity and subtraction to average
the three terms separately. The coefficient 2c comes outside the expectation and
the constant c² remains unchanged. This proves the formula.

Reading note. Keeping the center arbitrary lets one calculation handle every
constant predictor.
-/

theorem shiftSquare (m : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    m.avg (fun i => (X i - c)^2) =
      m.avg (fun i => X i ^ 2) - 2*c*m.avg X + c^2 := by
  have e : (fun i => (X i - c)^2) =
      fun i => X i^2 - 2*c*X i + c^2 := by funext i; ring
  rw [e, avgAdd, avgSub, avgScale, avgConst]

/-!
Theorem. The computational variance formula. Prove V(X) = E\[X²\] − (E\[X\])².

Proof. Set c = μ = E\[X\] in the error formula. The left side becomes the variance
by definition. The last two terms on the right simplify to −2μμ + μ² = −μ². V(X)
= E\[X²\] − 2μ² + μ² = E\[X²\] − μ². The formal proof rewrites with the general
error calculation and then normalizes the polynomial. In exact arithmetic both
expressions agree without approximation.

Reading note. Keep track of which operation happens first. Squaring before
averaging and squaring after averaging play distinct roles.
-/

theorem secondMoment (m : Law Ω) (X : Ω → ℝ) :
    m.variance X = m.avg (fun i => X i ^ 2) - (m.avg X)^2 := by
  rw [Law.variance, shiftSquare]
  ring

/-!
Example. Revisiting the contract. A payment is 8 with probability 2/5 and −2
otherwise. Calculate its variance.

Proof. The weighted mean is (2/5)8 + (3/5)(−2) = 2. Subtract that value from the
two payments. Their deviations are 6 and −4, so the squared errors are 36 and
16. V(X) = (2/5)⋅36 + (3/5)⋅16 = (120/5) = 24. Each squared error uses the same
outcome weight as the original payment. This is a direct evaluation of the
definition, which is also the route followed below.

Reading note. The result is measured in squared payment units. Taking a square
root restores the original unit.
-/

theorem feeRisk : (coin (2/5) (by norm_num) (by norm_num)).variance
    (fun b => if b then 8 else -2) = 24 := by
  norm_num [Law.variance, Law.avg, coin]

/-!
Exercise. The risk of an indicator. If P(A) = p, prove that V(1\_(A)) = p(1 − p).

Hint. Which of the possible values of 1\_(A) change when squared?

Solution. Both possible values, zero and one, are fixed by squaring. Hence the
square of the indicator is the indicator itself. Its first and second raw
moments both equal P(A). Substitute these two moments into the computational
formula. The result is p − p² = p(1 − p). The code simplifies the two branches
of the conditional expression and then uses the indicator expectation twice.

Reading note. A binary outcome can only have a mean between zero and one. The
formula therefore has the required nonnegative sign.
-/

theorem eventRisk [DecidableEq Ω] (m : Law Ω) (A : Finset Ω) :
    m.variance (fun i => if i ∈ A then 1 else 0) =
      m.pr A * (1 - m.pr A) := by
  rw [secondMoment]
  simp only [ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
    indicatorAvg]
  ring

/-!
Exercise. Rescaling and shifting. Prove that for fixed real a,b, V(aX + b) =
a²V(X).

Hint. Compute the new mean before you square anything.

Solution. By linearity the transformed mean is aE\[X\] + b. On any outcome,
subtract this value from aX(i) + b. The offsets cancel, leaving a(X(i) − E\[X\]).
Squaring gives a²(X(i) − E\[X\])². Take expectations and pull out the constant a².
The remaining term is precisely V(X). The argument includes negative scales as
well as a zero scale.

Reading note. Changing the origin leaves the spread alone. Changing the unit
affects the numerical variance quadratically.
-/

theorem affineRisk (m : Law Ω) (X : Ω → ℝ) (a b : ℝ) :
    m.variance (fun i => a*X i + b) = a^2 * m.variance X := by
  unfold Law.variance
  rw [avgAdd, avgScale, avgConst, ← avgScale m (a^2)]
  congr 1
  funext i
  ring

/-!
Workshop. Choosing a constant forecast. A forecaster must announce a constant
before seeing the outcome. Prove that the mean achieves the smallest expected
squared error among such announcements.

Hint. Subtract the variance from the cost of predicting c and try to recognize a
square.

Solution. Write μ = E\[X\]. Subtract the computational expression for variance
from the error around an arbitrary center. The two second moments cancel. E\[(X −
c)²\] − V(X) = μ² − 2cμ + c² = (μ − c)². This quantity is nonnegative for every
real c. Predicting μ incurs exactly V(X) by definition, so no constant has
smaller cost. Lean uses the same nonnegative square to prove the inequality.

Reading note. The choice of loss function matters. The argument here relies
specifically on squaring the prediction error.
-/

theorem leastSquares (m : Law Ω) (X : Ω → ℝ) (c : ℝ) :
    m.variance X ≤ m.avg (fun i => (X i - c)^2) := by
  rw [secondMoment, shiftSquare]
  nlinarith [sq_nonneg (m.avg X - c)]

/-!
## 31. Joint laws and independence

Two sensors inspect the same parts. Each flags half the parts. Can we conclude
that a quarter of the parts trigger both? If the sensors respond to the same
defect, the overlap might be much larger. The two individual flag rates leave
out the pairing of the readings.

On a finite probability space let X take values in A and Y in B, both finite.
The joint mass p(x,y) = P(X = x,Y = y) fills a table with rows indexed by x and
columns by y. Its marginal laws are the distributions p\_(X) and p\_(Y) of the two
readings considered separately.

Call the readings independent if every cell satisfies p(x,y) = p\_(X)(x)p\_(Y)(y).
We will connect this condition to a different experiment. Choose a real score
for each reading, multiply the two scores, then take the mean. When does this
yield the product of the two separate means?

Scope. Two finite-valued variables on one finite probability space.
-/

/-!
Theorem. Average a score from the table. For any function f:A × B → ℝ, compute
the expected score f(X,Y) using the joint law. E\[f(X,Y)\] = ∑\[x ∈ A\] ∑\[y ∈ B\]
p(x,y)f(x,y).

Proof. Regard the ordered pair Z = (X,Y) as a single variable with values in the
product set. All outcomes giving Z = (x,y) contribute the same score f(x,y).
Their combined weight is precisely the joint mass p(x,y). Apply the grouping
formula to Z. Its sum runs over the pairs in A × B. Listing the first coordinate
and then all possibilities for the second visits every pair exactly once, giving
the double sum.

Reading note. Even a score on a cell of zero mass may be chosen freely.
Multiplication by its mass makes its contribution zero.
-/

section
variable {A B : Type} [DecidableEq A] [DecidableEq B]

def Law.jmass (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :=
  m.pmf (fun i => (X i, Y i)) (x, y)

theorem jointMean [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (f : A → B → ℝ) :
    m.avg (fun i => f (X i) (Y i)) =
      ∑ x, ∑ y, m.jmass X Y x y * f x y := by
  have h := regroup m (fun i => (X i, Y i)) (fun z => f z.1 z.2)
  rw [Fintype.sum_prod_type] at h
  exact h

/-!
Lemma. Testing one reading. For any possible reading x, the expected score for
paying one when X = x and zero otherwise is p\_(X)(x).

Proof. Write the payment on outcome i as 1\_(X(i) = x). Its contribution to the
mean is wᵢ if the reading matches x and zero otherwise. Summing and dropping the
zero terms yields E\[1\_(X = x)\] = ∑\[i:X(i) = x\] wᵢ = P(X = x) = p\_(X)(x). If the
reading never occurs, the restricted sum has no terms and the payment is always
zero. The formula still holds.

Reading note. We can apply the same test to a variable whose value is an ordered
pair. In that case the payment picks out a single cell of a joint distribution.
-/

theorem pointTest (m : Law Ω) (X : Ω → A) (x : A) :
    m.avg (fun i => if X i = x then 1 else 0) = m.pmf X x := by
  simp [Law.avg, Law.pmf, Law.pr, sum_filter]

/-!
Theorem. Recovering a row total. For every x ∈ A, the sum of the joint masses
along row x is p\_(X)(x).

Proof. Select the score f(u,v) = 1\_(u = x). Its mean is p\_(X)(x) by the
single-reading test because the second reading does not influence this payment.
Apply the double-sum formula to the same score and sum over u first. ∑\[v ∈ B\]
∑\[u ∈ A\] p(u,v)1\_(u = x) = ∑\[v ∈ B\] p(x,v). Indeed, within each column only the
entry in row x can contribute. Comparing the two evaluations of the same mean
proves the claim.

Reading note. Marginalizing over the second coordinate keeps the first
coordinate fixed. Conditioning on the second coordinate would require selecting
a column and normalizing it.
-/

theorem rowMarginal [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) :
    ∑ y, m.jmass X Y x y = m.pmf X x := by
  have h := jointMean m X Y (fun u _ => if u = x then 1 else 0)
  rw [sum_comm] at h
  simpa [pointTest] using h.symm

/-!
Exercise. Reading down a column. For each y ∈ B, prove that ∑\_(x ∈ A)p(x,y) =
p\_(Y)(y).

Hint. Find a score that pays one on the desired column, regardless of the row.

Solution. Choose f(u,v) = 1\_(v = y). The single-reading test gives expected
score p\_(Y)(y). In the table formula, fix a row u and sum across its columns.
∑\[v ∈ B\] p(u,v)1\_(v = y) = p(u,y). Summing these surviving entries over the rows
gives the total of column y. Since this computation uses the same score as the
single-reading test, that total equals p\_(Y)(y).

Reading note. The row and column formulas work for rectangular tables of any
finite dimensions. Their derivations use no factorization of the entries.
-/

theorem columnMarginal [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B) (y : B) :
    ∑ x, m.jmass X Y x y = m.pmf Y y := by
  have h := jointMean m X Y (fun _ v => if v = y then 1 else 0)
  simpa [pointTest] using h.symm

/-!
Example. Two sensors on one part. In the order 0,1 for both readings, the
sensors have joint mass table (3/8, 1/8 / 1/8, 3/8). Find the two individual
flag probabilities and the probability that both sensors flag a part.

Proof. The entries are nonnegative and their sum is (3 + 1 + 1 + 3)/8 = 1. The
first sensor flags a part in the second row, with total 1/8 + 3/8 = 1/2. The
second sensor flags it in the second column, also with total 1/8 + 3/8 = 1/2.
Both flags occur in exactly one cell, the lower right, whose probability is 3/8.
No other entry contributes to this intersection.

Reading note. In Lean, each outcome is a pair of booleans. The coordinate
projections return the two readings, with true representing a flag.
-/

def flagTable : Law (Bool × Bool) where
  w z := if z.1 = z.2 then 3/8 else 1/8
  pos z := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

theorem flagMasses :
    flagTable.pmf Prod.fst true = 1/2 ∧
    flagTable.pmf Prod.snd true = 1/2 ∧
    flagTable.jmass Prod.fst Prod.snd true true = 3/8 := by
  norm_num [Law.jmass, Law.pmf, Law.pr, flagTable, sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-!
Theorem. Products of independent scores. Suppose X and Y are independent. For
arbitrary real scores g on A and h on B, prove E\[g(X)h(Y)\] = E\[g(X)\]E\[h(Y)\].

Proof. Evaluate the joint score by the table formula. Independence replaces each
p(x,y) by p\_(X)(x)p\_(Y)(y). Regroup the factors in each summand to give ∑\[x\]
∑\[y\] (p\_(X)(x)g(x))(p\_(Y)(y)h(y)). For each x the first factor is constant in y.
The sum of the second factors is E\[h(Y)\], independent of x. Finally the
remaining sum over x is E\[g(X)\]. This proves the claimed product.

Reading note. The proof never divides by a marginal mass. Rows and columns of
total zero present no exception.
-/

def Law.indepVars (m : Law Ω) (X : Ω → A) (Y : Ω → B) : Prop :=
  ∀ x y, m.jmass X Y x y = m.pmf X x * m.pmf Y y

theorem jointFactor [Fintype A] [Fintype B]
    (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (hi : m.indepVars X Y) (g : A → ℝ) (h : B → ℝ) :
    m.avg (fun i => g (X i) * h (Y i)) =
      m.avg (fun i => g (X i)) * m.avg (fun i => h (Y i)) := by
  rw [jointMean m X Y (fun x y => g x * h y), regroup m X g, regroup m Y h]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [hi]
  ring

/-!
Exercise. Detecting dependence from one cell. For the sensor table with diagonal
entries 3/8 and off-diagonal entries 1/8, decide whether the two readings are
independent.

Hint. Independence makes a prediction for each cell. Test the cell where both
sensors report a flag.

Solution. If the readings were independent, the joint mass at (1,1) would be the
product of the two flag probabilities. The individual rates computed from the
table are both 1/2, so the predicted joint mass would be p\_(X)(1)p\_(Y)(1) =
(1/2)⋅(1/2) = (1/4). The actual joint mass is 3/8. Since 1/4 ≠ 3/8, the product
condition fails for this cell. The two readings are dependent.

Reading note. A single failed cell refutes independence. A single matching cell
does not establish the full condition for general tables.
-/

theorem flagDependence : ¬ flagTable.indepVars Prod.fst Prod.snd := by
  intro h
  obtain ⟨hx, hy, hxy⟩ := flagMasses
  have q := h true true
  rw [hxy, hx, hy] at q
  norm_num at q

/-!
Lemma. Testing a pair of readings. For any pair (x,y), prove E\[1\_(X = x)1\_(Y =
y)\] = p(x,y).

Proof. At each outcome there are two tests. If both succeed, the two indicators
multiply to one. If either fails, at least one factor is zero, so the product
vanishes. Thus their product is exactly the indicator of the paired reading
(X,Y) = (x,y). Apply the single-reading test to the variable (X,Y) taking values
in A × B. Its probability mass at (x,y) is p(x,y) by definition, proving the
result.

Reading note. This identity uses the numerical values of the indicators and
holds whether or not the two readings are independent. Replacing the mean of
their product by a product of means would require another argument.
-/

theorem cellTest (m : Law Ω) (X : Ω → A) (Y : Ω → B) (x : A) (y : B) :
    m.avg (fun i => (if X i = x then 1 else 0) *
      (if Y i = y then 1 else 0)) = m.jmass X Y x y := by
  rw [Law.jmass, ← pointTest]
  congr 1
  funext i
  by_cases hx : X i = x <;> by_cases hy : Y i = y <;> simp [hx, hy]

/-!
Theorem. A converse using all scores. Suppose E\[g(X)h(Y)\] = E\[g(X)\]E\[h(Y)\] for
every real score g on A and every real score h on B. Then X and Y are
independent.

Proof. Fix arbitrary x ∈ A and y ∈ B. Choose g(u) = 1\_(u = x) and h(v) = 1\_(v =
y). The paired test identifies the left side with p(x,y). The two single tests
identify the right side with p\_(X)(x)p\_(Y)(y). Thus p(x,y) = p\_(X)(x)p\_(Y)(y).
This holds for every pair because our hypothesis allowed us to choose new scores
for each pair. The definition of independence now applies.

Reading note. The universal quantifier is essential to this proof. Knowing that
one chosen product of scores has the desired mean would leave the other tests
unchecked.
-/

theorem testsIndep (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (ht : ∀ (g : A → ℝ) (h : B → ℝ),
      m.avg (fun i => g (X i) * h (Y i)) =
        m.avg (fun i => g (X i)) * m.avg (fun i => h (Y i))) :
    m.indepVars X Y := by
  intro x y
  have q := ht (fun u => if u = x then 1 else 0)
    (fun v => if v = y then 1 else 0)
  rwa [cellTest, pointTest, pointTest] at q

/-!
Workshop. Separate processing of measurements. Suppose X and Y are independent.
Each sensor replaces its own measurement by a code from a finite set. For any
deterministic coding rules u and v, show that u(X) and v(Y) are independent.

Hint. Apply the converse criterion. A score on a coded output also determines a
score on the original input.

Solution. Let g and h be arbitrary real scores on the new code sets. The
corresponding scores on the original readings are g∘u and h∘v. Product
factorization for the independent inputs gives E\[g(u(X))h(v(Y))\] =
E\[g(u(X))\]E\[h(v(Y))\]. This holds for all output scores, so the converse
criterion proves independence of the coded outputs. The proof allows many raw
values to share one code.

Reading note. The processing must be separate. If both devices report the same
nonconstant binary input, then the two resulting readings can agree perfectly.
-/

theorem indepReadouts [Fintype A] [Fintype B] {C D : Type}
    [DecidableEq C] [DecidableEq D] (m : Law Ω) (X : Ω → A) (Y : Ω → B)
    (hi : m.indepVars X Y) (u : A → C) (v : B → D) :
    m.indepVars (u ∘ X) (v ∘ Y) := by
  apply testsIndep
  intro g h
  exact jointFactor m X Y hi (g ∘ u) (h ∘ v)
end

/-!
## 32. Covariance and risk

Two projects may have the same individual risks and quite different effects on a
portfolio. If one tends to gain when the other loses, their total can be
steadier than either project would suggest. To see the effect algebraically we
need an average of products.

For real variables on a common finite probability space, define the covariance
by C(X,Y) = E\[XY\] − E\[X\]E\[Y\]. The product XY is taken outcome by outcome. The
variables are uncorrelated when their covariance is zero. Variance remains V(X)
= E\[(X − E\[X\])²\].

Our main calculation expands the square of a sum. The term involving both
payoffs determines exactly how the result departs from adding separate
variances. We will then turn this calculation around and ask how much of one
payoff to combine with another.

Scope. Finite real payoffs. Uncorrelatedness means zero covariance.
-/

/-!
Lemma. Pairing a variable with itself. Prove that C(X,X) = V(X).

Proof. Replacing both arguments in the definition by the same variable gives the
product X(i)X(i) on each outcome. This is X(i)². The product of means becomes
(E\[X\])². C(X,X) = E\[X²\] − (E\[X\])² = V(X). The last equality is the computational
variance formula. In Lean the two expressions become identical once we expand
the two squares as products.

Reading note. This is a useful check on any formula for covariance. Feeding it
identical arguments should recover a nonnegative variance.
-/

def Law.cov (m : Law Ω) (X Y : Ω → ℝ) :=
  m.avg (fun i => X i * Y i) - m.avg X * m.avg Y

lemma covSelf (m : Law Ω) (X : Ω → ℝ) :
    m.cov X X = m.variance X := by
  simp only [secondMoment, Law.cov, sq]

/-!
Lemma. Exchanging the two payoffs. For any two finite real variables, C(X,Y) =
C(Y,X).

Proof. The variables XY and YX agree on every outcome since multiplication of
real numbers commutes. Their averages therefore agree. The two products E\[X\]E\[Y\]
and E\[Y\]E\[X\] are also equal by the same algebraic rule. Subtracting these equal
quantities in the defining expression for covariance proves symmetry. There is
no assumption on the signs of the variables or their means.

Reading note. A covariance measures joint behavior. Its symmetry means it cannot
distinguish which variable, if either, should be treated as a cause.
-/

lemma covSwap (m : Law Ω) (X Y : Ω → ℝ) :
    m.cov X Y = m.cov Y X := by
  unfold Law.cov
  simp_rw [mul_comm (X _), mul_comm (m.avg X)]

/-!
Corollary. From independence to zero covariance. Let X and Y be independent
readings in finite sets A and B. For real scores g on A and h on B, prove that
C(g(X),h(Y)) = 0.

Proof. Expand the covariance. Its first term is the average of g(X)h(Y). By
independence the cell probability for a pair of readings is a product of the two
marginal probabilities. The joint factorization theorem therefore gives
E\[g(X)h(Y)\] = E\[g(X)\]E\[h(Y)\]. The expression on the right is exactly the second
term in the covariance. Subtracting it leaves zero, independently of the signs
or sizes of the two score functions.

Reading note. Independence supplies the product identity for every choice of
scores. A single covariance calculation tests just one choice.
-/

theorem indepScoreCov {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (m : Law Ω)
    (X : Ω → A) (Y : Ω → B) (hi : m.indepVars X Y)
    (g : A → ℝ) (h : B → ℝ) :
    m.cov (g ∘ X) (h ∘ Y) = 0 :=
  sub_eq_zero.mpr (jointFactor m X Y hi g h)

/-!
Theorem. Variance of a sum. For arbitrary X,Y on a common finite space, V(X + Y)
= V(X) + V(Y) + 2C(X,Y).

Proof. Write the variance as the difference between the second moment and the
square of the mean. Expanding the first expression gives E\[X²\] + E\[Y²\] + 2E\[XY\]
by linearity. The second gives (E\[X\])² + (E\[Y\])² + 2E\[X\]E\[Y\]. Subtract and
collect the two pairs involving just one variable. They give V(X) and V(Y). The
remaining difference is twice the covariance. This accounts for all terms of
both squares.

Reading note. Dropping the cross term is justified once its value is known to be
zero.
-/

theorem riskSum (m : Law Ω) (X Y : Ω → ℝ) :
    m.variance (fun i => X i + Y i) =
      m.variance X + m.variance Y + 2 * m.cov X Y := by
  have h : (fun i => (X i + Y i)^2) =
      fun i => X i^2 + Y i^2 + 2*(X i*Y i) := by funext i; ring
  rw [secondMoment, secondMoment, secondMoment, h, avgAdd,
    avgAdd, avgAdd, avgScale, Law.cov]
  ring

/-!
Example. Two copies of one signal. A measuring system sends the same reading X
twice. Find the variance of the sum of the two received values.

Proof. The two inputs to the sum are the same function of the outcome. The sum
formula therefore contains two copies of V(X) and the additional term 2C(X,X).
The self-covariance identity turns that last term into another two copies. V(X +
X) = V(X) + V(X) + 2V(X) = 4V(X). The equality holds even for a deterministic
reading. It also agrees with the scaling rule applied to the single reading
multiplied by two.

Reading note. Treating duplicates as fresh measurements can produce an
unjustified gain in apparent precision.
-/

theorem sameSignal (m : Law Ω) (X : Ω → ℝ) :
    m.variance (fun i => X i + X i) = 4 * m.variance X := by
  rw [riskSum, covSelf]
  ring

/-!
Exercise. Reading dependence from indicators. Show that C(1\_(A),1\_(B)) = P(A ∩
B) − P(A)P(B).

Hint. On which outcomes does the product of two indicators equal one?

Solution. When both events occur, the product of indicators is one. If either
fails, a factor vanishes. Hence 1\_(A)1\_(B) = 1\_(A ∩ B) pointwise. Taking
expectations gives the probability of the intersection. The two other averages
in the covariance formula reduce separately to P(A) and P(B). Insert these three
values to obtain the displayed expression. The formal proof checks the four
possible truth assignments to the event memberships.

Reading note. For indicators the difference appearing here is exactly the error
in the independence product formula.
-/

theorem eventCov [DecidableEq Ω] (m : Law Ω) (A B : Finset Ω) :
    m.cov (fun i => if i ∈ A then 1 else 0)
      (fun i => if i ∈ B then 1 else 0) =
      m.pr (A ∩ B) - m.pr A * m.pr B := by
  rw [Law.cov, indicatorAvg, indicatorAvg, ← indicatorAvg m (A ∩ B)]
  congr 2
  funext i
  by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp [a,b]

/-!
Exercise. Partial cancellation. Two payoffs have variances 9 and 4, with
covariance −3. What is the variance of their sum?

Hint. The coefficient of the covariance comes from the two cross products in a
square.

Solution. Substitute the three values into the variance-of-a-sum identity. The
two individual variances total 13. The joint contribution is 2(−3) = −6, leaving
V(X + Y) = 9 + 4 + 2(−3) = 7. The negative sign reduces the variance below the
sum of the separate variances. Taking the absolute value of the covariance would
reverse this conclusion.

Reading note. Variances are nonnegative, whereas a covariance can have either
sign. Keep the signs visible when combining payoffs.
-/

theorem cancelRisk (m : Law Ω) (X Y : Ω → ℝ)
    (a : m.variance X = 9) (b : m.variance Y = 4)
    (c : m.cov X Y = -3) :
    m.variance (fun i => X i + Y i) = 7 := by
  rw [riskSum, a, b, c]
  norm_num

/-!
Theorem. A variable position size. Express the variance of aX + Y as a
polynomial in the real position size a. V(aX + Y) = a²V(X) + 2aC(X,Y) + V(Y).

Proof. Use the sum formula with aX as its first argument. The affine scaling
result gives V(aX) = a²V(X). For the cross term, associativity and linearity
give C(aX,Y) = aE\[XY\] − aE\[X\]E\[Y\] = aC(X,Y). Substitution into the sum formula
produces the claimed polynomial. Its leading coefficient is nonnegative because
it is a variance.

Reading note. The two effects of changing a position size are different. Its own
variance scales quadratically and the cross term scales linearly.
-/

theorem portfolio (m : Law Ω) (X Y : Ω → ℝ) (a : ℝ) :
    m.variance (fun i => a*X i + Y i) =
    a^2 * m.variance X + m.variance Y + 2*a*m.cov X Y := by
  have h := affineRisk m X a 0
  simp only [add_zero] at h
  have e : m.cov (fun i => a*X i) Y = a * m.cov X Y := by
    simp only [Law.cov, mul_assoc, avgScale, mul_sub]
  rw [riskSum, h, e]
  ring

/-!
Theorem. How large can covariance be?. Let V(X) > 0. Prove C(X,Y)² ≤ V(X)V(Y).

Hint. Use nonnegativity of variance at the minimum of the risk polynomial.

Proof. Write c = C(X,Y) and v = V(X). The variance of aX + Y is nonnegative for
every real a. Choose a = −c/v, which is well defined because v is strictly
positive. 0 ≤ v(−c/v)² + 2(−c/v)c + V(Y) = V(Y) − c²/v. Multiplying through by v
preserves the inequality and gives the result. In the formal argument we first
reduce the polynomial to a single quotient and then clear the positive
denominator.

Reading note. When both variances are positive, the correlation coefficient is
C(X,Y)/√(V(X)V(Y)). The bound explains the scale in this definition.
-/

theorem covarianceBound (m : Law Ω) (X Y : Ω → ℝ)
    (v : 0 < m.variance X) :
    m.cov X Y ^ 2 ≤ m.variance X * m.variance Y := by
  have p := spreadPos m (fun i => -m.cov X Y / m.variance X * X i + Y i)
  rw [portfolio] at p
  field_simp at p
  nlinarith

/-!
Workshop. Choosing a hedge. Assume V(X) > 0. Show that choosing a\_(\*) =
−C(X,Y)/V(X) minimizes V(aX + Y) over all real a.

Hint. Compare an arbitrary position with the proposed one by subtraction. Clear
the positive variance.

Solution. Put v = V(X) and c = C(X,Y). The risk polynomial at a is va² + 2ca +
V(Y). At −c/v its value is V(Y) − c²/v. Their difference is va² + 2ca + c²/v =
(av + c)²/v ≥ 0. The numerator is a square and the denominator is positive. No
alternative real position has smaller variance. Lean clears the denominator
using exactly that sign condition.

Reading note. The optimization criterion is variance alone. Adding a target mean
or a restriction on allowed positions would change the problem.
-/

theorem optimalHedge (m : Law Ω) (X Y : Ω → ℝ)
    (v : 0 < m.variance X) (a : ℝ) :
    m.variance (fun i => -m.cov X Y / m.variance X * X i + Y i) ≤
    m.variance (fun i => a*X i + Y i) := by
  rw [portfolio, portfolio]
  field_simp
  nlinarith [sq_nonneg (a * m.variance X + m.cov X Y)]

/-!
## 33. Conditioning on a group

Suppose production alternates between two machines. A measurement inspected
without its machine label mixes two sources of variation. Pieces differ even on
the same machine, and the machines may be centered at different target values.

Choose a label t in a finite set T with law p. Within that label draw an outcome
i with law qₜ. The model assigns the pair mass pₜqₜ(i). Its marginal weight at i
is mᵢ = ∑ₜpₜqₜ(i). Write E\_(p), E\_(qₜ) and Eₘ for the corresponding weighted
means.

For a payoff X(i) the conditional mean is the function μₜ = E\_(qₜ)\[X\] of the
observed label. This construction specifies even the components of zero weight.
Those choices can affect the function there but disappear in averages over
labels.

Scope. Finite mixtures with specified within-group laws, including zero-weight
groups.
-/

/-!
Lemma. Accounting for all the mass. For any law p on the labels and family of
laws qₜ on the outcomes, the mixture weights sum to one.

Proof. Add the proposed weights over i. Because both sets are finite, sum first
by labels instead of by outcomes. The factor pₜ is constant over a given group.
∑\[i\] ∑\[t\] pₜqₜ(i) = ∑\[t\] pₜ∑\[i\] qₜ(i) = ∑\[t\] pₜ = 1. The first simplification
uses the normalization of every component. The last uses the normalization of
the mixing law. For the construction on the following page, each individual
summand is also nonnegative as a product of nonnegative weights.

Reading note. Take care to apply each normalization over its own index. The
component law sums to one over outcomes.
-/

variable {T : Type} [Fintype T]

lemma mixTotal (p : Law T) (q : T → Law Ω) :
    ∑ i, p.avg (fun t => (q t).w i) = 1 := by
  unfold Law.avg
  rw [sum_comm]
  simp_rw [← mul_sum, Law.total, mul_one]
  exact p.total

/-!
Theorem. Averaging in stages. The mixture is a probability law, and its mean is
the mean of the conditional means. Eₘ\[X\] = E\_(p)\[t↦E\_(qₜ)\[X\]\].

Proof. Every mixture weight is a finite sum of nonnegative products. The
previous lemma supplies normalization. Now expand the mixture average of X. Each
contribution is pₜqₜ(i)X(i). Sum over i first for a fixed t. ∑\[i\] ∑\[t\]
pₜqₜ(i)X(i) = ∑\[t\] pₜ(∑\[i\] qₜ(i)X(i)). The inner expression is μₜ. Averaging
these values with the label weights gives the asserted equality.

Reading note. A simple average of the group means would give each group equal
influence even when its share is small.
-/

def Law.mix (p : Law T) (q : T → Law Ω) : Law Ω where
  w i := p.avg (fun t => (q t).w i)
  pos i := sum_nonneg fun t _ => mul_nonneg (p.pos t) ((q t).pos i)
  total := mixTotal p q

theorem mixtureTower (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    (p.mix q).avg X = p.avg (fun t => (q t).avg X) := by
  simp only [Law.mix, Law.avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-!
Theorem. The two sources of variation. For the finite mixture and μₜ =
E\_(qₜ)\[X\], prove Vₘ(X) = E\_(p)\[t↦V\_(qₜ)(X)\] + V\_(p)(μ).

Proof. Expand the first term on the right. It becomes E\_(p)\[t↦E\_(qₜ)\[X²\]\] −
E\_(p)\[μ²\]. Expand the second as E\_(p)\[μ²\] − (E\_(p)\[μ\])². The terms involving
E\_(p)\[μ²\] cancel. Apply the tower property to X² and to X. The surviving
expression is Eₘ\[X²\] − (Eₘ\[X\])². By the computational formula this is the
variance of the original mixture.

Reading note. Within-group spread and variation of group means contribute
separately. Both contributions use the same mixing weights.
-/

theorem totalVariance (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    (p.mix q).variance X = p.avg (fun t => (q t).variance X) +
      p.variance (fun t => (q t).avg X) := by
  simp_rw [secondMoment]
  rw [mixtureTower, mixtureTower, avgSub]
  ring

/-!
Example. An invisible switch. A fair switch chooses a coin with probability of
success 3/4 or a coin with probability 1/4. Compute the mean of the success
indicator when the switch setting is hidden.

Proof. Conditional on a setting, the mean of the indicator equals the success
probability of its coin. The two settings have equal probability. By the tower
identity the requested mean is (1/2)⋅(3/4) + (1/2)⋅(1/4) = (1/2). The formal
definition assigns the higher rate to true and the lower rate to false. The
payoff itself is one on a success and zero on a failure.

Reading note. The observed success rate conceals the difference between the two
mechanisms. Conditional means retain that information.
-/

def switchLaw (b : Bool) : Law Bool :=
  if b then coin (3/4) (by norm_num) (by norm_num)
  else coin (1/4) (by norm_num) (by norm_num)

def fair : Law Bool := coin (1/2) (by norm_num) (by norm_num)

theorem switchMean :
    (fair.mix switchLaw).avg (fun i => if i then 1 else 0) = 1/2 := by
  rw [mixtureTower]
  norm_num [fair, switchLaw, coin, Law.avg]

/-!
Exercise. A ceiling on explained variance. Prove V\_(p)(μ) ≤ Vₘ(X).

Hint. What is the sign of each term in the average within-group variance?

Solution. The total variance identity writes the difference Vₘ(X) − V\_(p)(μ) as
the weighted sum of V\_(qₜ)(X) over t. Every component variance is nonnegative by
the squared-error argument. Every weight pₜ is nonnegative as well. Thus the
difference is a sum of nonnegative products and cannot be negative. Moving the
between-group term back to the other side gives the desired bound.

Reading note. Aggregating the data to their group means removes within-group
variability. Keep the original label weights in that comparison.
-/

theorem betweenBound (p : Law T) (q : T → Law Ω) (X : Ω → ℝ) :
    p.variance (fun t => (q t).avg X) ≤ (p.mix q).variance X := by
  rw [totalVariance]
  exact le_add_of_nonneg_left
    (sum_nonneg fun t _ => mul_nonneg (p.pos t) (spreadPos _ _))

/-!
Exercise. What the switch explains. In the fair-switch model, find the variance
across settings of the conditional mean of the success indicator.

Hint. Work with the two conditional success rates as the values of a new random
variable.

Solution. The new variable takes values 3/4 and 1/4, each with probability 1/2.
Its mean is 1/2. The two deviations are 1/4 and −1/4. Both squared deviations
are 1/16, so the weighted mean is (1/2)⋅(1/16) + (1/2)⋅(1/16) = (1/16). This
computation uses the distribution of the label. The actual success indicator
takes different values, zero and one.

Reading note. Identify the variable being squared before expanding any variance
in a conditional problem.
-/

theorem switchBetween :
    fair.variance (fun b =>
      (switchLaw b).avg (fun i => if i then 1 else 0)) = 1/16 := by
  norm_num [Law.variance, fair, switchLaw, coin, Law.avg]

/-!
Workshop. Predicting with a label. Given a label, a predictor announces g(t).
Show that the conditional mean minimizes the overall mean squared error over all
functions g on the labels.

Hint. Apply the constant-prediction theorem one group at a time.

Solution. Inside group t the prediction g(t) is a constant. The least-squares
inequality for the law qₜ gives V\_(qₜ)(X) ≤ E\_(qₜ)\[(X − g(t))²\]. Multiply by pₜ
≥ 0 and sum over all labels. The right side becomes the overall prediction
error. Choosing g(t) = μₜ attains the left side in each group by the definition
of variance. Thus the bound describes the cost of the proposed predictor.

Reading note. Any change to a prediction on a label of probability zero leaves
the overall objective unchanged.
-/

theorem groupPrediction (p : Law T) (q : T → Law Ω)
    (X : Ω → ℝ) (g : T → ℝ) :
    p.avg (fun t => (q t).variance X) ≤
    p.avg (fun t => (q t).avg (fun i => (X i - g t)^2)) :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (leastSquares (q t) X (g t)) (p.pos t)

/-!
## 34. Moment generating functions

Consider a fair game that pays one unit on heads and loses one unit on tails.
Its mean is zero, just like a game that always pays zero. A curve can reveal a
distinction missed by a single average. At a positive setting t the curve gives
large positive outcomes more weight, and at a negative setting it emphasizes
large negative outcomes.

For a real random variable X, its moment generating function is M\_(X)(t) =
E\[e^(tX)\] wherever this expectation exists and is finite. The kth raw moment is
E\[Xᵏ\]. We will recover these moments by repeatedly differentiating the same
curve and reading its derivatives at zero.

First work with a finite probability law, where all sums have finitely many
smooth terms. We use the elementary rules of differential calculus, including
the chain rule and (eˣ)′ = eˣ. For an infinite support the defining series needs
a convergence argument. Our closing calculation provides one explicitly.

Scope. All derivatives here use finite laws. The Poisson series is summed
separately.
-/

/-!
Lemma. A common point on every curve. For any real payoff X on a finite
probability space, prove M\_(X)(0) = 1.

Proof. Fix one outcome i. At t = 0 its exponential contribution becomes
e^(0⋅X(i)) = e⁰ = 1, regardless of the sign or size of X(i). The weighted sum at
this setting is consequently M\_(X)(0) = ∑\[i\] wᵢe^(0⋅X(i)) = ∑\[i\] wᵢ = 1.
Equivalently, it is the expectation of the constant payoff one. This is the form
recognized by Lean after simplification of the exponential.

Reading note. A proposed transform that misses this common point cannot be the
moment generating function of a probability law. Passing the test alone gives
little information about the spread.
-/

def Law.momentGen (m : Law Ω) (X : Ω → ℝ) (t : ℝ) :=
  m.avg (fun i => Real.exp (t * X i))

lemma mgOrigin (m : Law Ω) (X : Ω → ℝ) :
    m.momentGen X 0 = 1 := by
  simp [Law.momentGen, avgConst]

/-!
Theorem. Each derivative contributes a factor. On a finite space put Gₖ(t) =
E\[Xᵏe^(tX)\]. For each integer k ≥ 0 and real t, show that Gₖ is differentiable
at t and Gₖ′(t) = G\_(k + 1)(t).

Proof. Hold the outcome i fixed and write x = X(i). The coefficient wᵢxᵏ is
constant with respect to t. Differentiating the exponential by the chain rule
gives (d/dt)(wᵢxᵏeᵗˣ) = wᵢxᵏeᵗˣx = wᵢx^(k + 1)eᵗˣ. Every term has this
derivative. The derivative of the finite sum is their sum, which is exactly G\_(k
+ 1)(t).

Reading note. In Lean, HasDerivAt specifies the derivative and proves that it
exists. This matters because the derivative operator by itself has a default
value where differentiation fails.
-/

def Law.mgTerm (m : Law Ω) (X : Ω → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ i, m.w i * X i ^ k * Real.exp (t * X i)

theorem mgStep (m : Law Ω) (X : Ω → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (m.mgTerm X k) (m.mgTerm X (k+1) t) t := by
  unfold Law.mgTerm
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((hasDerivAt_id' t).mul_const (X i)).exp.const_mul
    (m.w i * X i ^ k)
  convert h using 1
  ring

/-!
Theorem. All derivative orders at once. Write D⁰f = f and D^(k + 1)f = (Dᵏf)′.
For a finite-law payoff X, show that DᵏM\_(X) = Gₖ as functions on the entire
real line.

Proof. When k = 0, the extra power in G₀ is X⁰ = 1 at every outcome. This leaves
E\[e^(tX)\], exactly M\_(X)(t). The base case therefore holds at all real
arguments. Assume DᵏM\_(X) = Gₖ. Differentiating this function equality and using
the preceding derivative result gives D^(k + 1)M\_(X) = (Gₖ)′ = G\_(k + 1). The
derivative exists at every real point, so these pointwise equalities yield the
next function equality. Induction completes the proof.

Reading note. An equality only at t = 0 cannot be differentiated this way.
Retaining the entire function until the final step is what makes induction
possible.
-/

def mgDiff (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => deriv (mgDiff f n)

theorem mgAll (m : Law Ω) (X : Ω → ℝ) (k : ℕ) :
    mgDiff (m.momentGen X) k = m.mgTerm X k := by
  induction k with
  | zero =>
    funext t
    simp [mgDiff, Law.momentGen, Law.mgTerm, Law.avg]
  | succ k ih =>
    rw [mgDiff, ih]
    exact funext fun t => (mgStep m X k t).deriv

/-!
Theorem. Read off a raw moment. For every nonnegative integer k and any
finite-law payoff X, prove DᵏM\_(X)(0) = E\[Xᵏ\].

Proof. The previous theorem identifies the entire derivative as the weighted
exponential sum Gₖ. Only now set t = 0. Each exponential equals one, so
DᵏM\_(X)(0) = ∑\[i\] wᵢX(i)ᵏe^(0⋅X(i)) = ∑\[i\] wᵢX(i)ᵏ = E\[Xᵏ\]. The order k = 0
recovers normalization. At order one this gives the mean, and at order two it
gives the mean of the square.

Reading note. The second derivative returns a raw moment. To recover the average
squared distance from the mean one must also use the first derivative.
-/

theorem mgRead (m : Law Ω) (X : Ω → ℝ) (k : ℕ) :
    mgDiff (m.momentGen X) k 0 = m.avg (fun i => X i ^ k) := by
  rw [mgAll]
  simp [Law.mgTerm, Law.avg]

/-!
Corollary. Recover the variance. Express the variance of a finite-law payoff X
using the first two derivatives of its moment generating function.

Proof. The computational variance formula separates the second moment and the
square of the first moment. Each can now be read from the same curve at the same
argument. V(X) = E\[X²\] − E\[X\]² = M\_(X)″(0) − (M\_(X)′(0))². In the first term the
derivative operation is performed twice before evaluation. In the second term we
first evaluate a single derivative, then square that real number. The
distinction accounts for the subtraction of the squared mean.

Reading note. For a centered payoff the slope at zero vanishes. In that case the
second derivative at the origin gives the entire variance.
-/

theorem mgSpread (m : Law Ω) (X : Ω → ℝ) :
    m.variance X = deriv (deriv (m.momentGen X)) 0 -
      (deriv (m.momentGen X) 0)^2 := by
  change _ = mgDiff (m.momentGen X) 2 0 -
    (mgDiff (m.momentGen X) 1 0)^2
  rw [mgRead, mgRead, secondMoment]
  simp

/-!
Example. A fair game of signs. A fair coin pays +1 on heads and −1 on tails.
Find the moment generating function for this payoff.

Proof. At a fixed argument t, the payoff on heads contributes e^(t⋅1) = eᵗ and
the payoff on tails contributes e^(t(−1)) = e⁻ᵗ. The two outcome probabilities
are both 1/2. Weighting by these probabilities gives M\_(X)(t) = (1/2)eᵗ +
(1/2)e⁻ᵗ = ((eᵗ + e⁻ᵗ)/2). Replacing t by −t exchanges the two terms. The curve
has the same left-right symmetry as the payoff distribution.

Reading note. In the opening game the slope at zero reflects the cancellation
between equal gains and losses. The bending of the curve records the variation
that survives this cancellation.
-/

theorem mgSign (t : ℝ) :
    (coin (1/2) (by norm_num) (by norm_num)).momentGen
      (fun b => if b then 1 else -1) t =
    (Real.exp t + Real.exp (-t))/2 := by
  simp [Law.momentGen, Law.avg, coin]
  ring

/-!
Exercise. Change the unit and the origin. Let X have a finite law. For real
constants a,b and real argument t, find the transform of aX + b in terms of
M\_(X).

Hint. Separate the part of the exponent that has no dependence on the outcome.

Solution. Expand the exponent as t(aX + b) = tb + (at)X. Applying the addition
law of the exponential gives e^(t(aX + b)) = e^(tb)e^((at)X) at each outcome.
The multiplier e^(tb) is constant. By linearity it can be pulled through the
expectation, leaving M\_(aX + b)(t) = e^(tb)E\[e^((at)X)\] = e^(tb)M\_(X)(at). This
derivation uses no division, so it includes the constant case a = 0.

Reading note. A shift of the random variable produces a multiplier outside the
transform. A rescaling changes the argument inside it.
-/

theorem mgAffine (m : Law Ω) (X : Ω → ℝ) (a b t : ℝ) :
    m.momentGen (fun i => a*X i + b) t =
      Real.exp (t*b) * m.momentGen X (a*t) := by
  unfold Law.momentGen
  rw [← avgScale]
  congr 1
  funext i
  rw [← Real.exp_add]
  congr 1
  ring

/-!
Exercise. Collect the binomial powers. For a binomial count of n trials with
success probability p, show M\_(X)(t) = (peᵗ + 1 − p)ⁿ for every real t.

Hint. Put eᵗᵏ into the same power as pᵏ.

Solution. At count k the weight of the exponential is B\_(n,p)(k)eᵗᵏ. Use eᵗᵏ =
(eᵗ)ᵏ to combine the count-dependent factors into a single power. M\_(X)(t) = ∑\[k
= 0 … n\] ((n/k))(peᵗ)ᵏ(1 − p)^(n − k). This is the binomial theorem applied to
peᵗ and 1 − p. Their sum raised to the nth power therefore gives the transform.
For n = 0 the product is empty and the answer is one.

Reading note. The algebra also works for arbitrary real p, although the count
model requires p in the unit interval.
-/

theorem mgBinomial (p t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n+1), binMass p n k * Real.exp (t*k) =
      (p * Real.exp t + (1-p))^n := by
  rw [add_pow]
  apply sum_congr rfl
  intro k _
  rw [binMass, mul_comm t, Real.exp_nat_mul, mul_pow]
  ring

/-!
Workshop. Sum an infinite transform. For a Poisson count with parameter r ≥ 0,
prove that the defining series of M\_(X)(t) converges for every real t and
compute its sum.

Hint. Combine rᵏ with eᵗᵏ before using the exponential series.

Solution. The kth contribution is e^(−r)(reᵗ)ᵏ/k!. The parameter reᵗ is a fixed
real number at a chosen t. The exponential series converges absolutely at this
argument, so M\_(X)(t) = e^(−r)∑\[k = 0 … ∞\] (((reᵗ)ᵏ)/k!) = e^(−r)e^(reᵗ) =
e^(r(eᵗ − 1)). Lean proves convergence to the stated value by matching each
summand with the convergent exponential series scaled by e^(−r).

Reading note. This calculation establishes the transform directly. The
finite-sum differentiation proof would need additional justification before
being applied to an infinite series.
-/

theorem mgPoisson (r t : ℝ) :
    HasSum (fun k : ℕ => poisMass r k * Real.exp (t*k))
      (Real.exp (r * (Real.exp t - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp
    (r * Real.exp t)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    show -r + r * Real.exp t = r * (Real.exp t - 1) by ring] at h
  apply h.congr_fun
  intro k
  rw [poisMass, mul_pow, mul_comm t, Real.exp_nat_mul]
  ring

/-!
## 35. Area and cumulative probability

A shuttle arrives at a time chosen uniformly between minute 2 and minute 8. What
chance do you have of seeing it during a two-minute visit? The useful unit is
probability per minute. Multiply by a length of time to get a probability.

On a support interval \[a,b\] with a < b, a density is a nonnegative integrable
function f of total area one. The model assigns ∫\_(u)^(v)f(t) dt to a window
(u,v\] inside the support. Endpoints carry zero mass. Extend the density by zero
outside the support when computing probabilities over the whole line.

The cumulative distribution function, or CDF, is F(x) = P(X ≤ x). It equals zero
before a, equals A\_(f)(a,x) = ∫\_(a)ˣf(t) dt inside the support, and equals one
after b. We use ordinary single-variable calculus. Lean uses oriented integrals,
so reversing the endpoints changes the sign. Use ordered endpoints for
probabilities.

Scope. Cumulative areas on finite intervals. Probability windows stay inside the
support.
-/

/-!
Lemma. Recovering a window from two readings. Let f be continuous on the real
line. For real a,u,v the accumulated area obeys A\_(f)(a,v) − A\_(f)(a,u) =
∫\_(u)^(v)f(t) dt.

Proof. Place a cut at u in the integral from a to v. Continuity gives
integrability on both pieces, so additivity of oriented integrals gives
A\_(f)(a,v) = A\_(f)(a,u) + A\_(f)(u,v). Subtract the area up to u. If the points
are out of order, portions traversed in both directions cancel. This is why the
analytic identity needs no order hypothesis.

Reading note. When a ≤ u ≤ v lie in a density’s support, the difference reads
P(u < X ≤ v) = F(v) − F(u). A continuous formula for the density on the support
can be extended continuously for the calculation alone.
-/

def areaFrom (f : ℝ → ℝ) (a x : ℝ) := ∫ t in a..x, f t

lemma area_window (f : ℝ → ℝ) (hf : Continuous f) (a u v : ℝ) :
    areaFrom f a v - areaFrom f a u = ∫ t in u..v, f t := by
  unfold areaFrom
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable a u) (hf.intervalIntegrable u v)
  linarith

/-!
Theorem. Why cumulative area cannot fall. Suppose f is continuous on the line
and nonnegative on \[u,v\], where u ≤ v. Show that A\_(f)(a,u) ≤ A\_(f)(a,v) for
every starting point a.

Proof. The comparison concerns the new strip of area, so it suffices to study
A\_(f)(a,v) − A\_(f)(a,u). The window lemma identifies this difference with an
integral over \[u,v\]. Its integrand is nonnegative throughout that interval.
Lower sums are therefore nonnegative, and their limit is nonnegative as well.
Translating the inequality on the difference back to one between the original
areas gives the result. If u = v, the strip has width zero. If f vanishes
throughout the strip, it has height zero. Either situation permits equality.

Reading note. A horizontal stretch of a CDF can span many input values. This is
one reason ordinary inverse functions need care in probability.
-/

theorem area_order (f : ℝ → ℝ) (hf : Continuous f)
    (a u v : ℝ) (huv : u ≤ v)
    (hn : ∀ t ∈ Set.Icc u v, 0 ≤ f t) :
    areaFrom f a u ≤ areaFrom f a v := by
  apply sub_nonneg.mp
  rw [area_window f hf]
  exact intervalIntegral.integral_nonneg huv hn

/-!
Theorem. Density as a local slope. For a continuous f and a fixed origin a, the
derivative of x↦A\_(f)(a,x) at b equals f(b).

Proof. For a nonzero increment h, the window identity turns the difference
quotient into an average, ((A\_(f)(a,b + h) − A\_(f)(a,b))/h) = (1/h)∫\_(b)^(b +
h)f(t) dt. Given ε > 0, continuity makes |f(t) − f(b)| < ε throughout a small
neighborhood of b. For sufficiently small |h|, averaging over that short
interval changes f(b) by at most ε. For negative h the two signs cancel. The
quotient tends to f(b), as the fundamental theorem of calculus asserts.

Reading note. For a bounded support, apply this calculation at interior points.
A jump to zero in the density at an endpoint may leave a corner in the CDF.
-/

theorem area_slope (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (areaFrom f a) (f b) b := by
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable a b)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-!
Theorem. What uniformity buys. A uniform law on \[a,b\], a < b, assigns constant
density 1/(b − a). Prove that its area on the whole interval is one and that the
constant extension has area (v − u)/(b − a) from u to v. For a probability
window take a ≤ u ≤ v ≤ b.

Proof. The integral of a constant is that constant multiplied by the signed
length of the interval. Integrating over the full support gives (b − a)/(b − a).
The strict inequality a < b makes the denominator positive, so the ratio equals
one. The same constant over the smaller window gives the second formula. For a ≤
u ≤ v ≤ b, the window length lies between zero and the full length. The
resulting ratio is thus a probability. The integral equality also holds for
arbitrary endpoints because the integrand in the formula is the constant
extension.

Reading note. Durations measured in seconds instead of minutes rescale both
lengths by the same factor. Their ratio stays fixed.
-/

theorem uniform_areas (a b u v : ℝ) (hab : a < b) :
    (∫ _t in a..b, 1 / (b - a)) = 1 ∧
    (∫ _t in u..v, 1 / (b - a)) = (v - u) / (b - a) := by
  have hn := (sub_pos.mpr hab).ne'
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · field_simp
  · ring

/-!
Example. A short visit to the stop. A shuttle arrives uniformly between minutes
2 and 8. Compute the probability that the arrival falls between minutes 3 and 5.

Proof. The support has length 8 − 2 = 6 minutes. All minutes have the same
density, so its value is 1/6 per minute. The observation window fits entirely in
the support. The area formula gives ∫₃⁵(1/(8 − 2)) dt = ((5 − 3)/(8 − 2)) =
(1/3). The window includes one third of the available time. It makes no
difference whether a sighting at exactly minute 3 counts, since a single instant
has zero area under a bounded density.

Reading note. The length calculation concerns the arrival instant. Seeing a
shuttle that was already waiting at the stop would require an additional
assumption about how long it remains there.
-/

theorem shuttle_window :
    (∫ _t in (3 : ℝ)..5, 1 / ((8 : ℝ) - 2)) = 1 / 3 := by
  rw [(uniform_areas 2 8 3 5 (by norm_num)).2]
  norm_num

/-!
Exercise. A density taller than one. A uniform timer runs for at most a quarter
of a second, starting at zero. Calculate its constant density and verify that
the mass of its first tenth of a second is 2/5.

Hint. A rectangle of width 1/4 must still have area one.

Solution. Write c for the height in inverse seconds. The equation c/4 = 1 fixes
c = 4. This positive height gives a valid density on the support. The tenth of a
second lies within the first quarter, so we can use the same height over that
shorter interval. ∫₀^(1/10)4 dt = 4⋅(1/10) = (2/5). A large height simply
indicates that probability is concentrated within a short time. Even with this
height, integrating over the longest allowed interval gives exactly one.

Reading note. The numerical height depends on the unit of time. The probability
of the physical event is independent of that choice.
-/

theorem short_timer :
    1 / ((1 : ℝ) / 4) = 4 ∧
    (∫ _t in (0 : ℝ)..(1 / 10), (4 : ℝ)) = 2 / 5 := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-!
Exercise. Designing a window of prescribed mass. For a < b and 0 ≤ p ≤ 1, set q
= a + p(b − a). Prove that q lies in \[a,b\] and that the uniform area up to q is
p.

Hint. Compare p(b − a) with both zero and b − a before dividing.

Solution. Multiplying 0 ≤ p ≤ 1 by the positive width b − a gives 0 ≤ p(b − a) ≤
b − a. Adding a shows the target endpoint is inside the support, including the
extreme choices p = 0 and p = 1. The interval from a to q has length p(b − a).
Divide this by the full width, cancel the nonzero factor b − a, and the result
is p.

Reading note. This reverses an ordinary probability calculation. Given a desired
fraction of arrivals, you can now set a deadline that captures that fraction.
-/

theorem uniform_cut (a b p : ℝ) (hab : a < b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    a + p * (b - a) ∈ Set.Icc a b ∧
    (∫ _t in a..(a + p * (b - a)), 1 / (b - a)) = p := by
  have h := sub_pos.mpr hab
  constructor
  · exact ⟨le_add_of_nonneg_right (mul_nonneg hp h.le),
      by nlinarith⟩
  · rw [(uniform_areas a b a _ hab).2, add_sub_cancel_left]
    exact mul_div_cancel_right₀ p h.ne'

/-!
Workshop. The shuttle is late. Return to the shuttle on \[2,8\]. At minute 4 you
learn it has yet to arrive. Find the conditional probability of an arrival by
minute 5, writing both probabilities as integrals.

Hint. The denominator is the area still possible at minute 4. Intersect the
target event with that information for the numerator.

Solution. Let T be the arrival time. The information is T > 4, with probability
(8 − 4)/6 = 2/3 > 0. The part of T ≤ 5 consistent with the information is 4 < T
≤ 5, with probability (5 − 4)/6 = 1/6. P(T ≤ 5 ∣ T > 4) = ((∫₄⁵(1/6)
dt)/(∫₄⁸(1/6) dt)) = (1/4). In effect, the new sample space consists of four
minutes of equal density. Exactly one of these minutes counts as a success.

Reading note. Forgetting the intersection would put already excluded arrivals
back into the numerator. The updated support is a useful check on any
conditional calculation.
-/

theorem shuttle_update :
    0 < (∫ _t in (4 : ℝ)..8, (1 : ℝ) / 6) ∧
    (∫ _t in (4 : ℝ)..5, (1 : ℝ) / 6) /
      (∫ _t in (4 : ℝ)..8, (1 : ℝ) / 6) = 1 / 4 := by
  norm_num [intervalIntegral.integral_const, smul_eq_mul]

/-!
## 36. Moments of a rising density

Suppose later completion times are more likely than earlier ones. Measure time
as a fraction of a shift and let the density grow linearly from zero. The
resulting triangle makes it possible to compare a typical completion time with
the midpoint of the shift.

We study the density f(x) = 2x for 0 ≤ x ≤ 1, zero elsewhere. For an integrable
payoff g we use the weighted average E\[g(X)\] = ∫₀¹g(x)f(x) dx. The nth raw
moment mₙ is this average with g(x) = xⁿ, where n is a nonnegative integer. The
mean is μ = m₁.

The mean squared error of a constant prediction c is E\[(X − c)²\]. At c = μ it is
called the variance. To evaluate the error we will expand the quadratic, use
linearity of the integral and then minimize a polynomial. All integrands
involved are continuous on the closed interval, so their integrals exist.

Scope. The rising triangular law on \[0,1\]. Raw moments include order zero.
-/

/-!
Lemma. Fixing the slope. Show that the area of x↦kx on \[0,1\] is one exactly when
k = 2. Verify that the resulting function is nonnegative on its support.

Proof. Pull the slope k out of the integral. The remaining area is the area of a
right triangle of base and height one, or the difference of the antiderivative
x²/2 at the endpoints. Hence ∫₀¹kx dx = k(((1²)/2) − ((0²)/2)) = (k/2). Setting
this equal to one forces k = 2, and substituting that value indeed gives area
one. For every x in the support, x ≥ 0, so 2x ≥ 0 as required.

Reading note. Both checks matter. An integral of one by itself would allow
cancellation between positive and negative pieces.
-/

lemma rising_slope (k : ℝ) :
    ((∫ x in (0 : ℝ)..1, k * x) = 1 ↔ k = 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * x) := by
  rw [intervalIntegral.integral_const_mul, integral_id]
  constructor
  · norm_num
    constructor <;> intro h <;> linarith
  · intro x hx
    exact mul_nonneg (by norm_num) hx.1

/-!
Theorem. The area grows quadratically. Evaluate the signed area of 2x from u to
v. Deduce the cumulative area from zero to v.

Proof. Start with the antiderivative of x, which is x²/2. Doubling it gives an
antiderivative of 2x, so evaluating at the upper and lower boundaries gives
∫\_(u)^(v)2x dx = 2((v² − u²)/2) = v² − u². Substituting u = 0 yields v². Both
integral identities hold for real endpoints. Inside the support of the rising
density, 0 ≤ v ≤ 1, the cumulative area gives the CDF F(v) = v².

Reading note. Squaring a number between zero and one reduces it. The model puts
less mass below an interior cutoff than a uniform distribution on the same
interval.
-/

theorem rising_area (u v : ℝ) :
    (∫ x in u..v, 2 * x) = v ^ 2 - u ^ 2 ∧
    (∫ x in (0 : ℝ)..v, 2 * x) = v ^ 2 := by
  constructor <;>
    rw [intervalIntegral.integral_const_mul, integral_id] <;> ring

/-!
Theorem. One formula for every raw moment. For every integer n ≥ 0, prove that
the rising density has raw moment mₙ = 2/(n + 2).

Proof. Multiply the payoff xⁿ by its density weight 2x before integrating. The
extra factor of x increases the exponent by one. Another increase comes from
taking an antiderivative, mₙ = ∫₀¹2x^(n + 1) dx = \[((2x^(n + 2))/(n + 2))\]₀¹.
Since n + 2 > 0, the denominator is nonzero and the lower endpoint contributes
zero. The upper endpoint contributes 2/(n + 2). At order zero the answer is one,
in agreement with total probability.

Reading note. In Lean, the exponent is a natural number. Its appearance as a
denominator requires conversion to a real number. Keeping the two roles distinct
prevents accidental integer division.
-/

def risingMoment (n : ℕ) :=
  ∫ x in (0 : ℝ)..1, x ^ n * (2 * x)

theorem rising_moment (n : ℕ) :
    risingMoment n = 2 / ((n : ℝ) + 2) := by
  unfold risingMoment
  have he : ∀ x : ℝ, x ^ n * (2 * x) = 2 * x ^ (n + 1) := by
    intro x
    rw [pow_succ]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
    Nat.cast_add, Nat.cast_one]
  ring

/-!
Example. Two summaries of the shift. Compute the mean and second moment of the
completion time as fractions of a shift and its square, respectively.

Proof. The mean is the order-one moment, so insert n = 1 into the general
formula. The expected square is the order-two moment, so use n = 2 separately.
E\[X\] = (2/(1 + 2)) = (2/3), E\[X²\] = (2/(2 + 2)) = (1/2). The mean lies to the
right of the midpoint, which agrees with a density that increases toward the end
of the shift. The second moment is smaller than the first because x² ≤ x
throughout the support.

Reading note. The square of the mean would be 4/9. Its gap from the second
moment measures the variation lost when replacing all observations by their
mean.
-/

theorem rising_summaries :
    risingMoment 1 = 2 / 3 ∧ risingMoment 2 = 1 / 2 := by
  norm_num [rising_moment]

/-!
Exercise. When does completion occur?. Given that completion occurs in the
second half of a shift, find the probability that it occurs in the final
quarter.

Hint. The final quarter is contained in the second half. Use their areas as
numerator and denominator.

Solution. The cumulative function on the support is F(x) = x². Measure each
interval by subtracting the cumulative area at its left boundary from one. The
second half has probability 1 − 1/4 = 3/4, so conditioning is valid. The final
quarter has probability 1 − 9/16 = 7/16. P(X > 3/4 ∣ X > 1/2) = ((7/16)/(3/4)) =
(7/12). The last quarter occupies half the available time, yet it receives more
than half the remaining probability. The density puts more weight near the end.

Reading note. The weights after conditioning are proportional to the original
heights. Discarding the first half leaves an increasing density.
-/

theorem rising_late :
    0 < (∫ x in (1 / 2 : ℝ)..1, 2 * x) ∧
    (∫ x in (3 / 4 : ℝ)..1, 2 * x) /
      (∫ x in (1 / 2 : ℝ)..1, 2 * x) = 7 / 12 := by
  rw [(rising_area _ _).1, (rising_area _ _).1]
  norm_num

/-!
Lemma. Expanding the prediction error. For a real prediction c, show that the
weighted mean squared error R(c) = ∫₀¹(x − c)² 2x dx equals m₂ − 2c m₁ + c²m₀.

Proof. Expand (x − c)² = x² − 2cx + c². Multiplying by the same weight 2x in
every term gives a sum of three weighted monomials. Each is continuous on the
unit interval, so linearity permits splitting the integral. R(c) = ∫₀¹x²(2x) dx
− 2c∫₀¹x(2x) dx + c²∫₀¹2x dx. Move each coefficient outside its integral. The
remaining powers are precisely 2,1,0, in that order. The final constant term
carries the full probability weight.

Reading note. The code groups the subtraction first. Each application of
linearity needs the corresponding integrability facts.
-/

def risingRisk (c : ℝ) := ∫ x in (0 : ℝ)..1, (x - c)^2 * (2 * x)

lemma rising_risk_expand (c : ℝ) :
    risingRisk c = risingMoment 2 - 2*c*risingMoment 1 +
      c^2*risingMoment 0 := by
  unfold risingRisk risingMoment
  have hc : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable f volume 0 1 :=
    fun _ h => h.intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hc _ (by fun_prop))
      (hc _ (by fun_prop)),
    ← intervalIntegral.integral_add (hc _ (by fun_prop))
      (hc _ (by fun_prop))]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  ring

/-!
Exercise. Separating variance and bias. Prove that R(c) = 1/18 + (c − 2/3)² for
every real c, and compute the variance of the completion time.

Hint. Substitute the three raw moments into the previous expansion. Complete the
square.

Solution. The raw moments of orders zero, one and two are 1, 2/3 and 1/2.
Substitute them to obtain R(c) = 1/2 − 4c/3 + c². The linear term tells us to
center the square at 2/3. R(c) = (c² − (4/3)c + (4/9)) + ((1/2) − (4/9)). The
first parenthesis equals (c − 2/3)² and the second equals 1/18. At the mean c =
2/3 the square disappears. By definition the remaining error, 1/18, is the
variance.

Reading note. The constant term measures variation inherent in the model. The
added square measures the cost of shifting the forecast away from the mean.
-/

theorem rising_variance (c : ℝ) :
    risingRisk c = 1 / 18 + (c - 2 / 3)^2 ∧
    risingRisk (2 / 3) = 1 / 18 := by
  simp only [rising_risk_expand, rising_moment]
  norm_num
  ring

/-!
Workshop. Choosing a single forecast. A scheduler must announce one completion
time before any observations. Under squared loss, prove that the mean 2/3
minimizes the expected loss over all real predictions and that no other
prediction ties it.

Hint. Compare any candidate directly with 2/3 by subtracting their risks.

Solution. For any proposed time c, the excess expected loss above the mean
forecast is the square (c − 2/3)². A real square is nonnegative. It follows that
R(2/3) ≤ R(c) across the entire real line. To understand ties, set the
difference equal to zero. A real square vanishes precisely when its base
vanishes. Hence a tie requires c − 2/3 = 0, or c = 2/3. Conversely that choice
certainly ties itself.

Reading note. The optimal forecast depends on the loss criterion. Here the
algebra behind the square is exactly what selects the mean. The physical
restriction to a time within the shift leaves the optimum feasible.
-/

theorem rising_best (c : ℝ) :
    risingRisk (2 / 3) ≤ risingRisk c ∧
    (risingRisk c = risingRisk (2 / 3) ↔ c = 2 / 3) := by
  obtain ⟨h, hm⟩ := rising_variance c
  rw [hm, h]
  constructor
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [add_eq_left, sq_eq_zero_iff, sub_eq_zero]

/-!
## 37. Waiting for the first arrival

A request has been sitting in a queue for ten seconds. Does that make a reply in
the next second more likely? The answer depends on the waiting-time law. We will
build a model in which the elapsed time tells us nothing about the remaining
wait.

For a rate r > 0 per unit of time, define the exponential density by fᵣ(x) =
re^(−rx) for x > 0 and zero otherwise. The survival function Sᵣ(t) = P(T > t)
records the remaining area ∫ₜ^(∞)fᵣ(x) dx for t ≥ 0. The CDF at these times is 1
− Sᵣ(t). A median is a point where this continuous CDF equals 1/2.

In Lean the symbol for an open upper ray is Ioi. Integration over such a ray
includes no artificial upper cutoff. We use a formula for the positive-time
branch of the density inside these integrals. Whenever a formula is used as a
waiting probability, the threshold is nonnegative.

Scope. Rates are positive. Density and survival formulas concern positive-time
waits.
-/

/-!
Theorem. The remaining area. For r > 0 compute the integral of re^(−rx) from t
to infinity. For t ≥ 0 this gives Sᵣ(t).

Proof. Differentiate −e^(−rx) with respect to x. The two negative signs cancel
and the chain rule supplies the factor r, so the derivative is the desired
density formula. Up to any finite B > t the area is ∫ₜ^(B)re^(−rx) dx = e^(−rt)
− e^(−rB). Because r is strictly positive, the exponent −rB tends to minus
infinity as B grows. The second term therefore tends to zero, leaving e^(−rt).
The integral calculation itself works for any finite real t.

Reading note. A zero rate would destroy the limiting argument. A negative
threshold would extend the integrand past its intended support.
-/

def waitHeight (r x : ℝ) := r * Real.exp (-r * x)

def waitTail (r t : ℝ) := ∫ x in Set.Ioi t, waitHeight r x

theorem wait_tail (r t : ℝ) (hr : 0 < r) :
    waitTail r t = Real.exp (-r * t) := by
  unfold waitTail waitHeight
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  field_simp

/-!
Corollary. Checking the exponential law. For a positive rate, prove that the
density formula is positive throughout the positive ray and has total mass one
there.

Proof. Every exponential of a real number is strictly positive. Its product with
the positive rate remains positive at every time on the ray. To find the total
mass it suffices to set the threshold equal to zero in the tail formula.
∫₀^(∞)re^(−rx) dx = e^(−r⋅0) = e⁰ = 1. These two facts validate the probability
model. The value given to the density at the single endpoint zero has no effect
on any area.

Reading note. Changing the rate simultaneously changes the vertical multiplier
and the speed of decay. The cancellation in the total integral explains why both
changes are necessary.
-/

theorem wait_law (r : ℝ) (hr : 0 < r) :
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < waitHeight r x) ∧
    waitTail r 0 = 1 := by
  constructor
  · intro x _
    exact mul_pos hr (Real.exp_pos _)
  · rw [wait_tail r 0 hr, mul_zero, Real.exp_zero]

/-!
Theorem. Elapsed time leaves the same law. Show that Sᵣ(s) > 0 and Sᵣ(s +
t)/Sᵣ(s) = Sᵣ(t) for r > 0 and s,t ≥ 0. The integral identity extends to the
positive-branch formula at arbitrary real lower limits.

Proof. For the waiting-time interpretation, T > s + t implies T > s. Hence the
conditional chance of waiting at least another t units, in the strict sense T >
s + t, is the indicated ratio. Its denominator is a positive exponential. The
exponent in the numerator splits into two parts, ((e^(−r(s + t)))/(e^(−rs))) =
((e^(−rs)e^(−rt))/(e^(−rs))) = e^(−rt). This equals the original chance of
waiting longer than t starting from time zero. Only the exact integral formula
and the exponential addition law enter the algebra.

Reading note. A model for components that wear out may fail this identity.
Checking whether elapsed time changes the residual distribution is a way to
challenge the exponential assumption.
-/

theorem wait_memoryless (r s t : ℝ) (hr : 0 < r) :
    0 < waitTail r s ∧ waitTail r (s + t) / waitTail r s =
      waitTail r t := by
  simp only [wait_tail r _ hr, mul_add, Real.exp_add]
  exact ⟨Real.exp_pos _, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)⟩

/-!
Example. A deadline met half the time. Find a nonnegative median for an
exponential waiting time with positive rate r.

Proof. A median m must satisfy 1 − Sᵣ(m) = 1/2, equivalently e^(−rm) = 1/2.
Taking natural logarithms suggests m = ( log 2)/r. This time is positive because
2 > 1 and the rate is positive. Sᵣ((( log 2)/r)) = e^(− log 2) = (1/(e^( log
2))) = (1/2). The last equality uses positivity of 2 to invert the logarithm.
Since the survival probability is half, its complement is also half, which
verifies the proposed deadline.

Reading note. The units work out directly. A dimensionless logarithm divided by
a rate has the units of time.
-/

theorem wait_median (r : ℝ) (hr : 0 < r) :
    0 < Real.log 2 / r ∧ waitTail r (Real.log 2 / r) = 1 / 2 := by
  constructor
  · exact div_pos (Real.log_pos (by norm_num)) hr
  · rw [wait_tail r _ hr, neg_mul, mul_div_cancel₀ _ hr.ne',
      Real.exp_neg, Real.exp_log (by norm_num)]
    exact (one_div _).symm

/-!
Lemma. Why factorials appear in waiting times. For a unit-rate exponential wait
and a nonnegative integer n, prove that the raw moment ∫₀^(∞)e⁻ˣxⁿ dx equals n!.

Proof. Call the integral Iₙ. At n = 0, the exponential tail formula gives I₀ =
1. For n ≥ 1 integrate by parts on \[0,B\], differentiating xⁿ and integrating
e⁻ˣ. The lower boundary term vanishes and the upper one is −Bⁿe^(−B). It tends
to zero since e^(B) ≥ B^(n + 1)/(n + 1)! for B > 0 by the exponential series.
Passing to the limit yields Iₙ = nI\_(n − 1). Starting from one, this recurrence
gives Iₙ = n! and also proves convergence by induction.

Reading note. Lean uses the same integral under its usual name, Γ(n + 1). The
library’s factorial identity supplies the recurrence calculation.
-/

lemma unit_wait_moment (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ n) =
      (n.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial,
    Real.Gamma_eq_integral (by positivity), add_sub_cancel_right]
  simp only [Real.rpow_natCast]

/-!
Exercise. Rate versus mean duration. Evaluate the mean ∫₀^(∞)xfᵣ(x) dx for any
positive rate r.

Hint. Replace rx by a new coordinate u. Track the factor from dx.

Solution. Put u = rx. Since r > 0, the positive ray maps onto itself in the same
order. The original integrand xre^(−rx) becomes ue^(−u), while the length
element dx becomes du/r. Thus ∫₀^(∞)xre^(−rx) dx = (1/r)∫₀^(∞)e^(−u)u du =
(1!/r) = (1/r). The unit-rate moment lemma establishes the convergence and value
of the remaining integral. The inverse dependence on rate shows how to select a
rate from a target average waiting time.

Reading note. A rate of two per hour corresponds to a mean wait of half an hour.
Confusing the two parameters reverses the effect of speeding up the service.
-/

theorem wait_mean (r : ℝ) (hr : 0 < r) :
    (∫ x in Set.Ioi (0 : ℝ), x * waitHeight r x) = 1 / r := by
  have h := integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u) * u ^ 1) 0 hr
  rw [mul_zero, unit_wait_moment] at h
  have he : ∀ x : ℝ, x * waitHeight r x =
      Real.exp (-(r*x)) * (r*x)^1 := by
    intro x
    unfold waitHeight
    rw [neg_mul]
    ring
  simp_rw [he]
  simpa [smul_eq_mul, one_div] using h

/-!
Exercise. The moment generating function. For real z < r and r > 0, evaluate and
prove positivity of M(z) = E\[e^(zT)\] for an exponential wait of rate r.

Hint. Combine both exponentials first. Which sign on the combined exponent
guarantees convergence?

Solution. Insert the density and use the addition law for exponents. The
integrand simplifies to re^((z − r)x). The hypothesis z < r guarantees a
negative coefficient of x, so this is integrable over the positive ray.
Integrating gives M(z) = r\[((e^((z − r)x))/(z − r))\]₀^(∞) = −(r/(z − r)) = (r/(r
− z)). The quotient is positive since r > 0 and r − z > 0. At z = 0 the
expression reduces to one, as required for the average of the constant payoff
e⁰.

Reading note. The restriction on z is essential. Right at z = r the two
exponentials cancel and leave a positive constant over an infinite interval.
-/

theorem wait_mgf (r z : ℝ) (hr : 0 < r) (hz : z < r) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (z*x) * waitHeight r x) =
      r / (r - z) ∧ 0 < r / (r - z) := by
  have he : ∀ x : ℝ, Real.exp (z*x) * waitHeight r x =
      r * Real.exp ((z-r)*x) := by
    intro x
    unfold waitHeight
    rw [sub_eq_add_neg, add_mul, Real.exp_add]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hz),
    mul_zero, Real.exp_zero, ← neg_sub r z, neg_div_neg_eq]
  exact ⟨by ring, div_pos hr (sub_pos.mpr hz)⟩

/-!
Workshop. First response from two servers. Two servers have positive exponential
rates r,q. At a fixed time t ≥ 0, suppose the individual survival probabilities
are Sᵣ(t),S\_(q)(t) and the two survival events are independent. Prove that the
first response has survival probability S\_(r + q)(t).

Hint. Write the event that the smaller of two response times exceeds the
threshold as an intersection.

Solution. Let X and Y be the response times. A first response later than t means
that both times exceed t. By the stated independence, the probability of this
intersection is the product of the marginal tails. P( min (X,Y) > t) =
e^(−rt)e^(−qt) = e^(−(r + q)t). Since r + q > 0, the last exponential is the
survival function at the combined rate. Repeating this argument for every
nonnegative t identifies the law when independence holds at every threshold.

Reading note. The code accepts an event evaluator P. It needs only the two
marginal readings and their factorization at the chosen threshold.
-/

theorem wait_race {Ω : Type*} (P : Set Ω → ℝ) (X Y : Ω → ℝ)
    (r q t : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hx : P {w | t < X w} = waitTail r t)
    (hy : P {w | t < Y w} = waitTail q t)
    (hi : P ({w | t < X w} ∩ {w | t < Y w}) =
      P {w | t < X w} * P {w | t < Y w}) :
    P {w | t < min (X w) (Y w)} = waitTail (r+q) t := by
  have he : {w | t < min (X w) (Y w)} =
      {w | t < X w} ∩ {w | t < Y w} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, lt_min_iff]
  rw [he, hi, hx, hy, wait_tail r t hr, wait_tail q t hq,
    wait_tail (r+q) t (add_pos hr hq), ← Real.exp_add]
  congr 1
  ring

/-!
## 38. Quantiles and extremes

Can a single uniform draw do the job of two? To sample the later of two
independent uniform times we can either take a maximum or apply a square root to
one draw. The outputs need only agree in distribution. They can differ on every
run of a simulation.

Write P for the rule that assigns probabilities to the events being considered.
For a real random variable X on an outcome space Ω, write F\_(X)(t) = P(\{ω:X(ω) ≤
t\}). A unit uniform variable takes values in \[0,1\] and has F\_(U)(t) = t there.
Two variables with identical CDFs have the same distribution in the sense used
here.

For a strictly increasing CDF on its support, a quantile Q(p) is the point where
F(Q(p)) = p, when it exists. We restrict inverses to their stated intervals. An
order statistic is an observation in a sorted sample. Its smallest and largest
members are the minimum and maximum.

Scope. CDF calculations use only the event probabilities stated in each result.
-/

/-!
Theorem. Moving a threshold through a function. Let X take values in an interval
I. If g is strictly increasing on I and t ∈ I, then F\_(g(X))(g(t)) = F\_(X)(t).
The same identity holds for any set I on which the strict increase holds.

Proof. Fix one outcome ω and write x = X(ω). Both x and t belong to I. If x ≤ t,
either x = t and the function values coincide, or x < t and strict increase
gives g(x) < g(t). Conversely, g(x) ≤ g(t) rules out x > t, since strict
increase would give the reverse strict inequality. Thus the events agree at
every outcome. Applying the same probability rule to equal events gives equal
CDF readings.

Reading note. Strict increase is what excludes a plateau that could lump
observations above t into the transformed event. No differentiability or density
is needed.
-/

def reading {Ω : Type*} (P : Set Ω → ℝ) (X : Ω → ℝ) (t : ℝ) :=
  P {w | X w ≤ t}

theorem reading_increasing {Ω : Type*} (P : Set Ω → ℝ)
    (X : Ω → ℝ) (I : Set ℝ) (hX : ∀ w, X w ∈ I)
    (g : ℝ → ℝ) (hg : StrictMonoOn g I) (t : ℝ) (ht : t ∈ I) :
    reading P (fun w => g (X w)) (g t) = reading P X t := by
  unfold reading
  congr 1
  ext w
  exact hg.le_iff_le (hX w) ht

/-!
Lemma. Reversing the quadratic CDF. On the unit interval the quadratic CDF F(x)
= x² has inverse Q(p) = √p. Verify both inverse identities and that Q stays
inside the interval.

Proof. Start with p ∈ \[0,1\]. The nonnegative square root is at least zero, and
monotonicity of the square root gives √p ≤ √1 = 1. The defining equation of the
square root then gives F(Q(p)) = (√p)² = p. For the other direction, take x ∈
\[0,1\]. The nonnegative square root of x² is |x|, which is x on this support.
Consequently Q(F(x)) = x. Both calculations include the endpoints.

Reading note. Restricting the domain is crucial. On the whole line, x² cannot
distinguish values of opposite sign. Its positive inverse would lose that
information.
-/

lemma quadratic_inverse (p x : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt p ∈ Set.Icc (0 : ℝ) 1 ∧
    Real.sqrt p ^ 2 = p ∧ Real.sqrt (x ^ 2) = x := by
  refine ⟨⟨Real.sqrt_nonneg _, ?_⟩,
    Real.sq_sqrt hp.1, Real.sqrt_sq hx.1⟩
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hp.2

/-!
Theorem. Sampling the rising law. Suppose F\_(U)(u) = u throughout \[0,1\]. Show
that the transformed variable Y = √U has F\_(Y)(t) = t² throughout the same
interval.

Proof. Fix 0 ≤ t ≤ 1. Because t is nonnegative, the square root comparison √U ≤
t is equivalent to U ≤ t² for nonnegative inputs. Lean’s real square root
assigns zero to negative inputs, so the comparison also holds with its total
convention. The threshold t² lies between zero and one. The uniform CDF rule can
therefore be used at that point. F\_(Y)(t) = P(U ≤ t²) = t². This is exactly the
CDF of the rising density on its support. The usual simulation starts with a
draw in \[0,1\].

Reading note. The map u↦√u stretches the lower part of the interval. More output
values land near one, where the target density is highest.
-/

theorem reading_root {Ω : Type*} (P : Set Ω → ℝ) (U : Ω → ℝ)
    (hu : ∀ u ∈ Set.Icc (0 : ℝ) 1, reading P U u = u)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    reading P (fun w => Real.sqrt (U w)) t = t^2 := by
  have ht2 : t^2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ ht.1 ht.2 2⟩
  rw [← hu (t^2) ht2]
  unfold reading
  congr 1
  ext w
  exact Real.sqrt_le_left ht.1

/-!
Theorem. The last of two observations. Fix a real threshold t. If the events X ≤
t and Y ≤ t are independent, prove that the CDF of max (X,Y) at t equals
F\_(X)(t)F\_(Y)(t).

Proof. For the later observation to occur by time t, each of the two
observations must occur by that time. Conversely, if both occur by t, their
maximum does too. Therefore \{ max (X,Y) ≤ t\} = \{X ≤ t\} ∩ \{Y ≤ t\}. Apply the
probability rule to this equality. The stated independence converts the
intersection probability to the product of the two individual probabilities. By
the definition of the CDF, those factors are F\_(X)(t) and F\_(Y)(t).

Reading note. This calculation requires independence of just the two events at
the given threshold. Full independence of the variables gives this factorization
simultaneously for every threshold.
-/

theorem reading_max {Ω : Type*} (P : Set Ω → ℝ)
    (X Y : Ω → ℝ) (t : ℝ)
    (hi : P ({w | X w ≤ t} ∩ {w | Y w ≤ t}) =
      reading P X t * reading P Y t) :
    reading P (fun w => max (X w) (Y w)) t =
      reading P X t * reading P Y t := by
  rw [← hi]
  unfold reading
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, max_le_iff]

/-!
Example. Two ways to generate the same CDF. Take two unit uniform draws U,V with
factorization of their lower events at a threshold t ∈ \[0,1\]. Compare the CDFs
of max (U,V) and √U at t.

Proof. Apply the maximum formula. The two marginal CDFs both read t, so the
maximum has probability t⋅t = t² of falling below or at the given threshold. On
the other hand, the square-root sampling theorem gives the same reading t² from
the first draw alone. No independence between the two outputs is needed to
compare their CDFs. They even share the draw U. When the factorization holds at
every threshold in the interval, their CDFs agree there, and both are supported
in \[0,1\] for unit uniform draws.

Reading note. If your simulation needs the original observations as well as
their maximum, retaining the actual pair matters. Equal marginal CDFs give no
guarantee of identical joint behavior.
-/

theorem reading_two_methods {Ω : Type*} (P : Set Ω → ℝ)
    (U V : Ω → ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ u ∈ Set.Icc (0 : ℝ) 1, reading P U u = u)
    (hv : reading P V t = t)
    (hi : P ({w | U w ≤ t} ∩ {w | V w ≤ t}) =
      reading P U t * reading P V t) :
    reading P (fun w => max (U w) (V w)) t =
      reading P (fun w => Real.sqrt (U w)) t := by
  rw [reading_max P U V t hi, reading_root P U hu t ht,
    hu t ht, hv, sq]

/-!
Exercise. Uniformizing a sample. Suppose 0 ≤ X(ω) ≤ 1 for every outcome and
F\_(X)(t) = t² on \[0,1\]. Prove F\_(X²)(u) = u there.

Hint. Reverse the threshold comparison using the positive square root. Check
which interval contains that root.

Solution. Fix u ∈ \[0,1\]. The inverse calculation gives √u ∈ \[0,1\] and (√u)² = u.
Since X is nonnegative, X² ≤ u is equivalent to X ≤ √u. We can therefore
evaluate the transformed CDF through the original one, F\_(X²)(u) = F\_(X)(√u) =
(√u)² = u. This recovers the unit uniform CDF. The method is a concrete instance
of applying a distribution’s own continuous CDF to a sample from that
distribution.

Reading note. The support condition supplies the correct branch. Allowing
negative observations would require checking a lower bound as well as the upper
bound.
-/

theorem reading_square {Ω : Type*} (P : Set Ω → ℝ) (X : Ω → ℝ)
    (hx : ∀ w, X w ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, reading P X t = t^2)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    reading P (fun w => X w ^ 2) u = u := by
  obtain ⟨hr, hs, _⟩ := quadratic_inverse u u hu hu
  have he : {w | X w ^ 2 ≤ u} = {w | X w ≤ Real.sqrt u} := by
    ext w
    change X w ^ 2 ≤ u ↔ X w ≤ Real.sqrt u
    rw [← Real.sqrt_le_sqrt_iff hu.1, Real.sqrt_sq (hx w).1]
  unfold reading at *
  rw [he, hf _ hr, hs]

/-!
Exercise. A minimum by inclusion and exclusion. At a threshold t, set A = \{X ≤
t\} and B = \{Y ≤ t\}. Suppose P(A) = P(B) = t, the events are independent, and the
probability rule satisfies inclusion and exclusion on this pair. Find F\_( min
(X,Y))(t).

Hint. A small minimum requires at least one small observation. Convert this into
a union of events.

Solution. The minimum lies at or below t exactly when at least one of the values
lies at or below t. The event is therefore A ∪ B. Counting the individual events
includes the outcomes in A ∩ B twice. Subtract their probability once, F\_( min
(X,Y))(t) = P(A) + P(B) − P(A ∩ B) = 2t − t². The last equality uses
independence to replace P(A ∩ B) by t². Both marginal readings are taken at this
one threshold.

Reading note. For two independent unit uniform draws the calculation applies at
every t between zero and one. The minimum favors earlier values, as expected.
-/

theorem reading_min {Ω : Type*} (P : Set Ω → ℝ)
    (X Y : Ω → ℝ) (t : ℝ)
    (hx : reading P X t = t) (hy : reading P Y t = t)
    (hi : P ({w | X w ≤ t} ∩ {w | Y w ≤ t}) =
      reading P X t * reading P Y t)
    (ha : P ({w | X w ≤ t} ∪ {w | Y w ≤ t}) =
      reading P X t + reading P Y t -
      P ({w | X w ≤ t} ∩ {w | Y w ≤ t})) :
    reading P (fun w => min (X w) (Y w)) t = 2*t - t^2 := by
  have he : {w | min (X w) (Y w) ≤ t} =
      {w | X w ≤ t} ∪ {w | Y w ≤ t} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_union, min_le_iff]
  unfold reading
  rw [he, ha, hi, hx, hy]
  ring

/-!
Lemma. From two averages to a mean gap. Let A and B be integrable real variables
on a common probability space. Suppose their expectations are a and b,
respectively. Prove that E\[B − A\] = b − a.

Proof. The bound |B − A| ≤ |B| + |A| shows that the difference is integrable.
The two averages therefore can be taken separately. Write ν for the common
probability measure. By linearity of the integral, ∫\_(Ω)(B − A) dν = ∫\_(Ω)B dν −
∫\_(Ω)A dν = b − a. The argument only needs that both variables be integrable
with respect to the same measure. It applies without change to any such measure,
as stated in the formal version.

Reading note. When A and B are the minimum and maximum of two times in the unit
interval, they are bounded and hence integrable. Their gap is their range.
-/

lemma mean_finish_gap {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (A B : Ω → ℝ) (a b : ℝ)
    (ha : Integrable A ν) (hb : Integrable B ν)
    (hA : (∫ w, A w ∂ν) = a) (hB : (∫ w, B w ∂ν) = b) :
    Integrable (fun w => B w - A w) ν ∧
    (∫ w, B w - A w ∂ν) = b - a := by
  refine ⟨hb.sub ha, ?_⟩
  rw [integral_sub hb ha, hA, hB]

/-!
Workshop. How far apart are two finishes?. Suppose the earlier of two finishes
has density 2(1 − x) and the later has density 2x on \[0,1\]. Compute their means
and the expected gap using linearity of expectation.

Hint. Compute the mean of the earlier finish by integrating 2x − 2x². The later
finish follows the rising law.

Solution. The earlier finish has mean ∫₀¹(2x − 2x²) dx = 1 − 2/3 = 1/3. For the
later finish, the mean is ∫₀¹2x² dx = 2/3. The random gap is the later time
minus the earlier one. Linearity gives E\[gap\] = E\[later\] − E\[earlier\] = (2/3) −
(1/3) = (1/3). Both variables are bounded, so the expectations exist. Their
dependence causes no difficulty for a difference of means.

Reading note. Lean evaluates the two density integrals and their difference. The
preceding lemma justifies the subtraction. The two densities are the derivatives
of the CDFs for independent unit uniform times.
-/

def earlyMean := ∫ x in (0 : ℝ)..1, x * (2 * (1 - x))

theorem finish_gap :
    earlyMean = 1/3 ∧ risingMoment 1 = 2/3 ∧
    risingMoment 1 - earlyMean = 1/3 := by
  have he : earlyMean = 1/3 := by
    unfold earlyMean
    have hex : ∀ x : ℝ, x * (2 * (1 - x)) = 2*x - 2*x^2 :=
      fun x => by ring
    simp_rw [hex]
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [he, rising_summaries.1]
  norm_num

/-!
## 39. The normal curve

A sensor returns errors of both signs. A model symmetric about zero treats
equally large positive and negative errors alike. The normal curve adds a
specific rule for how quickly the density falls as the error moves away from its
center.

Define ϕ(x) = e^(−x²/2)/√2π on the entire real line. The standard normal CDF is
Φ(t) = ∫\_(−∞)ᵗϕ(x) dx. A normal density with location μ and scale σ > 0 is
g\_(μ,σ)(x) = ϕ((x − μ)/σ)/σ. A standardized reading z = (x − μ)/σ expresses
displacement from the center in units of scale.

We will prove normalization and compute moments without a table of numerical
values. The first calculation uses the double integral of a nonnegative function
and polar coordinates. In coordinates x = r cos θ, y = r sin θ, a small radial
step dr sweeps a sector of arc length r dθ, giving the area element r dr dθ.

Scope. Normal densities on the whole line. The location is real and the scale
positive.
-/

/-!
Theorem. The constant under the square root. Show that ϕ is everywhere positive
and ∫\_(ℝ)ϕ(x) dx = 1.

Proof. Write I = ∫\_(ℝ)e^(−x²/2) dx. Squaring and using the product integral for
nonnegative functions turns I² into an integral of e^(−(x² + y²)/2) over the
plane. In polar coordinates this becomes I² = ∫₀^(2π) ∫₀^(∞)re^(−r²/2) dr dθ =
2π. Indeed, −e^(−r²/2) rises from −1 to zero, and its derivative is the inner
integrand. This calculation also establishes finiteness. The positive root gives
I = √2π, so division by this constant normalizes the curve. Positivity follows
from the numerator and denominator separately.

Reading note. Lean invokes the Gaussian integral with coefficient 1/2. Its
library proof supplies the analytic change of variables.
-/

def bell (x : ℝ) :=
  Real.exp (-(1/2 : ℝ) * x^2) / Real.sqrt (2 * Real.pi)

theorem bell_law :
    (∀ x, 0 < bell x) ∧ (∫ x : ℝ, bell x) = 1 := by
  have hc : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  constructor
  · intro x
    exact div_pos (Real.exp_pos _) hc
  · unfold bell
    rw [integral_div, integral_gaussian,
      show Real.pi / (1 / 2) = 2 * Real.pi by ring, div_self hc.ne']

/-!
Lemma. Every polynomial moment exists. For every nonnegative integer n, the
function x↦xⁿϕ(x) is absolutely integrable over the real line.

Proof. On a bounded interval the function is continuous. For |x| ≥ 1, the
exponential series at x²/2 bounds e^(x²/2) below by its term of order n + 1.
Taking reciprocals gives |x|ⁿe^(−x²/2) ≤ 2^(n + 1)(n + 1)! |x|^(−n − 2). The
exponent on the right is at most −2, so both tails have finite area. The
positive normalizing constant does not affect convergence. This proves absolute
integrability for every stated order.

Reading note. This check makes later subtractions of integrals legitimate. Lean
specializes a more general integrability result for real powers to a natural
exponent.
-/

lemma bell_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x^n * bell x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq
    (b := (1/2 : ℝ)) (by norm_num) (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  simpa only [Real.rpow_natCast, bell, ← mul_div_assoc]
    using h.div_const (Real.sqrt (2 * Real.pi))

/-!
Theorem. Reflecting a tail. Prove that ϕ(−x) = ϕ(x) and that Φ(−x) = 1 − Φ(x)
for every real x.

Proof. The square of −x is x², making the two values of the density equal. In
the area to the left of −x, substitute u = −t. This exchanges the direction of
integration and takes the left region to the right of x, Φ(−x) = ∫ₓ^(∞)ϕ(−u) du
= ∫ₓ^(∞)ϕ(u) du. The two regions split the full unit area. The shared boundary
point has zero mass. Subtracting the left area Φ(x) from one yields the right
area.

Reading note. The CDF has a reflection identity involving the complement. It is
the density itself that takes equal values at opposite arguments.
-/

def bellCDF (x : ℝ) := ∫ t in Set.Iic x, bell t

theorem bell_reflect (x : ℝ) :
    bell (-x) = bell x ∧ bellCDF (-x) = 1 - bellCDF x := by
  have he : ∀ t, bell (-t) = bell t :=
    fun t => by simp only [bell, neg_sq]
  have hi : Integrable bell := by simpa using bell_integrable 0
  have hs := integral_add_compl (s := Set.Iic x) measurableSet_Iic hi
  rw [Set.compl_Iic, bell_law.2] at hs
  refine ⟨he x, ?_⟩
  unfold bellCDF
  rw [← integral_comp_neg_Ioi x bell]
  simp_rw [he]
  linarith

/-!
Example. Splitting at the center. Show that a standard normal reading is at or
below zero with probability 1/2.

Proof. Use the reflection identity at the one point that stays fixed under
reflection. Since −0 = 0, the equation becomes Φ(0) = 1 − Φ(0). Adding Φ(0) to
both sides gives 2Φ(0) = 1. Division by two gives the desired probability. In
particular zero is a median. The calculation never needs an elementary
antiderivative of the density.

Reading note. This is a useful check on a numerical CDF routine. The value at
zero is exact by symmetry even when the remaining entries are calculated by
approximation.
-/

theorem bell_median : bellCDF 0 = 1 / 2 := by
  have h := (bell_reflect 0).2
  rw [neg_zero] at h
  linarith

/-!
Theorem. How the bell slopes. Show that the derivative of the standard normal
density at any real x equals −xϕ(x).

Proof. Differentiate the exponent first. The derivative of −x²/2 is −x. The
chain rule says the derivative of its exponential is the same exponential
multiplied by this inner derivative. The denominator is independent of x, so
ϕ′(x) = ((e^(−x²/2)(−x))/(√2π)) = −xϕ(x). Since the density is positive, the
sign of the slope follows the sign of −x. The curve rises up to zero and falls
after zero. Precisely at zero the slope vanishes.

Reading note. Expressing the derivative in terms of the density makes a moment
integral accessible by integration by parts.
-/

theorem bell_deriv (x : ℝ) :
    HasDerivAt bell (-x * bell x) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).const_mul
    (-(1/2 : ℝ))).exp).div_const (Real.sqrt (2 * Real.pi))
  unfold bell
  convert h using 1
  norm_num
  ring

/-!
Exercise. Is the median also the mean?. Evaluate the first moment of a standard
normal variable and compare it with the median found above.

Hint. Reflect the integral of xϕ(x) using x↦−x. Check absolute integrability
before cancelling.

Solution. The integrability lemma at order one ensures the mean m = ∫\_(ℝ)xϕ(x)
dx is well defined. Reflection preserves length on the real line and changes the
sign of x, while leaving the density unchanged. Consequently m = ∫\_(ℝ)(−x)ϕ(−x)
dx = −∫\_(ℝ)xϕ(x) dx = −m. The only real number equal to its negative is zero.
This agrees with the median.

Reading note. Symmetry alone would allow an undefined mean if the two tails each
carried an infinite first absolute moment. Existence was a separate step.
-/

theorem bell_mean :
    Integrable (fun x : ℝ => x * bell x) ∧
    (∫ x : ℝ, x * bell x) = 0 := by
  refine ⟨by simpa using bell_integrable 1, ?_⟩
  have h := integral_neg_eq_self (fun x : ℝ => x * bell x) volume
  simp only [fun t => (bell_reflect t).1, neg_mul, integral_neg] at h
  linarith

/-!
Exercise. The unit variance. Prove that the second moment of the standard normal
law is one. Since its mean is zero, this is its variance.

Hint. Differentiate xϕ(x), then integrate the derivative over the whole line.

Solution. The product rule and the slope formula give (xϕ(x))′ = ϕ(x) − x²ϕ(x).
Each term on the right is absolutely integrable. The boundary expression xϕ(x)
tends to zero at both ends by the exponential estimate used for the first
moment. 0 = ∫\_(ℝ)(ϕ(x) − x²ϕ(x)) dx = 1 − E\[X²\]. Rearrangement gives E\[X²\] = 1.
Centering at the already established mean of zero leaves this square unchanged.

Reading note. Lean uses a whole-line fundamental theorem for an integrable
function with integrable derivative. These hypotheses justify the vanishing
boundary contribution.
-/

theorem bell_second : (∫ x : ℝ, x^2 * bell x) = 1 := by
  have h0 : Integrable bell := by simpa using bell_integrable 0
  have h2 := bell_integrable 2
  have hd : ∀ x : ℝ, HasDerivAt (fun u => u * bell u)
      (bell x - x^2 * bell x) x := by
    intro x
    convert (hasDerivAt_id' x).fun_mul (bell_deriv x) using 1
    ring
  have h := integral_eq_zero_of_hasDerivAt_of_integrable
    (f' := fun x => bell x - x^2 * bell x) hd
    (h0.sub h2) bell_mean.1
  rw [integral_sub h0 h2, bell_law.2] at h
  linarith

/-!
Theorem. Changing the center and scale. For any real μ and σ > 0, show that
g\_(μ,σ)(x) = ϕ((x − μ)/σ)/σ is positive everywhere and has total mass one.

Proof. Both the standard density and the scale are positive. Translation y = x −
μ preserves length, while rescaling z = y/σ gives dy = σ dz. Since the scale is
positive, the orientation is preserved. Thus ∫\_(ℝ)g\_(μ,σ)(x) dx =
(1/σ)∫\_(ℝ)ϕ(z)σ dz = 1. The same factor that stretches the horizontal axis must
divide the vertical height. The change in area from one operation cancels the
other exactly.

Reading note. A general change of variables uses an absolute value for the
scale. The positive-scale convention lets us remove it here.
-/

def shiftedBell (m s x : ℝ) := bell ((x - m) / s) / s

theorem shifted_bell_law (m s : ℝ) (hs : 0 < s) :
    (∀ x, 0 < shiftedBell m s x) ∧
    (∫ x : ℝ, shiftedBell m s x) = 1 := by
  refine ⟨fun x => div_pos (bell_law.1 _) hs, ?_⟩
  unfold shiftedBell
  rw [integral_div,
    integral_sub_right_eq_self (fun y : ℝ => bell (y/s)) m,
    Measure.integral_comp_div bell s, abs_of_pos hs, smul_eq_mul,
    bell_law.2, mul_one, div_self hs.ne']

/-!
Theorem. Standardizing an interval. Show that integrating g\_(μ,σ) from a to b
with σ > 0 gives the standard normal area from (a − μ)/σ to (b − μ)/σ.

Proof. Follow both endpoints through the two changes of coordinate. Translation
subtracts the same μ from each. Dividing by the positive scale preserves the
order of the endpoints. The differential supplies a compensating factor σ, hence
∫\_(a)^(b)g\_(μ,σ)(x) dx = ∫\_((a − μ)/σ)^((b − μ)/σ)ϕ(z) dz. With a ≤ b the
integrals represent probabilities. With reversed endpoints both oriented
integrals change sign together.

Reading note. Shifting and scaling the limits in different ways would spoil this
identity. Work out the two standardized endpoints before consulting a CDF table.
-/

theorem bell_window (m s a b : ℝ) (hs : 0 < s) :
    (∫ x in a..b, shiftedBell m s x) =
    ∫ z in ((a-m)/s)..((b-m)/s), bell z := by
  unfold shiftedBell
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => bell (y/s)) m,
    intervalIntegral.integral_comp_div bell hs.ne', smul_eq_mul,
    mul_div_cancel_left₀ _ hs.ne']

/-!
Example. A sensor with an offset. A sensor reading has normal density with
location 20 and scale 3. Express the probability of falling between 14 and 23 as
a standard normal integral.

Proof. The lower endpoint lies 14 − 20 = −6 units from the center. Dividing by
the scale turns this into a standardized value of −2. The upper endpoint lies 23
− 20 = 3 units above the center, corresponding to 1. P(14 < X ≤ 23) =
∫₁₄²³g\_(20,3)(x) dx = ∫\_(−2)¹ϕ(z) dz. The positive scale ensures the ordered
window remains ordered. The standardized interval includes more of the negative
half of the curve than of the positive half.

Reading note. An exact integral is often a useful answer. It keeps the model and
the endpoints explicit until a particular numerical tolerance is chosen.
-/

theorem sensor_window :
    (∫ x in (14 : ℝ)..23, shiftedBell 20 3 x) =
    ∫ z in (-2 : ℝ)..1, bell z := by
  rw [bell_window 20 3 14 23 (by norm_num)]
  norm_num

/-!
Workshop. Exponential weighting of errors. For a standard normal X, evaluate the
moment generating function E\[e^(tX)\] for every real t.

Hint. Complete the square in tx − x²/2. Identify a translate of a density inside
the integral.

Solution. Combine the two exponentials. The identity tx − x²/2 = t²/2 − (x −
t)²/2 gives the factorization eᵗˣϕ(x) = e^(t²/2)ϕ(x − t). The first factor is
independent of x. The second is a translated standard density and has integral
one. Therefore the weighted integral exists at every real t and equals e^(t²/2).

Reading note. Completing the square has a probabilistic interpretation. After
dividing the weighted density by its total mass, what remains is the same bell
shifted by t.
-/

theorem bell_mgf (t : ℝ) :
    (∫ x : ℝ, Real.exp (t*x) * bell x) = Real.exp (t^2 / 2) := by
  have he : ∀ x : ℝ, Real.exp (t*x) * bell x =
      Real.exp (t^2/2) * bell (x-t) := by
    intro x
    unfold bell
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self bell,
    bell_law.2, mul_one]

/-!
## 40. The gamma family

The exponential density puts its highest values close to zero. A process that
takes several stages to complete may have a much smaller chance of finishing
immediately. Multiplying the exponential curve by a positive power of time gives
a way to model that delay.

For a shape parameter α > 0 define Euler’s gamma integral Γ(α) = ∫₀^(∞)e⁻ˣx^(α −
1) dx. The unit-rate gamma model has density g\_(α)(x) = e⁻ˣx^(α − 1)/Γ(α) on x >
0, with zero mass elsewhere. The familiar unit-rate exponential occurs at shape
one. Positive real powers of a positive base are interpreted through x^(s) =
e^(s log x).

We will see how to compute an entire range of moments with one integral.
Negative orders are especially informative because they give high weight to
observations close to zero. Lean uses real exponents for these moments and
natural exponents for ordinary polynomial powers.

Scope. Positive gamma shapes at unit rate. Integrals use the open positive ray.
-/

/-!
Lemma. Convergence at both ends. For every α > 0, show that e⁻ˣx^(α − 1) is
integrable over x > 0 and its integral Γ(α) is strictly positive.

Proof. On 0 < x ≤ 1 the integrand is at most x^(α − 1). This power has integral
1/α there because its exponent exceeds −1. For the other end, choose a positive
integer n > α. The exponential series gives eˣ ≥ xⁿ/n! for x ≥ 1. Thus e⁻ˣx^(α −
1) ≤ n! x^(α − 1 − n). The exponent on the right is strictly less than −1, so
the tail converges. Finally the integrand is continuous and positive on \[1,2\],
hence contributes strictly positive area.

Reading note. The two estimates address different risks. Rapid decay at infinity
alone cannot settle integrability at zero.
-/

lemma gamma_kernel (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x^(a-1))
      (Set.Ioi 0) volume ∧ 0 < Real.Gamma a :=
  ⟨Real.GammaIntegral_convergent ha, Real.Gamma_pos_of_pos ha⟩

/-!
Theorem. Normalizing the gamma density. Show that g\_(α)(x) is positive on the
positive ray and has total integral one whenever α > 0.

Proof. The exponential and the real power are both positive for x > 0. By the
convergence lemma the denominator is finite and strictly positive. Dividing by
it therefore preserves the sign. Since the denominator is independent of the
integration variable, ∫₀^(∞)g\_(α)(x) dx = ((∫₀^(∞)e⁻ˣx^(α − 1) dx)/(Γ(α))) = 1.
The last equality uses the defining integral of the gamma function and its
nonzero value. In particular we may use the density to take weighted averages.

Reading note. When the shape is between zero and one, the height grows without
bound near zero. The first estimate in the convergence proof explains why its
area remains finite.
-/

def gammaHeight (a x : ℝ) :=
  Real.exp (-x) * x^(a-1) / Real.Gamma a

theorem gamma_law (a : ℝ) (ha : 0 < a) :
    (∀ x ∈ Set.Ioi (0 : ℝ), 0 < gammaHeight a x) ∧
    (∫ x in Set.Ioi (0 : ℝ), gammaHeight a x) = 1 := by
  have hp := (gamma_kernel a ha).2
  constructor
  · intro x hx
    exact div_pos (mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos hx _)) hp
  · unfold gammaHeight
    rw [integral_div, ← Real.Gamma_eq_integral ha, div_self hp.ne']

/-!
Theorem. A shift in the shape computes moments. For real s with α + s > 0 and α
> 0, show that the moment of order s of a gamma variable with shape α equals Γ(α
+ s)/Γ(α) and is positive.

Proof. Multiply the density by x^(s). For x > 0 the product rule for real powers
gives x^(s)x^(α − 1) = x^(α + s − 1). Hence E\[X^(s)\] = (1/(Γ(α)))∫₀^(∞)e⁻ˣx^(α +
s − 1) dx. This is precisely the gamma integral with its argument shifted by s.
Its convergence follows from the condition on α + s. Both gamma factors are
positive, so their ratio is positive.

Reading note. Integer orders, square roots and some reciprocal powers all use
this same computation. Keep the two shape parameters separate until after
evaluating the integral.
-/

def gammaMoment (a s : ℝ) :=
  ∫ x in Set.Ioi (0 : ℝ), x^s * gammaHeight a x

theorem gamma_moment (a s : ℝ) (ha : 0 < a) (hs : 0 < a+s) :
    gammaMoment a s = Real.Gamma (a+s) / Real.Gamma a ∧
    0 < gammaMoment a s := by
  have he : gammaMoment a s = Real.Gamma (a+s) / Real.Gamma a := by
    rw [Real.Gamma_eq_integral hs, ← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 0 < x at hx
    dsimp [gammaHeight]
    rw [show a+s-1 = s+(a-1) by ring, Real.rpow_add hx]
    ring
  exact ⟨he, he.symm ▸ div_pos (Real.Gamma_pos_of_pos hs)
    (Real.Gamma_pos_of_pos ha)⟩

/-!
Lemma. Advancing the shape by one. Prove Γ(α + 1) = αΓ(α) for every α > 0.

Proof. In the integral of e⁻ˣx^(α), differentiate x^(α) and integrate e⁻ˣ. For 0
< δ < B, integration by parts gives ∫\_(δ)^(B)e⁻ˣx^(α) dx = \[−e⁻ˣx^(α)\]\_(δ)^(B) +
α∫\_(δ)^(B)e⁻ˣx^(α − 1) dx. The lower boundary term tends to zero as δ decreases
to zero because α > 0. At the upper boundary, choose an integer n > α and use
B^(α)e^(−B) ≤ n!B^(α − n), which tends to zero. Both integrals converge by the
kernel lemma. Taking the two limits proves the formula.

Reading note. Lean applies the library recurrence on positive arguments. At
integer shapes, repeating this step reduces the gamma integral to a factorial.
-/

lemma gamma_step (a : ℝ) (ha : 0 < a) :
    Real.Gamma (a + 1) = a * Real.Gamma a :=
  Real.Gamma_add_one ha.ne'

/-!
Example. Two successive shapes. Write down explicit unit-rate gamma density
formulas for shapes two and three on the positive ray.

Proof. The base integral Γ(1) = ∫₀^(∞)e⁻ˣ dx is one. The recurrence then gives
Γ(2) = 1⋅Γ(1) = 1 and Γ(3) = 2⋅Γ(2) = 2. Inserting these normalizers and
reducing the powers gives g₂(x) = e⁻ˣx, g₃(x) = ((e⁻ˣx²)/2). Each step
introduces another power of time in the numerator. The normalizing constant
changes along with it. These particular integer-shape gamma distributions are
also called Erlang distributions.

Reading note. The ratio g₃(x)/g₂(x) = x/2 tells us where the curves cross for
positive x. To the left of two, the smaller shape has the higher density.
-/

theorem gamma_two_three (x : ℝ) :
    gammaHeight 2 x = Real.exp (-x) * x ∧
    gammaHeight 3 x = Real.exp (-x) * x^2 / 2 := by
  norm_num [gammaHeight, Real.rpow_two]

/-!
Exercise. When mean and variance coincide. Compute the first and second raw
moments for a positive shape α. Show that their variance combination E\[X²\] −
E\[X\]² equals α.

Hint. Apply the shape recurrence once to the first moment and twice to the
second.

Solution. The shift formula at order one gives Γ(α + 1)/Γ(α) = α. At order two
the recurrence first takes the numerator down to (α + 1)Γ(α + 1) and then to (α
+ 1)αΓ(α). The nonzero factor Γ(α) cancels. E\[X²\] − E\[X\]² = (α + 1)α − α² = α.
The variance and the mean have equal numerical values here because the time
scale has been fixed. Rescaling the unit of time changes the two summaries
differently.

Reading note. The order-two input to the moment function is a real exponent,
which agrees with an ordinary square on the positive ray.
-/

theorem gamma_summaries (a : ℝ) (ha : 0 < a) :
    gammaMoment a 1 = a ∧ gammaMoment a 2 = (a+1)*a ∧
    gammaMoment a 2 - gammaMoment a 1 ^ 2 = a := by
  have hp := (gamma_kernel a ha).2.ne'
  have h1 := (gamma_moment a 1 ha (by linarith)).1
  have h2 := (gamma_moment a 2 ha (by linarith)).1
  rw [gamma_step a ha, mul_div_cancel_right₀ _ hp] at h1
  rw [show a+2 = a+1+1 by ring, gamma_step _ (by linarith),
    gamma_step a ha, ← mul_assoc, mul_div_cancel_right₀ _ hp] at h2
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  ring

/-!
Exercise. The expected reciprocal. For α > 1 compute the average reciprocal
E\[X⁻¹\] of a unit-rate gamma variable.

Hint. Shift the shape down one unit. Apply the recurrence starting at that
smaller shape.

Solution. The condition α > 1 ensures α − 1 > 0, so the order −1 moment is
within range. The moment formula gives Γ(α − 1)/Γ(α). Now use the recurrence in
the denominator, E\[X⁻¹\] = ((Γ(α − 1))/((α − 1)Γ(α − 1))) = (1/(α − 1)). The
gamma factor cancelled here is positive at the reduced shape. This accounts for
the stricter lower bound on the shape than for the ordinary mean.

Reading note. The reciprocal of the mean would give 1/α. Averaging a nonlinear
function requires applying it to observations before averaging.
-/

theorem gamma_reciprocal (a : ℝ) (ha : 1 < a) :
    gammaMoment a (-1) = 1 / (a - 1) := by
  have h : 0 < a-1 := by linarith
  have hp := (gamma_kernel _ h).2.ne'
  have he := gamma_step (a-1) h
  rw [sub_add_cancel] at he
  rw [(gamma_moment a (-1) (by linarith) (by linarith)).1,
    ← sub_eq_add_neg, he]
  field_simp

/-!
Workshop. A two-stage deadline. A time to completion has the unit-rate shape-two
gamma density. Prove that the chance of waiting beyond a nonnegative deadline t
is (1 + t)e⁻ᵗ.

Hint. Look for an antiderivative of xe⁻ˣ of the form (a + bx)e⁻ˣ.

Solution. Differentiate G(x) = −(1 + x)e⁻ˣ. The product rule gives −e⁻ˣ + (1 +
x)e⁻ˣ = xe⁻ˣ, exactly the shape-two density. Integrating from t to a finite
deadline B gives G(B) − G(t). Both e^(−B) and Be^(−B) vanish at infinity, for
example by comparison with the quadratic term of e^(B). Therefore G(B) tends to
zero, leaving −G(t) = (1 + t)e⁻ᵗ.

Reading note. The extra factor 1 + t distinguishes this survival curve from the
unit-rate exponential. The problem assumes a shape-two model for total time.
-/

theorem gamma_two_tail (t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Set.Ioi t, gammaHeight 2 x) =
    (1+t)*Real.exp (-t) := by
  let G := fun x : ℝ => -((1+x)*Real.exp (-x))
  have hd : ∀ x ∈ Set.Ici t, HasDerivAt G (gammaHeight 2 x) x := by
    intro x _
    have hi := hasDerivAt_id' x
    rw [(gamma_two_three x).1]
    convert ((hi.const_add 1).fun_mul hi.neg.exp).neg using 1
    simp only [Pi.neg_apply]
    ring
  have hl : Tendsto G atTop (𝓝 0) := by
    simpa [G, add_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).neg
  have hp : ∀ x ∈ Set.Ioi t, 0 ≤ gammaHeight 2 x :=
    fun x hx => ((gamma_law 2 (by norm_num)).1 x (ht.trans_lt hx)).le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  simp [G]

/-!
## 41. Bounding rare events

A queue manager knows the mean delay but has no reliable histogram. Can a single
number limit the fraction of exceptionally long waits? A large delay consumes
part of a fixed average. If too many delays cross a threshold, their
contribution alone exceeds that average.

For a threshold a > 0, write P(X ≥ a) for the total weight of outcomes with X(i)
≥ a. We include equality at the boundary. For a real center c, the two-sided
event |X − c| ≥ a can be treated by looking at a nonnegative squared distance.

First we prove a one-sided estimate for nonnegative variables. Then we square a
centered variable to obtain a two-sided estimate that also works for signed
measurements. Finally we test how much these inequalities can tell us with
limited data.

Scope. Finite laws, inclusive thresholds and strictly positive tolerances.
-/

/-!
Lemma. Comparing averages. If X(i) ≤ Y(i) for every outcome i, show that E\[X\] ≤
E\[Y\].

Proof. Fix one outcome. Multiplication by wᵢ preserves the inequality since wᵢ ≥
0. The new terms satisfy wᵢX(i) ≤ wᵢY(i). Sum these inequalities over the common
outcome space. ∑\[i\] wᵢX(i) ≤ ∑\[i\] wᵢY(i). The two sums are exactly the stated
means. The signs of the payoffs themselves were immaterial, since the sign
restriction applies only to the common multiplier.

Reading note. A pointwise comparison can be easier to establish than a
comparison of distributions. Here it immediately gives a comparison of means.
-/

lemma avgMono (m : Law Ω) (X Y : Ω → ℝ) (h : ∀ i, X i ≤ Y i) :
    m.avg X ≤ m.avg Y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (m.pos i)

/-!
Theorem. Markov's inequality. If X(i) ≥ 0 for every outcome and a > 0, then P(X
≥ a) ≤ E\[X\]/a.

Proof. On the threshold event, replace the actual value of X by a. Off that
event, replace it by zero. Neither replacement increases the value. Thus a1\_(\{X
≥ a\}) ≤ X pointwise. Averaging the lower variable gives aP(X ≥ a), bounded above
by E\[X\]. Divide by a > 0. Lean implements the two comparisons directly inside
the weighted sum after clearing that denominator.

Reading note. A negative value outside the event could offset large positive
values. Nonnegativity prevents such cancellation.
-/

def Law.tail (m : Law Ω) (X : Ω → ℝ) (a : ℝ) :=
  m.pr (univ.filter fun i => a ≤ X i)

theorem markovBound (m : Law Ω) (X : Ω → ℝ) (h : ∀ i, 0 ≤ X i)
    {a : ℝ} (ha : 0 < a) : m.tail X a ≤ m.avg X / a := by
  apply (le_div_iff₀ ha).2
  unfold Law.tail Law.pr Law.avg
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · next hi => exact mul_le_mul_of_nonneg_left hi (m.pos i)
  · exact mul_nonneg (m.pos i) (h i)

/-!
Theorem. Chebyshev's inequality. For any finite real variable X with mean μ and
any a > 0, P(|X − μ| ≥ a) ≤ V(X)/a².

Proof. Use Y = (X − μ)². This variable is nonnegative even if X can have either
sign. Because a and the absolute deviation are nonnegative, the event |X − μ| ≥
a is exactly Y ≥ a². Apply Markov’s inequality with threshold a² > 0. By
definition, E\[Y\] = V(X). Substituting these identities gives the stated
two-sided estimate.

Reading note. The mean must be the same center as the one used in the variance.
A different center calls for its own mean squared error.
-/

def Law.dev (m : Law Ω) (X : Ω → ℝ) (c a : ℝ) :=
  m.pr (univ.filter fun i => a ≤ |X i - c|)

theorem cheb (m : Law Ω) (X : Ω → ℝ) {a : ℝ} (ha : 0 < a) :
    m.dev X (m.avg X) a ≤ m.variance X / a^2 := by
  have E : m.dev X (m.avg X) a =
      m.tail (fun i => (X i - m.avg X)^2) (a^2) := by
    unfold Law.dev Law.tail
    simp_rw [sq_le_sq, abs_of_pos ha]
  rw [E]
  exact markovBound m _ (fun i => sq_nonneg _) (sq_pos_of_pos ha)

/-!
Example. A long wait. A nonnegative delay X has mean three minutes. Bound the
probability that a customer waits at least twelve minutes.

Proof. A delay of at least twelve minutes contributes at least twelve times its
probability weight to the total average. All shorter waits make nonnegative
contributions. By Markov’s inequality, P(X ≥ 12) ≤ ((E\[X\])/12) = (3/12) = (1/4).
This is an upper bound on the fraction of customers with long waits. The actual
fraction depends on the distribution of delays inside and outside that event.

Reading note. Keeping the mean and threshold in the same unit makes their ratio
dimensionless, as a probability bound should be.
-/

theorem queueDelay (m : Law Ω) (X : Ω → ℝ) (h : ∀ i, 0 ≤ X i)
    (e : m.avg X = 3) : m.tail X 12 ≤ 1/4 := by
  have b := markovBound m X h (show (0:ℝ) < 12 by norm_num)
  rw [e] at b
  linarith

/-!
Exercise. Attaining the bound. A queue has delay 12 with probability 1/4 and
delay zero otherwise. Compute the probability of waiting at least twelve minutes
and compare with the preceding estimate.

Hint. Check whether the endpoint is included in the tail.

Solution. The threshold event contains the twelve-minute outcome itself. Its
complement consists of the zero-minute outcome, so the probability is 1/4. The
weighted mean is (1/4)12 + (3/4)0 = 3. Hence the bound in the previous example
is attained. At both possible delays the lower variable used in the Markov proof
equals the actual delay. This explains why there is no slack in this case.

Reading note. The Lean declaration verifies the threshold probability. The next
calculation records the mean separately.
-/

theorem tightTail :
    (coin (1/4) (by norm_num) (by norm_num)).tail
      (fun b => if b then 12 else 0) 12 = 1/4 := by
  norm_num [Law.tail, Law.pr, coin, sum_filter]

/-!
Example. Checking the mean of the extremizer. Verify the mean of the delay
taking value 12 with probability 1/4 and zero otherwise.

Proof. The two possible delays are associated to the two Boolean outcomes. The
positive-delay outcome contributes one quarter of twelve minutes to the weighted
sum. The second contributes zero regardless of its probability. E\[X\] = 12((1/4))
+ 0((3/4)) = 3. This confirms that the distribution used to attain the bound
belongs to the class of delays with the stipulated mean. Without this check a
large tail probability alone would not demonstrate sharpness.

Reading note. An extremal example needs both feasibility and attainment. The two
adjacent declarations separate those checks.
-/

theorem extremalDelay :
    (coin (1/4) (by norm_num) (by norm_num)).avg
      (fun b => if b then 12 else 0) = 3 := by
  norm_num [Law.avg, coin]

/-!
Exercise. The square of a mean. Prove (E\[X\])² ≤ E\[X²\] for a finite real
variable.

Hint. Identify the difference of the right and left sides.

Solution. By the second moment formula, the difference E\[X²\] − (E\[X\])² is the
variance of X. It is a weighted average of squared deviations and therefore
nonnegative. Transposing the square of the mean yields the desired comparison.
The proof uses no positivity of X itself. Squaring occurs before averaging on
the right, which is exactly what makes the variance identity applicable.

Reading note. This is the special case of the convexity inequality for the
function x↦x².
-/

theorem rms (m : Law Ω) (X : Ω → ℝ) :
    m.avg X ^ 2 ≤ m.avg (fun i => X i ^ 2) := by
  have h := spreadPos m X
  rw [secondMoment] at h
  linarith

/-!
Workshop. A tolerance guarantee. The variance of a sensor reading is at most 9.
Bound the probability of being at least 15 units from its own mean.

Hint. Use the squared tolerance to match the units of the variance.

Solution. Let μ denote the reading’s mean. The threshold concerns an absolute
deviation, so both signs of error must be included. Chebyshev’s inequality gives
P(|X − μ| ≥ 15) ≤ ((V(X))/(15²)) ≤ (9/225) = (1/25). The second comparison uses
the positive denominator to substitute the known upper bound on variance. No
numerical value of μ was needed.

Reading note. A sensor with a systematic bias may still stay near its own mean.
The bound is centered at that mean.
-/

theorem sensorError (m : Law Ω) (X : Ω → ℝ)
    (h : m.variance X ≤ 9) : m.dev X (m.avg X) 15 ≤ 1/25 := by
  linarith [cheb m X (show (0:ℝ) < 15 by norm_num)]

/-!
## 42. A weak law of large numbers

How large a batch of measurements should we average? Before taking a limit, we
want a guarantee for a particular batch size. The key is that correlations
determine how much averaging can reduce variance.

For a batch of size n write Sₙ = ∑\_(j = 0)^(n − 1)Xⱼ and X̅ₙ = Sₙ/n when n > 0.
The observations have common mean μ, common variance v and zero covariance
between distinct indices. The empty sum is zero. In formal definitions the
sequence extends beyond the batch, but the assumptions only concern the first n
entries.

For a fixed tolerance a > 0 we study the probability of |X̅ₙ − μ| ≥ a.
Convergence of this probability to zero for every positive tolerance is the
concentration conclusion called the weak law here. Each batch may have its own
finite experiment.

Scope. Finite batches with equal moments and zero pairwise covariance. Averages
use n > 0.
-/

/-!
Lemma. Mean of a block. For a finite batch, show E\[Sₙ\] = ∑\_(j < n)E\[Xⱼ\],
including n = 0.

Proof. Expand the left side over outcomes. At each outcome distribute its weight
over the observations. Now the sum has one index for outcomes and another for
positions within the batch. Interchange the order. E\[Sₙ\] = ∑\[i\] ∑\[j < n\] wᵢXⱼ(i)
= ∑\[j < n\] ∑\[i\] wᵢXⱼ(i). The last inner sum is E\[Xⱼ\]. With no observations both
descriptions produce zero. No assumptions on means or covariances were required.

Reading note. The subscript j < n means 0 ≤ j < n throughout. This matters when
adding one last observation to a block.
-/

def partialSum (X : ℕ → Ω → ℝ) (n : ℕ) (i : Ω) :=
  ∑ j ∈ range n, X j i

lemma sumMean (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) :
    m.avg (partialSum X n) = ∑ j ∈ range n, m.avg (X j) := by
  simp only [partialSum, Law.avg, mul_sum]
  rw [sum_comm]

/-!
Lemma. Covariance of a block. For any real variable Y on the same experiment,
C(Sₙ,Y) = ∑\[j < n\] C(Xⱼ,Y).

Proof. Expand the covariance as E\[SₙY\] − E\[Sₙ\]E\[Y\]. The first term is the mean
of ∑\_(j < n)XⱼY by distributivity. The second is ∑\_(j < n)E\[Xⱼ\]E\[Y\] by the block
mean identity. Move each finite sum outside the mean, then combine the two sums
term by term. The difference at position j is precisely C(Xⱼ,Y). This proves the
claimed identity.

Reading note. We will take Y to be the next observation. This makes the effect
of its dependence on the existing block explicit.
-/

theorem sumCov (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (Y : Ω → ℝ) :
    m.cov (partialSum X n) Y = ∑ j ∈ range n, m.cov (X j) Y := by
  unfold Law.cov
  rw [sumMean, sum_mul, sum_sub_distrib]
  congr 1
  simp only [partialSum, Law.avg, sum_mul, mul_sum]
  rw [sum_comm]

/-!
Theorem. Variance accumulates linearly. If the first n variables have common
variance v and C(Xⱼ,Xₖ) = 0 for j < k < n, then V(Sₙ) = nv.

Proof. Use induction. The empty sum is constantly zero and has variance zero. At
the next step write S\_(n + 1) = Sₙ + Xₙ. The covariance of Sₙ with Xₙ is a sum
of n zero covariances by the previous lemma. The sum formula now gives V(S\_(n +
1)) = V(Sₙ) + V(Xₙ) + 2⋅0 = nv + v. This is (n + 1)v. The induction hypothesis
uses exactly the assumptions restricted to the shorter block.

Reading note. Equal means play no role in this calculation.
-/

theorem riskBlock (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0) :
    m.variance (partialSum X n) = n * v := by
  induction n with
  | zero => simp [partialSum, secondMoment, avgConst, sumMean]
  | succ n ih =>
    have e : partialSum X (n+1) =
        fun i => partialSum X n i + X n i := by
      funext i; simp [partialSum, sum_range_succ]
    have z : m.cov (partialSum X n) (X n) = 0 := by
      rw [sumCov]
      exact sum_eq_zero fun j h => C j n (mem_range.mp h) (by omega)
    rw [e, riskSum, z, V n (by omega),
      ih (fun j h => V j (by omega))
        (fun j k h t => C j k h (by omega))]
    push_cast
    ring

/-!
Theorem. The average is unbiased. For n > 0, if each of the first n observations
has mean μ, show that E\[X̅ₙ\] = μ.

Proof. The block mean identity and the common-mean assumption give E\[Sₙ\] = ∑\_(j
< n)μ = nμ. The sample average multiplies the block by the fixed real scalar
1/n. By linearity its expectation is E\[X̅ₙ\] = (1/n)E\[Sₙ\] = (1/n)nμ = μ. The
cancellation uses n > 0. No assumptions about the relationships among
observations were used, only their separate means.

Reading note. Unbiasedness concerns the center of the sample average. It tells
us nothing by itself about the size of the fluctuations.
-/

def sampleAvg (X : ℕ → Ω → ℝ) (n : ℕ) (i : Ω) :=
  (n : ℝ)⁻¹ * partialSum X n i

theorem unbiased (m : Law Ω) (X : ℕ → Ω → ℝ) {n : ℕ} (h : 0 < n)
    (u : ℝ) (U : ∀ j < n, m.avg (X j) = u) :
    m.avg (sampleAvg X n) = u := by
  have s : m.avg (partialSum X n) = n * u := by
    rw [sumMean, sum_congr rfl (fun j hj => U j (mem_range.mp hj))]
    simp
  unfold sampleAvg
  rw [avgScale, s, inv_mul_cancel_left₀ (by positivity)]

/-!
Theorem. Precision of the average. With common variance v and pairwise zero
covariance, a batch of n > 0 observations has V(X̅ₙ) = v/n.

Proof. Apply the variance scaling rule with factor 1/n to the sum. The block
variance is nv, so V(X̅ₙ) = (1/n)²nv = v/n. The cancellation uses a positive
sample size. Lean also checks the totalized identity at n = 0, where both
expressions evaluate to zero by the formal division convention. That boundary
value is excluded from the interpretation as a sample average.

Reading note. The factor multiplying a variance is the square of the scale. This
is the source of the reduction after the linear growth of the block variance.
-/

theorem meanRisk (m : Law Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (v : ℝ)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0) :
    m.variance (sampleAvg X n) = v / n := by
  have h := affineRisk m (partialSum X n) (n : ℝ)⁻¹ 0
  simp only [add_zero] at h
  unfold sampleAvg
  rw [h, riskBlock m X n v V C]
  by_cases hn : n = 0
  · simp [hn]
  · field_simp

/-!
Theorem. An explicit finite guarantee. Under the common mean μ, common variance
v and zero pairwise covariance assumptions, for n > 0 and a > 0, P(|X̅ₙ − μ| ≥
a) ≤ (v/(a²n)).

Proof. Apply Chebyshev’s inequality to the sample average itself. Its mean is μ,
so the deviation is centered exactly where required. Its variance is v/n, giving
the upper estimate (v/n)/a². Interchanging the two positive divisors yields the
displayed expression.

Reading note. This is a guarantee for each finite experiment. We have not taken
any limit yet.
-/

theorem meanTail (m : Law Ω) (X : ℕ → Ω → ℝ) {n : ℕ} (h : 0 < n)
    (u v : ℝ) (U : ∀ j < n, m.avg (X j) = u)
    (V : ∀ j < n, m.variance (X j) = v)
    (C : ∀ j k, j < k → k < n → m.cov (X j) (X k) = 0)
    {a : ℝ} (ha : 0 < a) :
    m.dev (sampleAvg X n) u a ≤ (v / a^2) / n := by
  have b := cheb m (sampleAvg X n) ha
  rw [unbiased m X h u U, meanRisk m X n v V C, div_right_comm] at b
  exact b

/-!
Example. Two thousand observations. Evaluate the finite upper bound when v =
1/4, a = 1/20 and n = 2000.

Proof. The tolerance squared is 1/400. Dividing the variance by this number
gives (1/4)400 = 100. One final division by the sample size yields (100/2000) =
(1/20). Whenever the hypotheses of the finite guarantee hold with these
parameters, the probability of a deviation of at least 1/20 is at most 1/20. The
code evaluates the bound exactly.

Reading note. Here the numerical tolerance and the allowed probability happen to
coincide. Conceptually one measures error size and the other measures frequency.
-/

theorem batchSize : ((1/4:ℝ) / (1/20)^2) / 2000 = 1/20 := by
  norm_num

/-!
Exercise. Solving for a batch size. For positive n,a,b and real v, solve
(v/a²)/n ≤ b for n. Regard n as real for this algebraic step.

Hint. Identify the signs of all factors before clearing denominators.

Solution. Multiply the given inequality by the positive number na². It becomes v
≤ bna². Now divide by a²b > 0 to obtain v/(a²b) ≤ n. Each operation is
reversible, so the two conditions are equivalent. For a batch one selects a
positive integer satisfying this lower bound. If the threshold is fractional the
next higher integer suffices.

Reading note. This solves the inequality on our guarantee. It need not give the
smallest sample size that works for a particular distribution.
-/

theorem sufficient (v a b n : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hn : 0 < n) :
    (v / a^2) / n ≤ b ↔ v / (a^2 * b) ≤ n := by
  rw [div_le_iff₀ hn, div_le_iff₀ (sq_pos_of_pos ha),
    div_le_iff₀ (by positivity : 0 < a^2 * b)]
  ring_nf

/-!
Exercise. A second design. Find the smallest positive integer n making the upper
bound at most 1/10 when v = 2 and a = 3/10.

Hint. Compare the resulting fraction with the two integers on either side.

Solution. The design threshold is 2/((3/10)²(1/10)) = 2000/9. Since 9⋅222 = 1998
and 9⋅223 = 2007, the smallest integer at least this large is 223. The Lean
result checks that 223 reaches the threshold and every smaller natural number
falls below it, so minimality follows directly from the preceding design
equivalence.

Reading note. Rounding down would lose the promised tolerance guarantee even
though the numerical difference looks small.
-/

theorem smallestBatch :
    (2:ℝ) / ((3/10)^2 * (1/10)) ≤ 223 ∧
    ∀ n : ℕ, n < 223 → (n : ℝ) < 2 / ((3/10)^2 * (1/10)) := by
  constructor
  · norm_num
  · intro n hn
    have le : (n : ℝ) ≤ 222 := by exact_mod_cast (show n ≤ 222 by omega)
    norm_num
    linarith

/-!
Workshop. The weak law for a sequence of batches. For each n, take a finite
experiment and a batch of n variables. Assume a common mean μ and variance v
across all batches, with zero pairwise covariance within each. For every a > 0,
prove that the deviation probabilities tend to zero.

Hint. Trap the sequence between zero and a constant divided by the batch size.

Solution. Write dₙ = P(|X̅ₙ − μ| ≥ a). For all n > 0 the finite estimate gives 0
≤ dₙ ≤ (v/a²)/n. The upper sequence tends to zero because its numerator is
fixed. The squeeze theorem gives dₙ → 0. An initial value at zero cannot affect
this limit.

Reading note. No joint law across different sample sizes is needed. This
statement concerns the separate probabilities.
-/

theorem weakLaw {S : ℕ → Type} [∀ n, Fintype (S n)]
    (m : ∀ n, Law (S n)) (X : ∀ n, ℕ → S n → ℝ) (u v : ℝ)
    (U : ∀ n, ∀ j < n, (m n).avg (X n j) = u)
    (V : ∀ n, ∀ j < n, (m n).variance (X n j) = v)
    (C : ∀ n j k, j < k → k < n → (m n).cov (X n j) (X n k) = 0)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => (m n).dev (sampleAvg (X n) n) u a)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (v/a^2))
    (Eventually.of_forall fun n => massPos (m n) _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact meanTail (m n) (X n) hn u v (U n) (V n) (C n) ha

/-!
## 43. Finite Markov chains

A server may be idle or busy. Forecasting tomorrow’s load from today’s state is
convenient. When does this simplification make sense? If a busy server near the
end of a long job behaves differently from one that just started, include the
job’s age in the state.

A time-homogeneous Markov chain has a finite state set S here. Given any history
of positive probability ending at i, the probability of next visiting j is a
fixed number K(i,j). Each row of this transition matrix is a law, meaning a
nonnegative function with sum one. A starting law μ is a row vector. In Lean,
rowLaw checks the same two conditions as Law while leaving the weights separate
from the proofs.

Split tomorrow’s event by today’s state. The contribution from i to j is
μ(i)K(i,j), which vanishes if the starting state is impossible. Summing these
contributions defines the update (μK)(j). We work directly with these updates,
which let us forecast one-time distributions without enumerating paths.

Scope. Finite state space, row-vector laws and a fixed one-step transition rule.
-/

/-!
Lemma. Conservation of mass. Suppose each row of K is a law on a finite set. For
any real weights μ, the update preserves their total, even if some weights are
negative. ∑\[j\] (μK)(j) = ∑\[i\] μ(i).

Proof. Picture a table whose entry in row i and column j is the weight
transferred from i to j. Adding the column totals gives the left side. Add the
row totals instead. Since the set is finite we can exchange the sums without any
convergence assumption. ∑\[i\] ∑\[j\] μ(i)K(i,j) = ∑\[i\] μ(i)∑\[j\] K(i,j). Each inner
sum on the right is one. Multiplying by one leaves exactly the original weight
in row i.

Reading note. The calculation uses only the row totals. Nonnegativity will
matter when interpreting the entries as probabilities.
-/

def rowLaw {S : Type*} [Fintype S] (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def rowKernel {S : Type*} [Fintype S] (K : S → S → ℝ) : Prop :=
  ∀ i, rowLaw (K i)

def rowStep {S : Type*} [Fintype S] (p : S → ℝ) (K : S → S → ℝ)
    (j : S) : ℝ := ∑ i, p i * K i j

lemma rowStep_sum {S : Type*} [Fintype S] (p : S → ℝ)
    {K : S → S → ℝ} (h : rowKernel K) :
    ∑ j, rowStep p K j = ∑ i, p i := by
  unfold rowStep
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum, (h i).2, mul_one]

/-!
Theorem. Forecasts at every horizon. Start with a law μ and a transition matrix
K. Define μ₀ = μ and μ\_(n + 1) = μₙK. For every integer n ≥ 0, μₙ is a law.

Proof. Induct on the number of updates. At time zero the assertion is precisely
the assumption on the initial vector. Now suppose μₙ is a law. For each fixed
destination j the next probability is μ\_(n + 1)(j) = ∑\[i\] μₙ(i)K(i,j). Every
term multiplies a nonnegative current probability by a nonnegative transition
probability. Thus the sum is nonnegative. By conservation of mass its sum over
all destinations equals the sum of μₙ, which is one. These two properties
complete the induction.

Reading note. The proof works even if a state becomes unreachable after a single
step. Zero entries create no divisions.
-/

def rowRun {S : Type*} [Fintype S] (p : S → ℝ) (K : S → S → ℝ) :
    ℕ → S → ℝ
  | 0 => p
  | n + 1 => rowStep (rowRun p K n) K

theorem rowRun_law {S : Type*} [Fintype S] {p : S → ℝ}
    {K : S → S → ℝ} (hp : rowLaw p) (hK : rowKernel K) (n : ℕ) :
    rowLaw (rowRun p K n) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [rowRun]
    exact ⟨fun j => sum_nonneg fun i _ =>
      mul_nonneg (ih.1 i) ((hK i).1 j), (rowStep_sum _ hK).trans ih.2⟩

/-!
Theorem. Two transitions as one. For arbitrary real μ,K,L on a finite state set,
define (KL)(i,j) = ∑ₖK(i,k)L(k,j). Updating first by K, then by L, gives μ(KL).

Proof. Fix the final state j. The second update sums over intermediate states k.
Expand the first update inside it and distribute L(k,j). ((μK)L)(j) = ∑\[k\] ∑\[i\]
μ(i)K(i,k)L(k,j). Reverse the finite sums. In the sum over k, μ(i) is constant.
Factor it out and recognize (KL)(i,j) in the remaining sum. Summing over i
yields the desired entry of μ(KL). Equality at every j is equality of the two
vectors.

Reading note. In a Markov model, each intermediate state contributes an entire
route. Multiplying corresponding matrix entries would miss routes through other
states.
-/

def rowProduct {S : Type*} [Fintype S] (K L : S → S → ℝ)
    (i : S) : S → ℝ := rowStep (K i) L

theorem rowStep_assoc {S : Type*} [Fintype S] (p : S → ℝ)
    (K L : S → S → ℝ) :
    rowStep (rowStep p K) L = rowStep p (rowProduct K L) := by
  funext j
  simp only [rowProduct, rowStep, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-!
Example. A server with two states. Use 0 for idle and 1 for busy. Let a be the
probability of becoming busy from idle and b the probability of becoming idle
from busy. Verify that K is a transition matrix whenever a,b ∈ \[0,1\]. K = (1 −
a, a / b, 1 − b).

Proof. An idle server either stays idle or becomes busy. The two entries are
nonnegative because a ≤ 1 and a ≥ 0, and their sum is (1 − a) + a = 1. The busy
row uses b ≥ 0 and b ≤ 1, and its total is b + (1 − b) = 1. These checks cover
all rows because the state set contains exactly two elements. Lean represents
idle by false and busy by true. Its finite sum over booleans lists true first,
reversing the printed order but preserving the row total.

Reading note. The sum a + b may exceed one. These two probabilities refer to
different starting states.
-/

def serverK (a b : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then 1 - b else b) else (if j then a else 1 - a)

theorem serverK_valid {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : rowKernel (serverK a b) := by
  intro i
  constructor
  · intro j
    cases i <;> cases j <;> simp [serverK, ha.1, ha.2, hb.1, hb.2]
  · cases i <;> simp [serverK]

/-!
Exercise. Composing stochastic matrices. Prove that if K and L are transition
matrices on the same finite set, then KL is also a transition matrix.

Hint. Treat row i of K as a starting distribution and run one step with L.

Solution. Fix a starting state i. The row K(i,⋅) is a law because K is
stochastic. The forecast theorem says that one update of this law by L gives
another law. Its entry at j equals ∑\[k\] K(i,k)L(k,j) = (KL)(i,j). Thus every
entry of row i is nonnegative and its total is one. Since the choice of i was
arbitrary, the defining conditions hold for every row of the product.

Reading note. The matrices may differ. This is useful when the rule on weekdays
differs from the one on weekends.
-/

theorem rowProduct_valid {S : Type*} [Fintype S]
    {K L : S → S → ℝ} (hK : rowKernel K) (hL : rowKernel L) :
    rowKernel (rowProduct K L) := by
  intro i
  exact rowRun_law (hK i) hL 1

/-!
Exercise. A single number to track. Assign weights 1 − x,x to idle and busy.
Show that after one server update the busy weight is a + (1 − a − b)x. The
identity holds for all real a,b,x.

Hint. A busy destination has two possible origins. Multiply along each incoming
route and then add.

Solution. The server begins busy with weight x. To remain busy, it must avoid a
switch to idle, contributing x(1 − b). From idle the route contributes (1 − x)a.
Combine the two contributions and collect terms in x. x(1 − b) + (1 − x)a = a +
x − ax − bx = a + (1 − a − b)x. The identity uses no positivity. In the
probability model, x,a,b all lie between zero and one and the initial weights
sum to one.

Reading note. The coefficient of x measures how much the previous forecast
matters. If a + b = 1, the new forecast equals a for every starting law.
-/

def busyLaw (x : ℝ) (i : Bool) : ℝ := if i then x else 1 - x

theorem server_busy (a b x : ℝ) :
    rowStep (busyLaw x) (serverK a b) true = a + (1 - a - b) * x := by
  simp [rowStep, serverK, busyLaw]
  ring

/-!
Workshop. Two inspections later. A server starts idle. At each inspection it
switches from idle to busy with probability 1/4 and from busy to idle with
probability 1/2. Find the probability that it is busy at the second inspection.

Hint. Write the state immediately after the first inspection on each branch. The
two branches use different second-step probabilities.

Solution. After one inspection the server is idle with probability 3/4 and busy
with probability 1/4. An idle server becomes busy with probability 1/4, while a
busy one stays busy with probability 1 − 1/2 = 1/2. The two possible
intermediate states are disjoint. The Markov assumption makes the second
transition depend only on this intermediate state. Therefore the required
probability is (3/4)(1/4) + (1/4)(1/2) = (3/16) + (2/16) = (5/16).

Reading note. Requiring two switches would end the path in the idle state. The
event here asks only where the server ends.
-/

theorem server_second_check :
    rowRun (busyLaw 0) (serverK (1/4) (1/2)) 2 true = 5/16 := by
  norm_num [rowRun, rowStep, Fintype.sum_bool, busyLaw, serverK]

/-!
## 44. Equilibrium and convergence

Imagine observing a server for a week and seeing its busy probability settle. Is
the apparent stability an accident of the starting law? A stationary law π for a
transition matrix K satisfies πK = π. Convergence to π asks a separate question
about what happens to forecasts from other starts.

Use the server matrix with idle-to-busy chance a and busy-to-idle chance b, both
in \[0,1\]. Write v(x) = (1 − x,x) and T(x) = a + (1 − a − b)x. Instead of
multiplying large matrix powers, follow the error relative to a fixed point of
T.

Here convergence of the busy probability to u means that for every positive
tolerance, all sufficiently late forecasts lie within that tolerance of u. Lean
expresses this limit with the filter of late natural numbers and the
neighborhoods of u. Several intermediate identities apply to arbitrary real
parameters as well.

Scope. Two-state chains. Algebraic identities extend beyond probability
parameters.
-/

/-!
Lemma. Reconstructing the whole row. For all real a,b,x, one update of the
vector v(x) with the server matrix is the entire vector v(T(x)), where T(x) = a
+ (1 − a − b)x.

Proof. Compare the coordinates separately. The busy coordinate is T(x) by the
two-route computation. To be idle after one step, a server either starts busy
and switches or starts idle and stays there. Thus the idle weight is xb + (1 −
x)(1 − a) = 1 − a − (1 − a − b)x = 1 − T(x). These two identities establish
equality at every possible destination. Lean uses function extensionality, which
replaces an equality of functions by the task of comparing values on an
arbitrary input.

Reading note. Knowing the busy coordinate alone would leave the other coordinate
unrestricted in a general pair of weights. The initial weights sum to one here.
-/

lemma server_vector (a b x : ℝ) :
    rowStep (busyLaw x) (serverK a b) =
      busyLaw (a + (1 - a - b) * x) := by
  funext i
  cases i with
  | false =>
    simp [rowStep, busyLaw, serverK]
    ring
  | true => exact server_busy a b x

/-!
Theorem. Solving the balance equation. Suppose a + b > 0. Among vectors of the
form v(x) with real x, the update leaves v(x) fixed exactly when x = a/(a + b).

Proof. Compare the busy coordinates of the old and new vectors. At a fixed point
the equation reads a + (1 − a − b)x = x. Subtract x and collect terms to obtain
x(a + b) = a. Since a + b is positive, divide by it to obtain the proposed
value. Conversely, if x = a/(a + b), multiplication gives x(a + b) = a. Reverse
the rearrangement to obtain T(x) = x. The vector update lemma now gives v(T(x))
= v(x), proving the converse for both coordinates.

Reading note. The excluded case a = b = 0 has no switching. Both states retain
their initial weights.
-/

theorem server_fixed {a b : ℝ} (h : 0 < a + b) (x : ℝ) :
    rowStep (busyLaw x) (serverK a b) = busyLaw x ↔ x = a / (a + b) := by
  rw [server_vector, eq_div_iff h.ne']
  constructor
  · intro he
    have q := congrFun he true
    simp only [busyLaw, if_true] at q
    linarith
  · intro he
    congr 1
    linarith

/-!
Exercise. Is the fixed point a law?. For nonnegative a,b with a + b > 0, show
that v(a/(a + b)) is a probability law.

Hint. Compare the numerator with the positive denominator before checking both
coordinates.

Solution. Set u = a/(a + b). The numerator is nonnegative, so dividing by a + b
> 0 gives u ≥ 0. Also a ≤ a + b because b ≥ 0. Division by the same positive
number gives u ≤ 1. The busy coordinate is u ≥ 0. The idle coordinate is 1 − u ≥
0. Finally the sum is u + (1 − u) = 1, so these values define a law. If one
switching rate is zero, one coordinate may be zero. The definition of a law
permits this.

Reading note. Together with the balance equation this supplies a stationary
probability vector for the server model when its switching probabilities are
valid.
-/

theorem server_equilibrium_law {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a + b) : rowLaw (busyLaw (a / (a + b))) := by
  have hlo := div_nonneg ha h.le
  have hhi : a / (a + b) ≤ 1 := (div_le_one h).mpr (by linarith)
  constructor
  · intro i
    cases i <;> simp [busyLaw, hlo, hhi]
  · simp [busyLaw]

/-!
Theorem. An exact forecast for every time. Let u(a + b) = a and write r = 1 − a
− b. For real x,a,b,u and every n ≥ 0, the forecast from v(x) after n updates
equals v(u + rⁿ(x − u)).

Proof. At n = 0, r⁰ = 1, so the formula gives v(x). Suppose it holds after n
updates. Put e = rⁿ(x − u). The next update replaces u + e by a + r(u + e) = (a
+ ru) + re = u + re. The last equality uses u(a + b) = a. Substituting for e and
combining powers gives u + r^(n + 1)(x − u). The vector update lemma applies to
both coordinates, completing the induction.

Reading note. The formula also covers r = 0. The zeroth power convention gives
the initial value even in that case.
-/

theorem server_forecast (a b x u : ℝ) (hu : u * (a + b) = a) (n : ℕ) :
    rowRun (busyLaw x) (serverK a b) n =
      busyLaw (u + (1 - a - b)^n * (x - u)) := by
  induction n with
  | zero => simp [rowRun]
  | succ n ih =>
    rw [rowRun, ih, server_vector, pow_succ]
    congr 1
    linarith

/-!
Theorem. When the starting law washes out. If 0 < a + b < 2, the busy coordinate
from any real starting weight x converges to u = a/(a + b).

Proof. Put r = 1 − a − b. The two strict bounds on the sum give −1 < r < 1,
hence |r| < 1. The geometric sequence rⁿ tends to zero. To see the decay for 0 <
|r| < 1, write 1/|r| = 1 + c with c > 0. Then (1 + c)ⁿ ≥ 1 + nc, so |r|ⁿ ≤ 1/(1
+ nc). For r = 0 the powers vanish from the first update. Multiply the geometric
limit by the constant x − u and add u. The exact forecast identifies this
sequence with the busy probability, and its limit is u + 0 = u.

Reading note. Lean uses the geometric limit theorem and continuity of
multiplication and addition. A negative multiplier alternates the sign of the
error.
-/

theorem server_limit (a b x : ℝ) (hl : 0 < a + b) (hh : a + b < 2) :
    Tendsto (fun n => rowRun (busyLaw x) (serverK a b) n true)
      atTop (𝓝 (a / (a + b))) := by
  let u := a / (a + b)
  have hu : u * (a + b) = a := div_mul_cancel₀ _ hl.ne'
  have hr : |1 - a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  simp only [server_forecast a b x u hu, busyLaw, if_true]
  simpa [u] using (hp.mul_const (x - u)).const_add u

/-!
Example. From idle to one third. A server starts idle and has switching
probabilities a = 1/4 and b = 1/2. Show that its busy probability at inspection
n is (1 − (1/4)ⁿ)/3.

Proof. The stationary busy probability is u = (1/4)/(3/4) = 1/3. The error
multiplier is r = 1 − 1/4 − 1/2 = 1/4. The initial busy weight is zero, so its
signed error is −1/3. Insert these values into the exact forecast. u + rⁿ(0 − u)
= (1/3) − (1/3)((1/4))ⁿ. Factoring out 1/3 gives the claimed expression. At time
zero the expression vanishes. At time two it gives (1 − 1/16)/3 = 5/16,
recovering the earlier two-route calculation.

Reading note. The factor 1/4 describes the fraction of the current error left
after an inspection. It happens to equal a in this example.
-/

theorem server_from_idle (n : ℕ) :
    rowRun (busyLaw 0) (serverK (1/4) (1/2)) n true =
      (1 - (1/4 : ℝ)^n) / 3 := by
  rw [server_forecast _ _ _ (1/3) (by norm_num)]
  norm_num [busyLaw]
  ring

/-!
Exercise. Equilibrium without settling. Set a = b = 1 and start idle. Prove that
for each m ≥ 0 the busy weight is zero at time 2m and one at time 2m + 1.

Hint. Group updates in pairs. A single update exchanges the two coordinates.

Solution. At time zero the initial row is v(0). If the row at 2m is v(0), the
next update gives v(1) and the following one returns to v(0). Since 2(m + 1) =
2m + 2, induction proves the even-time row assertion for every m. One more
update yields the odd-time row. Reading off the busy coordinate in each row
gives the two required values.

Reading note. The stationary busy probability is 1/2 by the balance equation.
The constant even and odd subsequences have different limits, so the forecasts
from idle do not converge to it.
-/

theorem server_alternates (m : ℕ) :
    rowRun (busyLaw 0) (serverK 1 1) (2*m) true = 0 ∧
    rowRun (busyLaw 0) (serverK 1 1) (2*m+1) true = 1 := by
  have he : rowRun (busyLaw 0) (serverK 1 1) (2*m) = busyLaw 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, rowRun, rowRun, ih, server_vector, server_vector]
      norm_num
  rw [rowRun, he, server_vector]
  norm_num [busyLaw]

/-!
Workshop. Forgetting the start. With a = 1/4 and b = 1/2, compare two forecasts
that begin at busy weights x and y. Find their signed difference at inspection
n.

Hint. Subtract the two exact forecasts before doing any numerical approximation.

Solution. The common equilibrium is u = 1/3, and both forecasts have the
multiplier 1/4. The difference in busy weights is therefore \[u + 4⁻ⁿ(x − u)\] −
\[u + 4⁻ⁿ(y − u)\]. First the two copies of u outside the powers cancel. Factor
out 4⁻ⁿ from the remaining terms. The two occurrences of −u cancel as well,
leaving (1/4)ⁿ(x − y).

Reading note. This calculation compares two initial conditions under exactly the
same transition rule. Comparing two different rules would generally leave
separate equilibrium terms.
-/

theorem server_gap (x y : ℝ) (n : ℕ) :
    rowRun (busyLaw x) (serverK (1/4) (1/2)) n true -
    rowRun (busyLaw y) (serverK (1/4) (1/2)) n true =
      (1/4 : ℝ)^n * (x - y) := by
  rw [server_forecast _ _ x (1/3) (by norm_num),
      server_forecast _ _ y (1/3) (by norm_num)]
  norm_num [busyLaw]
  ring

/-!
## 45. Reversible sampling

Suppose a sampler should spend more time on high-weight configurations, yet its
proposal mechanism favors low-weight ones. How can we correct the proposals
while preserving a known target distribution? Compare the mass that tries to
cross each edge in its two directions.

Let π be a law on a finite state set, and let K be a transition matrix. The
quantity π(i)K(i,j) is the mass flowing from i to j in one step from π. Detailed
balance requires this flow to equal π(j)K(j,i) for every pair. A chain
satisfying this condition is called reversible with respect to π.

We will construct a Metropolis–Hastings update from a proposal matrix Q. The
construction uses strictly positive target masses. Proposals can have zero
entries. A final example shows how resampling one coordinate from its
conditional law achieves balance by a different mechanism.

Scope. Finite-state samplers. Detailed balance suffices for invariance.
-/

/-!
Theorem. Pairwise balance gives stationarity. For a finite transition matrix K,
if real weights π satisfy detailed balance, then πK = π. In particular, a law
satisfying detailed balance is stationary.

Proof. Fix a destination j and write down all incoming mass. Detailed balance
replaces the incoming contribution from each i by the outgoing contribution to
that same i. (πK)(j) = ∑\[i\] π(i)K(i,j) = ∑\[i\] π(j)K(j,i). The factor π(j) is
constant with respect to i. Factor it out. The remaining sum is the total of row
j of K, and that row sums to one. Hence the incoming mass is π(j). Since this
holds at every destination, the whole vector is fixed.

Reading note. Global stationarity constrains a total at each state. Detailed
balance imposes a separate equation along each edge.
-/

def inBalance {S : Type*} (p : S → ℝ) (K : S → S → ℝ) : Prop :=
  ∀ i j, p i * K i j = p j * K j i

theorem balance_invariant {S : Type*} [Fintype S]
    {p : S → ℝ} {K : S → S → ℝ} (hK : rowKernel K)
    (h : inBalance p K) : rowStep p K = p := by
  funext j
  unfold rowStep
  simp_rw [fun i => h i j]
  rw [← mul_sum, (hK j).2, mul_one]

/-!
Lemma. How much can cross an edge?. For a positive target π and a proposal
matrix Q, let the accepted transition weight from i to j be A(i,j) = (( min
\{π(i)Q(i,j), π(j)Q(j,i)\})/(π(i))). Show that 0 ≤ A(i,j) ≤ Q(i,j) for every pair.

Proof. Each proposed flow multiplies a positive mass by a nonnegative proposal
probability, so both flows are nonnegative. Their minimum is nonnegative.
Dividing by the positive mass at i preserves this sign. For the upper bound, the
minimum is at most the first flow π(i)Q(i,j). Divide by π(i) to leave Q(i,j). In
particular, if an edge is never proposed, the accepted weight vanishes.

Reading note. This formula specifies the combined probability of proposing and
accepting a move. Its row can have total below one.
-/

def mhPart {S : Type*} (p : S → ℝ) (Q : S → S → ℝ) (i j : S) : ℝ :=
  min (p i * Q i j) (p j * Q j i) / p i

lemma mhPart_bounds {S : Type*} [Fintype S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) (i j : S) :
    0 ≤ mhPart p Q i j ∧ mhPart p Q i j ≤ Q i j := by
  constructor
  · exact div_nonneg (le_min
      (mul_nonneg (hp i).le ((hQ i).1 j))
      (mul_nonneg (hp j).le ((hQ j).1 i))) (hp i).le
  · apply (div_le_iff₀ (hp i)).mpr
    rw [mul_comm (Q i j)]
    exact min_le_left _ _

/-!
Exercise. Recovering the acceptance ratio. Suppose π(i) > 0 and Q(i,j) > 0. Show
that the fraction of proposals from i to j that are accepted is
((A(i,j))/(Q(i,j))) = min \{1,((π(j)Q(j,i))/(π(i)Q(i,j)))\}.

Hint. Combine the two denominators. A positive divisor preserves the order of
the proposed flows.

Solution. Write u = π(i)Q(i,j) and v = π(j)Q(j,i). We need the ratio ( min
\{u,v\}/π(i))/Q(i,j), which combines to min \{u,v\}/u. Since u > 0, dividing both
entries by u preserves their order. Thus the quotient equals min \{u/u,v/u\} = min
\{1,v/u\}. Substitution gives the stated ratio.

Reading note. For a proposal of zero probability there is no conditional
acceptance fraction to compute. The accepted transition weight from the
preceding lemma still makes sense.
-/

theorem mh_acceptance {S : Type*} (p : S → ℝ) (Q : S → S → ℝ)
    (i j : S) (hi : 0 < p i) (hq : 0 < Q i j) :
    mhPart p Q i j / Q i j =
      min 1 (p j * Q j i / (p i * Q i j)) := by
  have h := mul_pos hi hq
  rw [mhPart, div_div]
  rw [← min_div_div_right h.le, div_self h.ne']

/-!
Theorem. Returning rejected mass. Let π be strictly positive and Q stochastic on
a finite set. Put R(i) = 1 − ∑ₖA(i,k) and define K(i,j) = A(i,j) + R(i)1\_(i =
j). Then K is stochastic.

Proof. Fix i. Summing the upper bounds A(i,k) ≤ Q(i,k) over k gives ∑ₖA(i,k) ≤
1. Therefore R(i) is nonnegative. Both the accepted part and the amount added at
the diagonal are nonnegative. Exactly one destination equals i. Thus the row
total is ∑ₖA(i,k) + R(i) = 1 by the definition of R(i). This proves both
conditions on every row.

Reading note. A proposal to remain in the current state counts as accepted.
Rejected proposals also keep the current state.
-/

def mhStep {S : Type*} [Fintype S] [DecidableEq S]
    (p : S → ℝ) (Q : S → S → ℝ) (i j : S) : ℝ :=
  mhPart p Q i j + if i = j then 1 - ∑ k, mhPart p Q i k else 0

theorem mh_stochastic {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) : rowKernel (mhStep p Q) := by
  intro i
  have h : ∑ k, mhPart p Q i k ≤ 1 :=
    (sum_le_sum fun k _ => (mhPart_bounds hp hQ i k).2).trans_eq (hQ i).2
  constructor
  · intro j
    apply add_nonneg (mhPart_bounds hp hQ i j).1
    split
    · exact sub_nonneg.mpr h
    · exact le_rfl
  · simp [mhStep, sum_add_distrib]

/-!
Theorem. Symmetric accepted flows. For positive weights π on a finite set, the
corrected rule K satisfies detailed balance with π. The identity holds
algebraically for any real proposal array Q.

Proof. If i = j, the two flows are identical. For i ≠ j the rejection term
vanishes in both directions. Multiply the accepted weight by the target mass at
its starting point. That positive mass cancels the denominator to give
π(i)K(i,j) = min \{π(i)Q(i,j),π(j)Q(j,i)\}. Starting from j gives the minimum of
the same two numbers in reverse order. A minimum is unchanged when its inputs
are exchanged, establishing the flow identity.

Reading note. Keeping the case i = j separate avoids having to simplify the
entire row of rejection weights.
-/

theorem mh_balanced {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} (hp : ∀ i, 0 < p i) (Q : S → S → ℝ) :
    inBalance p (mhStep p Q) := by
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  · simp only [mhStep, ite_eq_right h, ite_eq_right (Ne.symm h), add_zero, mhPart]
    rw [mul_div_cancel₀ _ (hp i).ne', mul_div_cancel₀ _ (hp j).ne']
    exact min_comm _ _

/-!
Corollary. Sampling from the target law. For a strictly positive target law π
and a finite proposal matrix Q, starting from π gives the same law at time n
under the Metropolis–Hastings rule for every n ≥ 0. The fixed-vector identity
holds even for unnormalized positive weights.

Proof. The corrected matrix is stochastic by the rejection calculation. The
accepted-flow theorem establishes detailed balance for that same matrix.
Therefore one update of the target reproduces it by the balance theorem. Start
the induction at time zero, where no transitions have occurred. If the current
weights are π, applying the one-step identity shows that the next weights are
also π. Induction now gives the conclusion at every horizon.

Reading note. This argument starts the chain at the target. It gives no bound on
the time needed to approach the target from an arbitrary state.
-/

theorem mh_preserves {S : Type*} [Fintype S] [DecidableEq S]
    {p : S → ℝ} {Q : S → S → ℝ}
    (hp : ∀ i, 0 < p i) (hQ : rowKernel Q) (n : ℕ) :
    rowRun p (mhStep p Q) n = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowRun, ih]
    exact balance_invariant (mh_stochastic hp hQ) (mh_balanced hp Q)

/-!
Example. A sampler that always proposes a switch. On the idle and busy states
use target masses 3/4 and 1/4. Always propose the opposite state. Compute both
transition probabilities out of idle under the corrected rule.

Proof. For an idle-to-busy move, the two proposed flows are (3/4)⋅1 and (1/4)⋅1.
Their minimum is 1/4. Divide by the idle mass 3/4 to get the accepted transition
probability 1/3. There is no proposal from idle to idle, so the accepted
self-transition weight is zero. The rejected portion is 1 − 1/3 = 2/3, all
assigned back to idle. The corrected idle row is therefore (2/3,1/3).

Reading note. A chain can remain still even when its proposal mechanism always
tries to move. The repeated observation carries information about the target.
-/

theorem mh_switch_example :
    mhStep (busyLaw (1/4)) (serverK 1 1) false true = 1/3 ∧
    mhStep (busyLaw (1/4)) (serverK 1 1) false false = 2/3 := by
  norm_num [mhStep, mhPart, serverK, busyLaw, Fintype.sum_bool, min_def]

/-!
Exercise. A resampling kernel. Let X,Y have finite state sets. For each x let qₓ
be a law on the second set. A Gibbs update keeps the first coordinate and
redraws the second with law qₓ. Show this rule is stochastic.

Hint. In the sum over all destination pairs (u,v), sum first over v and separate
the case u = x.

Solution. For a start (x,y) the transition weight to (u,v) is qₓ(v) when u = x
and zero otherwise. Both possible values are nonnegative. The sum over all pairs
can be grouped by the first coordinate. ∑\[u\] ∑\[v\] 1\_(u = x)qₓ(v) = ∑\[u\] 1\_(u =
x)∑\[v\] qₓ(v). Every term with u ≠ x vanishes. The single surviving term is the
total of qₓ, which is one. Hence each row is a law.

Reading note. A single update of this type cannot explore other first
coordinates. A full sampling scheme may change which coordinate is refreshed.
-/

def gibbsY {X Y : Type*} [DecidableEq X] (q : X → Y → ℝ)
    (i j : X × Y) : ℝ := if i.1 = j.1 then q i.1 j.2 else 0

theorem gibbsY_valid {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {q : X → Y → ℝ} (hq : ∀ x, rowLaw (q x)) :
    rowKernel (gibbsY q) := by
  intro i
  constructor
  · intro j
    unfold gibbsY
    split
    · exact (hq i.1).1 _
    · exact le_rfl
  · rw [Fintype.sum_prod_type, sum_comm]
    simpa [gibbsY] using (hq i.1).2

/-!
Workshop. Why a Gibbs update balances. Factor a joint law as π(x,y) = m(x)qₓ(y)
using a marginal law m and conditional laws qₓ. Show that resampling the second
coordinate satisfies detailed balance. The identity itself holds for arbitrary
real arrays m,q.

Hint. Compare the first coordinates of the two states before expanding the
products.

Solution. If the first coordinates differ, neither direction of travel is
possible, and both weighted flows are zero. Otherwise the states have the form
(x,y) and (x,v). The forward flow is m(x)qₓ(y)qₓ(v). For the reverse flow the
initial mass is m(x)qₓ(v) and the transition probability is qₓ(y). The three
factors are identical up to their order, so the flows agree.

Reading note. There is no division by a marginal mass. If a first coordinate has
zero probability, any chosen conditional law there produces the same zero flows.
-/

theorem gibbsY_balance {X Y : Type*} [DecidableEq X]
    (m : X → ℝ) (q : X → Y → ℝ) :
    inBalance (fun i => m i.1 * q i.1 i.2) (gibbsY q) := by
  rintro ⟨x, y⟩ ⟨u, v⟩
  by_cases h : x = u
  · subst u
    simp [gibbsY]
    ring
  · simp [gibbsY, h, Ne.symm h]

/-!
## 46. A walk between barriers

A token starts at i on the integer line from 0 to N, with N > 0. At an interior
site it moves left or right with equal probability, independently of previous
moves. The first visit to either endpoint stops the walk. How often does it
reach N first? How long does it move?

Solve both questions with one reward rule. Pay c ≥ 0 per move and a bonus b ≥ 0
for reaching N. With a deadline of n moves, let Vₙ(i) be the expected reward. At
deadline zero only a token already at N receives a bonus. At a positive
deadline, interior sites earn c immediately and then average the two shorter
forecasts. Endpoints keep their fixed payouts.

Define the infinite-horizon value by the supremum of these finite expectations.
Setting (b,c) = (1,0) gives the increasing limit of probabilities of a win by
the deadline. Setting (b,c) = (0,1) gives mean duration, defined through the
expectations of the truncated move counts.

Scope. Fair steps with absorbing barriers. Rewards use finite recursions and
limits.
-/

/-!
Example. Two moves to win. With barriers at 0 and 3, start at 1. Compute the
chance of hitting the upper barrier within two moves and the mean number of
moves actually taken before absorption or the two-move deadline.

Proof. Of the first moves, half go directly to zero. On this branch there is no
win and the token makes one move. Otherwise the token reaches 2 and makes a
second move. The conditional chance of winning on this branch is 1/2. Thus the
win probability is (1/2)(1/2) = 1/4. For the move count, averaging the two
branch lengths gives (1 + 2)/2 = 3/2. Encoding the bonus and the running reward
separately yields both results from the same recurrence.

Reading note. The formal functions take all natural inputs. We use only 0 ≤ i ≤
N. An interior step keeps both destinations in this interval.
-/

def walkUpdate (N : ℕ) (b c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if i + 1 = N then b else c + (v i + v (i+2)) / 2

def walkPay (N : ℕ) (b c : ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = N then b else 0
  | n + 1 => walkUpdate N b c (walkPay N b c n)

theorem walk_two_moves :
    walkPay 3 1 0 2 1 = 1/4 ∧ walkPay 3 0 1 2 1 = 3/2 := by
  norm_num [walkPay, walkUpdate]

/-!
Lemma. Comparing two forecasts. For N > 0, denote one update by T. If v(i) ≤
w(i) on 0 ≤ i ≤ N, prove that Tv(i) ≤ Tw(i) on the same interval for any real
bonus and running reward.

Proof. At the lower barrier both forecasts become zero, and at the upper barrier
both become b. At an interior point i + 1 the neighboring sites are i and i + 2.
Both belong to the allowed interval because i + 1 < N. Apply the assumption at
these two sites and add. Dividing by two and adding the same constant c to both
sides preserves order. This gives c + ((v(i) + v(i + 2))/2) ≤ c + ((w(i) + w(i +
2))/2). These are exactly the updated values at i + 1.

Reading note. The comparison uses the signs of the two averaging weights. It
places no sign conditions on the common reward.
-/

lemma walk_compare (N : ℕ) (b c : ℝ) {v w : ℕ → ℝ}
    (h : ∀ i ≤ N, v i ≤ w i) (j : ℕ) (hj : j ≤ N) :
    walkUpdate N b c v j ≤ walkUpdate N b c w j := by
  cases j with
  | zero => exact le_rfl
  | succ i =>
    simp only [walkUpdate]
    split
    · exact le_rfl
    · linarith [h i (by omega), h (i+2) (by omega)]

/-!
Exercise. Extending the deadline. For N > 0, b,c ≥ 0 and 0 ≤ i ≤ N, show that
Vₙ(i) is nondecreasing in n.

Hint. Compare deadlines zero and one first. Propagate this comparison through
the update.

Solution. At either endpoint the reward is unchanged. For an interior starting
site, V₀ is zero. Each neighbor’s zero-deadline value is either zero or the
nonnegative bonus. Its average with the other neighbor’s value is nonnegative,
and adding c preserves that sign. Thus V₀ ≤ V₁ everywhere on the interval. If Vₙ
≤ V\_(n + 1) everywhere, the comparison lemma gives TVₙ ≤ TV\_(n + 1). These are
the forecasts with deadlines n + 1 and n + 2. Induction proves every consecutive
inequality and hence monotonicity.

Reading note. Keep all starting sites in the induction hypothesis. The next
update needs two different neighbors.
-/

theorem walk_mono {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    Monotone (fun n => walkPay N b c n i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero =>
    have h : ∀ j, 0 ≤ walkPay N b c 0 j := by
      intro j
      simp only [walkPay]
      split
      · exact hb
      · exact le_rfl
    cases i with
    | zero => simp [walkPay, walkUpdate, hN.ne]
    | succ k =>
      change (if k+1 = N then b else 0) ≤
        walkUpdate N b c (walkPay N b c 0) (k+1)
      rw [walkUpdate]
      split
      · exact le_rfl
      · linarith [h k, h (k+2)]
  | succ n ih => exact walk_compare N b c ih i hi

/-!
Lemma. Guessing the solution. For N > 0 define the candidate value W(i) for real
rewards b,c by W(i) = c i(N − i) + b i/N. Show that one update leaves W fixed on
0 ≤ i ≤ N.

Proof. We have W(0) = 0 and W(N) = b since N is positive. At an interior point
j, the average of j − 1 and j + 1 equals j, so the linear term in W survives
averaging. The average of their squares is j² + 1. Expand the quadratic part as
cNj − cj². The extra one in the average of the squares decreases the average of
W by precisely c. Adding the running reward restores W(j), as required.

Reading note. The fixed point is a candidate. We still have to connect it to the
values obtained by increasing the deadline.
-/

def walkCurve (N : ℕ) (b c : ℝ) (i : ℕ) : ℝ :=
  c * i * (N - (i : ℝ)) + b * i / N

lemma walk_curve_fixed {N : ℕ} (hN : 0 < N) (b c : ℝ)
    (j : ℕ) (hj : j ≤ N) :
    walkUpdate N b c (walkCurve N b c) j = walkCurve N b c j := by
  cases j with
  | zero => simp [walkUpdate, walkCurve]
  | succ i =>
    rw [walkUpdate]
    split
    · next h =>
      have hn : (N : ℝ) ≠ 0 := by positivity
      rw [h]
      simp [walkCurve, hn]
    · simp only [walkCurve, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring

/-!
Exercise. A ceiling independent of the deadline. For b,c ≥ 0 and N > 0, prove
that Vₙ(i) ≤ W(i) for all deadlines n and all 0 ≤ i ≤ N.

Hint. Check the inequality when n = 0, then apply the comparison lemma using the
fixed point.

Solution. At deadline zero the upper endpoint has value b = W(N). At every other
site the value is zero. On the allowed interval i and N − i are both
nonnegative, so c i(N − i) is nonnegative. The bonus term b i/N is nonnegative
as well. This establishes the base case. Given Vₙ ≤ W on the whole interval,
apply the comparison lemma to obtain V\_(n + 1) = TVₙ ≤ TW. Since TW = W, we
recover the same upper bound for the next deadline.

Reading note. For a running reward of one, the trivial bound of n grows with the
deadline. Here the ceiling depends only on the site and barriers.
-/

theorem walk_bound {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (n i : ℕ) (hi : i ≤ N) :
    walkPay N b c n i ≤ walkCurve N b c i := by
  induction n generalizing i with
  | zero =>
    simp only [walkPay]
    split
    · next h =>
      subst i
      have hn : (N : ℝ) ≠ 0 := by positivity
      simp [walkCurve, hn]
    · have h : (0 : ℝ) ≤ N - (i : ℝ) := sub_nonneg.mpr (by exact_mod_cast hi)
      unfold walkCurve
      positivity
  | succ n ih =>
    exact (walk_compare N b c ih i hi).trans_eq (walk_curve_fixed hN b c i hi)

/-!
Theorem. Removing the deadline. Let V(i) = sup \_(n ≥ 0)Vₙ(i). For N > 0, b,c ≥ 0
and 0 ≤ i ≤ N, the finite forecasts converge to V(i) as n tends to infinity.

Proof. At a fixed starting site the set of forecasts is nonempty, since it
includes the zero-deadline value. Every forecast is bounded above by W(i).
Completeness of the real numbers therefore gives a finite least upper bound
V(i). Given ε > 0, the smaller number V(i) − ε cannot be an upper bound. Choose
a deadline with forecast strictly above this threshold. Monotonicity keeps every
later forecast above the same threshold, and the supremum bounds it above by
V(i). This is precisely convergence to V(i).

Reading note. In Lean, the monotone convergence theorem for real sequences takes
the two ingredients proved above, monotonicity and a bound on the range.
-/

def walkValue (N : ℕ) (b c : ℝ) (i : ℕ) : ℝ :=
  ⨆ n, walkPay N b c n i

theorem walk_limit {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    Tendsto (fun n => walkPay N b c n i) atTop (𝓝 (walkValue N b c i)) := by
  apply tendsto_atTop_ciSup (walk_mono hN hb hc i hi)
  refine ⟨walkCurve N b c i, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact walk_bound hN hb hc n i hi

/-!
Lemma. Passing through the update. Under the preceding nonnegative reward
assumptions with N > 0, the limiting forecast solves TV(i) = V(i) at every site
0 ≤ i ≤ N.

Proof. The shifted sequence V\_(n + 1)(i) tends to V(i), since removing the first
term of a convergent sequence preserves its limit. By the recurrence, this same
sequence is TVₙ(i). At the endpoints the updated sequence is constant. At a site
j + 1 strictly between them, the two neighboring sequences converge to V(j) and
V(j + 2). Addition, division by two and addition of c preserve these limits.
Thus TVₙ(i) tends to TV(i) in every case. A real sequence has at most one limit,
proving the equation.

Reading note. Only a finite average passes through this limit. No infinite sum
over paths needs to change order.
-/

lemma walk_value_fixed {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    walkUpdate N b c (walkValue N b c) i = walkValue N b c i := by
  have ht := walk_limit hN hb hc
  have h : Tendsto (fun n => walkPay N b c (n+1) i) atTop
      (𝓝 (walkUpdate N b c (walkValue N b c) i)) := by
    cases i with
    | zero => exact tendsto_const_nhds
    | succ j =>
      by_cases hj : j+1 = N
      · simp only [walkPay, walkUpdate, ite_eq_left hj]
        exact tendsto_const_nhds
      · simp only [walkPay, walkUpdate, ite_eq_right hj]
        have hs := (ht j (by omega)).add (ht (j+2) (by omega))
        exact (hs.div_const 2).const_add c
  exact tendsto_nhds_unique h ((ht i hi).comp (tendsto_add_atTop_nat 1))

/-!
Lemma. The only zero-boundary solution. Let N > 0 and let d be a real function
on the sites with d(0) = d(N) = 0. Suppose 2d(j + 1) = d(j) + d(j + 2) whenever
j + 1 < N. Then d vanishes throughout the interval.

Proof. Prove d(i) = i d(1) by two-step induction. The claim holds at zero by
assumption and at one by multiplication by one. Given the claim at j and j + 1
with j + 2 ≤ N, solve for the next value. d(j + 2) = 2(j + 1)d(1) − j d(1) = (j
+ 2)d(1). At N this yields N d(1) = 0. Positivity of N forces d(1) = 0, so every
entry vanishes. The argument works even at N = 1 when there are no interior
sites.

Reading note. The averaging equation forces equal increments at successive
sites. The two boundary values then fix that common increment.
-/

lemma walk_zero {N : ℕ} (hN : 0 < N) (d : ℕ → ℝ)
    (h0 : d 0 = 0) (hEnd : d N = 0)
    (h : ∀ j, j+1 < N → 2 * d (j+1) = d j + d (j+2))
    (i : ℕ) (hi : i ≤ N) : d i = 0 := by
  have lin : ∀ k ≤ N, d k = k * d 1 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [h0]
    | one => simp
    | more j h₁ h₂ =>
      intro hj
      push_cast at h₂ ⊢
      linarith [h j (by omega), h₁ (by omega), h₂ (by omega)]
  have hn : (N : ℝ) ≠ 0 := by positivity
  have he := (mul_eq_zero.mp ((lin N le_rfl).symm.trans hEnd)).resolve_left hn
  rw [lin i hi, he, mul_zero]

/-!
Theorem. The infinite-horizon reward. For N > 0, b,c ≥ 0 and 0 ≤ i ≤ N, the
infinite-horizon reward satisfies V(i) = c i(N − i) + b i/N.

Proof. Subtract the candidate W from the limiting value V and write d = V − W.
Both functions are fixed by the same update. At zero they are therefore both
zero, and at N both equal b. Thus d vanishes at the two endpoints. At j + 1 < N,
subtract the two interior equations. The running reward cancels, leaving 2d(j +
1) = d(j) + d(j + 2). The zero-boundary lemma implies d(i) = 0 throughout the
interval. This identifies the limit with the proposed formula.

Reading note. Checking a proposed formula in a recurrence establishes existence.
The zero-boundary argument shows why the actual limiting value must coincide
with it.
-/

theorem walk_reward {N : ℕ} (hN : 0 < N) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) (hi : i ≤ N) :
    walkValue N b c i = walkCurve N b c i := by
  have hV := walk_value_fixed hN hb hc
  have hW := walk_curve_fixed hN b c
  apply sub_eq_zero.mp
  apply walk_zero hN (fun j => walkValue N b c j - walkCurve N b c j)
    _ _ _ i hi
  · dsimp only
    rw [← hV 0 (by omega), ← hW 0 (by omega)]
    exact sub_self _
  · dsimp only
    rw [← hV N le_rfl, ← hW N le_rfl]
    cases N with
    | zero => omega
    | succ k => simp [walkUpdate]
  · intro j hj
    have hv := hV (j+1) hj.le
    have hw := hW (j+1) hj.le
    simp only [walkUpdate, ite_eq_right hj.ne] at hv hw
    linarith

/-!
Corollary. A fair gambler's chance. With barriers 0 and N > 0, the probability
of reaching N before zero from a site 0 ≤ i ≤ N is i/N, where the probability is
the limit of the chances of winning by a finite deadline.

Proof. Set the running reward to zero. Give a bonus of one precisely when the
token arrives at N, including a start at N. The truncated reward is now an
indicator of a win by the deadline, so its expectation is the chance of that
event. The infinite-horizon reward takes the increasing limit of those
probabilities. In the reward formula the quadratic term vanishes, and the bonus
term is 1⋅i/N = i/N.

Reading note. This reasoning allows arbitrary waiting before a win. It does not
impose a fixed number of moves. Starting at the lower endpoint gives probability
zero and starting at the upper endpoint gives one.
-/

theorem walk_win {N : ℕ} (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    walkValue N 1 0 i = (i : ℝ) / N := by
  rw [walk_reward hN zero_le_one le_rfl i hi]
  simp [walkCurve]

/-!
Corollary. Mean time to absorption. Let τ be the first time a barrier is reached
for the fair walk from 0 ≤ i ≤ N with N > 0. Its mean duration, defined as the
supremum of the means of min (τ,n) over natural n, is i(N − i).

Proof. Give a running reward of one for each move and set the bonus to zero. If
the walk reaches a barrier before the deadline, the total paid is the number of
moves until then. Otherwise it receives one for each of the n moves. Thus the
finite reward is exactly the truncated duration. In the infinite-horizon formula
substitute b = 0 and c = 1. The linear term disappears, and the quadratic part
becomes i(N − i). This equals zero at either barrier.

Reading note. The duration concerns both exits. Conditioning on a specific exit
would change the question and would require another argument.
-/

theorem walk_duration {N : ℕ} (hN : 0 < N) (i : ℕ) (hi : i ≤ N) :
    walkValue N 0 1 i = i * (N - (i : ℝ)) := by
  rw [walk_reward hN le_rfl zero_le_one i hi]
  simp [walkCurve]

/-!
Workshop. Two starting sites, one duration. Two players walk independently with
barriers at 0 and 5. One starts at 2, the other at 3. Find each player’s chance
of reaching 5 before 0 and each mean duration.

Hint. Separate the indicators of success from the move counts. Compare how
reflection acts on the two formulas.

Solution. The first player is two of the five units from the lower barrier. The
winning probability is 2/5. The reflected position 3 gives the other player
probability 3/5. Reflection exchanges a favorable direction with an unfavorable
one. For mean durations the products are 2(5 − 2) = 6 and 3(5 − 3) = 6.
Reflection only interchanges these two factors, so the two starting sites yield
the same mean duration despite their different prospects of reaching the upper
barrier.

Reading note. Independence between the players is immaterial for these four
separate quantities. Nothing in the computation compares their actual finishing
times on the same trial.
-/

theorem walk_reflected :
    walkValue 5 1 0 2 = 2/5 ∧ walkValue 5 1 0 3 = 3/5 ∧
    walkValue 5 0 1 2 = 6 ∧ walkValue 5 0 1 3 = 6 := by
  rw [walk_win (by decide : 0 < 5) 2 (by decide),
      walk_win (by decide : 0 < 5) 3 (by decide),
      walk_duration (by decide : 0 < 5) 2 (by decide),
      walk_duration (by decide : 0 < 5) 3 (by decide)]
  norm_num

end MathBooks.Probability
end
