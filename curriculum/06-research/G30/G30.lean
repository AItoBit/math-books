import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open MeasureTheory Module
noncomputable section
namespace G30

/-!
# Lattices and Rigidity

A study edition on covolumes and convex bodies, 2026

A lattice in a real vector space is a discrete subgroup of full
rank. Its covolume measures a fundamental region. This edition
proves consequences of the covolume-index formula and states
Minkowski's convex body criterion in the measure-theoretic
framework of Mathlib. Rigidity for lattices in Lie groups requires
additional methods and remains outside this draft.
-/

/-!
# 1. Covolume

A full-rank lattice in a finite-dimensional real vector space
has a fundamental region of finite positive volume. Mathlib's
covolume is defined using the additive covolume and conversion to
a real number. The hypotheses below ensure positivity.

Exercise 1. Establish positivity and nonvanishing.

Solution. For a discrete full lattice in a real coordinate space the positivity theorem for covolume applies. A strictly positive real number cannot be zero. The second conclusion is the one needed when a later argument divides by this volume.
-/
variable {ι : Type} [Fintype ι]
variable (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]

theorem covolume_positive : 0 < ZLattice.covolume L :=
  ZLattice.covolume_pos L

theorem covolume_nonzero : ZLattice.covolume L ≠ 0 :=
  ne_of_gt (covolume_positive L)

/-!
# 2. Nested lattices

Suppose L₁ lies inside L₂ and both are full-rank lattices.
A fundamental region for L₁ contains as many translates of a
fundamental region for L₂ as the relative index counts.
The covolume ratio is therefore that index.

Exercise 2. Apply the covolume-index theorem.

Solution. Take one representative in the larger lattice for every coset of the smaller lattice. The corresponding translates of a fundamental region for the larger lattice tile a region for the smaller one, up to boundary choices. Each translate contributes the same volume. Thus the numerator belongs to the smaller lattice and the denominator to the larger one. The formal proof applies the covolume-index theorem with this inclusion.
-/
theorem covolume_ratio (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ / ZLattice.covolume L₂ =
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
  exact ZLattice.covolume_div_covolume_eq_relIndex L₁ L₂ h

/-!
# 3. Multiplicative form

The second covolume is positive. Multiplying the ratio identity
by this number gives a useful form for comparing volumes.

Exercise 3. Clear the denominator.

Solution. Multiply the equality of Exercise 2 by the covolume of the containing lattice. That number is positive by Exercise 1, so division followed by multiplication cancels. This leaves the covolume of the sublattice as the index times the ambient covolume.
-/
theorem covolume_product (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ =
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) * ZLattice.covolume L₂ := by
  exact (div_eq_iff (covolume_nonzero L₂)).mp (covolume_ratio L₁ L₂ h)

/-!
# 4. Finiteness of the index

The ratio of two positive covolumes is positive. Since it equals
a natural number, that number is nonzero. This gives a finite
index in the sense that the relative index does not vanish.

Exercise 4. Show the index is positive.

Solution. Both volumes in the ratio are positive. Their quotient is positive as well. By Exercise 2 this is the image in the reals of the natural relative index. The natural number embedding reflects strict order, so the index is positive.
-/
theorem index_positive (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    0 < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
  have hp : (0 : ℝ) < ZLattice.covolume L₁ / ZLattice.covolume L₂ :=
    div_pos (covolume_positive L₁) (covolume_positive L₂)
  rw [covolume_ratio L₁ L₂ h] at hp
  exact_mod_cast hp

/-!
# 5. Volume monotonicity

An index of at least one implies that the smaller lattice has
at least the covolume of the larger one. The order of inclusion
is important.

Exercise 5. Derive monotonicity.

Solution. The natural index is positive and hence at least one. Multiplying that lower bound by the larger lattice's positive covolume preserves its direction. Exercise 3 identifies the product with the sublattice covolume.
-/
theorem covolume_monotone (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  have hi : (1 : ℝ) ≤
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    exact_mod_cast index_positive L₁ L₂ h
  rw [covolume_product L₁ L₂ h]
  nlinarith [covolume_positive L₂]

/-!
# 6. Determinants

For a lattice given by an integral basis in coordinate space,
the volume of its fundamental parallelepiped is the absolute
value of the basis determinant. A change of lattice basis
therefore preserves this absolute value.

Exercise 6. Compare two bases of the same lattice.

Solution. The absolute determinant formula computes the same covolume from either basis. Replace each absolute determinant by this common number. The absolute value matters because interchanging two basis vectors reverses orientation.
-/
theorem basis_det_independent [DecidableEq ι] (b c : Basis ι ℤ L) :
    |(Matrix.of ((↑) ∘ b) : Matrix ι ι ℝ).det| =
      |(Matrix.of ((↑) ∘ c) : Matrix ι ι ℝ).det| := by
  rw [← ZLattice.covolume_eq_det L b, ← ZLattice.covolume_eq_det L c]

/-!
# 7. A convex body criterion

Minkowski's theorem guarantees a nonzero lattice point in a
symmetric convex set whose volume exceeds the fundamental
volume multiplied by two to the dimension. The general
measure-theoretic version uses a fundamental domain directly.

Exercise 7. State the criterion with its hypotheses.

Solution. Let the space be a finite-dimensional real normed space with its Borel structure and an additive Haar measure. Take a countable additive subgroup with a fundamental domain F. If S is convex, closed under negation and has measure strictly greater than the measure of F times two to the dimension, Minkowski's theorem yields a nonzero subgroup element in S. The argument below invokes that theorem with precisely this strict inequality.
-/
theorem minkowski_point {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {L : AddSubgroup E} [Countable L] {F S : Set E}
    (hF : IsAddFundamentalDomain L F μ)
    (hs : ∀ x ∈ S, -x ∈ S) (hc : Convex ℝ S)
    (hv : μ F * 2 ^ Module.finrank ℝ E < μ S) :
    ∃ x ≠ 0, ((x : L) : E) ∈ S := by
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    hF hs hc hv

/-!
# 8. The volume threshold

In dimension two the power of two in the criterion is four.
The following arithmetic form helps separate the dimension
calculation from the measure hypotheses.

Exercise 8. Evaluate the threshold.

Solution. In dimension two the dilation factor is two squared, or four. Thus a fundamental region of volume v leads to threshold 4v. The preceding strict criterion requires a body with volume greater than this threshold.
-/
theorem dimension_two_threshold (v : ℝ) : v * 2 ^ (2 : ℕ) = 4*v := by
  ring

/-!
# 9. Index and volume in an example

If a sublattice has index three, its fundamental volume is
three times that of the containing lattice. The statement
isolates the numerical consequence for any positive volume.

Exercise 9. Verify the ratio and inequality.

Solution. Divide three times v by the positive number v. Cancellation leaves three. For the inequality, the difference between the two volumes is twice v, which is positive. Consequently the larger volume is at least v.
-/
theorem index_three (v : ℝ) (hv : 0 < v) :
    (3*v)/v = 3 ∧ v ≤ 3*v := by
  constructor
  · field_simp
  · linarith

/-!
# 10. Strict growth for a nontrivial index

If the relative index is at least two, the smaller lattice has
at least twice the covolume of the larger one. Positivity of the
larger lattice's covolume makes the comparison strict.

Exercise 10. Bound the covolume from below using the index.

Solution. Multiply the index inequality by the positive covolume
of the larger lattice. Replace the product of that covolume with
the index by the smaller lattice’s covolume. Since twice a positive
number exceeds it, strict growth follows.
-/
theorem covolume_double_bound (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (hi : 2 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup) :
    2 * ZLattice.covolume L₂ ≤ ZLattice.covolume L₁ := by
  have hi' : (2 : ℝ) ≤
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    exact_mod_cast hi
  rw [covolume_product L₁ L₂ h]
  nlinarith [covolume_positive L₂]

theorem covolume_strict (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (hi : 2 ≤ L₁.toAddSubgroup.relIndex L₂.toAddSubgroup) :
    ZLattice.covolume L₂ < ZLattice.covolume L₁ := by
  have hb := covolume_double_bound L₁ L₂ h hi
  linarith [covolume_positive L₂]

/-!
# 11. Detecting index one

The ratio formula also detects equality of volumes. For nested
full-rank lattices, equal covolumes force relative index one.

Exercise 11. Prove the equivalence in both directions.

Solution. If the volumes agree, their ratio is one because the
common volume is positive. The ratio formula identifies this real
number with the image of the natural index. Injectivity of the
cast gives index one. Conversely the product formula with index
one gives equality of volumes.
-/
theorem equal_covolume_iff_index (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ = ZLattice.covolume L₂ ↔
      L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = 1 := by
  constructor
  · intro he
    have hr := covolume_ratio L₁ L₂ h
    rw [he, div_self (covolume_nonzero L₂)] at hr
    exact_mod_cast hr.symm
  · intro hi
    rw [covolume_product L₁ L₂ h, hi]
    simp

theorem index_of_equal_covolume (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (he : ZLattice.covolume L₁ = ZLattice.covolume L₂) :
    L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = 1 :=
  (equal_covolume_iff_index L₁ L₂ h).mp he

/-!
# 12. Ratios along a chain of lattices

For three nested full-rank lattices, the volume ratio of the
outer pair factors through the middle lattice. The covolume
identity then gives a multiplicative relation between the
corresponding relative indices, viewed as real numbers.

Exercise 12. Factor the outer ratio.

Solution. First take any three full lattices, with no inclusion
assumptions. In the product of consecutive ratios, the middle
covolume is a nonzero real factor that cancels. This proves the
volume identity. To interpret each of the ratios as a count,
now assume that the first lattice lies in the second and the second
in the third.
Apply the index formula to each of the three pairs.
-/
theorem covolume_chain (L₁ L₂ L₃ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology L₃] [IsZLattice ℝ L₃] :
    (ZLattice.covolume L₁ / ZLattice.covolume L₂) *
      (ZLattice.covolume L₂ / ZLattice.covolume L₃) =
      ZLattice.covolume L₁ / ZLattice.covolume L₃ := by
  field_simp [covolume_nonzero L₂, covolume_nonzero L₃]

theorem index_ratio_chain (L₁ L₂ L₃ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology L₃] [IsZLattice ℝ L₃]
    (h₁ : L₁ ≤ L₂) (h₂ : L₂ ≤ L₃) :
    (L₁.toAddSubgroup.relIndex L₃.toAddSubgroup : ℝ) =
      (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) *
      (L₂.toAddSubgroup.relIndex L₃.toAddSubgroup : ℝ) := by
  calc
    _ = ZLattice.covolume L₁ / ZLattice.covolume L₃ :=
      (covolume_ratio L₁ L₃ (le_trans h₁ h₂)).symm
    _ = (ZLattice.covolume L₁ / ZLattice.covolume L₂) *
        (ZLattice.covolume L₂ / ZLattice.covolume L₃) := by
      exact (covolume_chain L₁ L₂ L₃).symm
    _ = _ := by rw [covolume_ratio L₁ L₂ h₁, covolume_ratio L₂ L₃ h₂]

/-!
# 13. Recovering a counting identity

Relative indices count cosets. A covolume comparison gives an
identity between real numbers, but counting the cosets is a
natural-number question. Moving back to natural numbers avoids
introducing any divisibility assumption.

Exercise 13. Recover the exact index formula for a chain of
three full-rank lattices. What happens when the two successive
indices are two and three?

Solution. Casting the product of the two natural indices into
the reals gives the product of their casts. Section 12 equates
this with the cast of the outer index. The natural-number cast
is injective, so the counts agree. In the example the outer
index is six. Interchanging which of the two inclusions has
index two leaves the same total count.
-/
theorem index_chain (A B C : Submodule ℤ (ι → ℝ))
    [DiscreteTopology A] [IsZLattice ℝ A]
    [DiscreteTopology B] [IsZLattice ℝ B]
    [DiscreteTopology C] [IsZLattice ℝ C]
    (hab : A ≤ B) (hbc : B ≤ C) :
    A.toAddSubgroup.relIndex C.toAddSubgroup =
      A.toAddSubgroup.relIndex B.toAddSubgroup *
      B.toAddSubgroup.relIndex C.toAddSubgroup := by
  exact_mod_cast index_ratio_chain A B C hab hbc

theorem index_two_three (A B C : Submodule ℤ (ι → ℝ))
    [DiscreteTopology A] [IsZLattice ℝ A]
    [DiscreteTopology B] [IsZLattice ℝ B]
    [DiscreteTopology C] [IsZLattice ℝ C]
    (hab : A ≤ B) (hbc : B ≤ C)
    (h₂ : A.toAddSubgroup.relIndex B.toAddSubgroup = 2)
    (h₃ : B.toAddSubgroup.relIndex C.toAddSubgroup = 3) :
    A.toAddSubgroup.relIndex C.toAddSubgroup = 6 := by
  exact (index_chain A B C hab hbc).trans
    ((congrArg₂ (fun x y : ℕ => x * y) h₂ h₃).trans (by decide))

/-!
# 14. Scope

The results describe volume and existence of lattice points.
They do not give rigidity of group actions or of lattice
embeddings. Such results need hypotheses about the ambient
group and a suitable representation or dynamical argument.
-/

end G30
