import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Tactic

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
-/
theorem dimension_two_threshold (v : ℝ) : v * 2 ^ (2 : ℕ) = 4*v := by
  ring

/-!
# 9. Index and volume in an example

If a sublattice has index three, its fundamental volume is
three times that of the containing lattice. The statement
isolates the numerical consequence for any positive volume.

Exercise 9. Verify the ratio and inequality.
-/
theorem index_three (v : ℝ) (hv : 0 < v) :
    (3*v)/v = 3 ∧ v ≤ 3*v := by
  constructor
  · field_simp
  · linarith


/-!
# 10. Three nested lattices

The ratios of successive covolumes multiply. Positivity permits
cancellation of the middle covolume.

Exercise 10. Prove the ratio identity.

Solution. Substitute the covolume formula and cancel the nonzero
middle factor by field arithmetic.
-/
theorem covolume_chain (L₁ L₂ L₃ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology L₃] [IsZLattice ℝ L₃] :
    (ZLattice.covolume L₁ / ZLattice.covolume L₂) *
      (ZLattice.covolume L₂ / ZLattice.covolume L₃) =
      ZLattice.covolume L₁ / ZLattice.covolume L₃ := by
  field_simp [covolume_nonzero L₂, covolume_nonzero L₃]

/-!
# 11. Multiplicativity of the relative index

For three nested full-rank lattices, replace each ratio by its
relative index. The resulting equality is the multiplicativity
of the index.

Exercise 11. Derive the index formula.

Solution. Use the ratio identities and cast the resulting real
equality back to natural numbers.
-/
theorem index_chain (L₁ L₂ L₃ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology L₃] [IsZLattice ℝ L₃]
    (h₁ : L₁ ≤ L₂) (h₂ : L₂ ≤ L₃) :
    L₁.toAddSubgroup.relIndex L₂.toAddSubgroup *
      L₂.toAddSubgroup.relIndex L₃.toAddSubgroup =
      L₁.toAddSubgroup.relIndex L₃.toAddSubgroup := by
  have h := covolume_chain L₁ L₂ L₃
  rw [covolume_ratio L₁ L₂ h₁, covolume_ratio L₂ L₃ h₂,
      covolume_ratio L₁ L₃ (le_trans h₁ h₂)] at h
  exact_mod_cast h

/-!
# 12. Equal volumes

Nested lattices of equal covolume have relative index one.
This is a numerical consequence of the index formula.

Exercise 12. Recover the index from equality of covolumes.

Solution. Substitute equal volumes into the ratio formula.
-/
theorem index_of_equal_covolume (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (he : ZLattice.covolume L₁ = ZLattice.covolume L₂) :
    L₁.toAddSubgroup.relIndex L₂.toAddSubgroup = 1 := by
  have hr := covolume_ratio L₁ L₂ h
  rw [he, div_self (covolume_nonzero L₂)] at hr
  exact_mod_cast hr.symm

/-!
# 13. A strict volume comparison

An index greater than one forces a strict inequality of
covolumes. This refines monotonicity for a proper sublattice
when its index is known.

Exercise 13. Prove the strict comparison.

Solution. Multiply the strict index bound by the positive
covolume of the containing lattice.
-/
theorem covolume_strict (L₁ L₂ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂)
    (hi : 1 < L₁.toAddSubgroup.relIndex L₂.toAddSubgroup) :
    ZLattice.covolume L₂ < ZLattice.covolume L₁ := by
  have hi' : (1 : ℝ) < (L₁.toAddSubgroup.relIndex L₂.toAddSubgroup : ℝ) := by
    exact_mod_cast hi
  rw [covolume_product L₁ L₂ h]
  nlinarith [covolume_positive L₂]

/-!
# 14. Scope

The results describe volume and existence of lattice points.
They do not give rigidity of group actions or of lattice
embeddings. Such results need hypotheses about the ambient
group and a suitable representation or dynamical argument.
-/

end G30
