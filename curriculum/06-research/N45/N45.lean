import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

open ContinuousLinearMap
noncomputable section
namespace N45

/-!
# Von Neumann Algebras and Rigidity

A study edition on commutants and projections, 2026

A concrete von Neumann algebra is a star subalgebra of bounded
operators on a Hilbert space that equals its double commutant.
The commutant records operators commuting with every element
of the algebra. This edition develops elementary consequences
of the double-commutant definition and a projection criterion.
Rigidity of inclusions and actions remains outside the draft.
-/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable (S T : VonNeumannAlgebra H)

/-!
# 1. Commutants

An operator belongs to the commutant when it commutes with
every element of the given algebra. Multiplication here is
composition of bounded operators.

Exercise 1. Unpack membership in the commutant.
-/
theorem mem_commutant (z : H →L[ℂ] H) :
    z ∈ S.commutant ↔ ∀ g ∈ S, g*z = z*g :=
  VonNeumannAlgebra.mem_commutant_iff

/-!
# 2. Reversing inclusions

A larger algebra imposes more commutation requirements.
Every operator commuting with the larger algebra therefore
commutes with the smaller one.

Exercise 2. Prove antitonicity.
-/
theorem commutant_antitone (h : S ≤ T) : T.commutant ≤ S.commutant := by
  intro z hz
  apply (VonNeumannAlgebra.mem_commutant_iff).2
  intro g hg
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hz) g (h hg)

/-!
# 3. The double commutant

The defining condition says that taking the commutant twice
recovers the original algebra. A third application therefore
returns the first commutant.

Exercise 3. Prove the triple-commutant identity.
-/
theorem double_commutant : S.commutant.commutant = S :=
  VonNeumannAlgebra.commutant_commutant S

theorem triple_commutant : S.commutant.commutant.commutant = S.commutant := by
  rw [double_commutant]

/-!
# 4. Commutative algebras

If all pairs of elements of an algebra commute, every
element of the algebra lies in its commutant. This gives
one direction of the equality that characterizes a maximal
abelian von Neumann algebra.

Exercise 4. Prove the inclusion.
-/
theorem abelian_le_commutant
    (h : ∀ a ∈ S, ∀ b ∈ S, a*b=b*a) : S ≤ S.commutant := by
  intro z hz
  apply (VonNeumannAlgebra.mem_commutant_iff).2
  intro g hg
  exact h g hg z hz

theorem commutant_eq_of_maximal
    (h : ∀ a ∈ S, ∀ b ∈ S, a*b=b*a) (hm : S.commutant ≤ S) :
    S.commutant = S :=
  le_antisymm hm (abelian_le_commutant S h)

/-!
# 5. Projection membership

For a self-adjoint idempotent, membership in the algebra can
be tested through invariance of its range under all operators
in the commutant. This formulation is useful for translating
operator identities into statements about subspaces.

Exercise 5. Apply the range-invariance criterion.
-/
theorem projection_membership {e : H →L[ℂ] H} (he : IsStarProjection e) :
    e ∈ S ↔ ∀ y ∈ S.commutant, e.range ∈ Module.End.invtSubmodule y :=
  VonNeumannAlgebra.IsStarProjection.mem_iff he S

/-!
# 6. Idempotents

For an idempotent without the self-adjointness assumption,
both its range and kernel enter the criterion. This records
the extra information needed for a general idempotent.

Exercise 6. State the two invariance conditions.
-/
theorem idempotent_membership {e : H →L[ℂ] H} (he : IsIdempotentElem e) :
    e ∈ S ↔ ∀ y ∈ S.commutant,
      e.range ∈ Module.End.invtSubmodule y ∧
      e.ker ∈ Module.End.invtSubmodule y :=
  VonNeumannAlgebra.IsIdempotentElem.mem_iff he S

/-!
# 7. A maximal abelian criterion

An abelian algebra equal to its commutant is maximal among
abelian von Neumann algebras. Any larger abelian algebra
commutes with the original one and must lie in its commutant.

Exercise 7. Establish the maximality implication.
-/
theorem maximal_abelian
    (he : S.commutant = S) (hle : S ≤ T)
    (ht : ∀ a ∈ T, ∀ b ∈ T, a*b=b*a) : T = S := by
  apply le_antisymm _ hle
  intro z hz
  rw [← he]
  apply (VonNeumannAlgebra.mem_commutant_iff).2
  intro g hg
  exact ht g (hle hg) z hz

/-!
# 8. Scope

These arguments use the concrete double-commutant definition.
The classification of factors and rigidity of embeddings
require additional notions of trace, type and representation.
They remain open in this study edition.
-/

/-!
# 9. Symmetry of commutation between algebras

If every element of one algebra commutes with the second,
then the same commutation relation holds in the reverse order.
The equivalence is useful when comparing inclusions.

Exercise 9. Prove the symmetric inclusion criterion.
-/
theorem commutant_inclusion_symm : S ≤ T.commutant ↔ T ≤ S.commutant := by
  constructor
  · intro h z hz
    apply (VonNeumannAlgebra.mem_commutant_iff).2
    intro g hg
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp (h hg)) z hz).symm
  · intro h z hz
    apply (VonNeumannAlgebra.mem_commutant_iff).2
    intro g hg
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp (h hg)) z hz).symm

end N45
