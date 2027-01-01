import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

noncomputable section
namespace T12

/-!
# Galois Representations

A study edition on linear actions and quotient representations, 2026

A linear representation of an absolute Galois group turns field
symmetries into linear operators. This edition develops the
algebraic action and its descent through a quotient. Continuity,
ramification and arithmetic examples require further structure.
-/

/-!
# 1. The absolute Galois group

Fix an algebraic closure of a field. Its automorphisms over the
base field form the absolute Galois group. The natural action
on the closure is linear over the base field.

Exercise 1. Construct the natural representation.
-/
def naturalAction (K : Type) [Field K] :
    Representation K (Field.absoluteGaloisGroup K) (AlgebraicClosure K) where
  toFun g := (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g).toLinearMap
  map_one' := rfl
  map_mul' := by
    intro g h
    rfl

theorem fixes_base (K : Type) [Field K] (g : Field.absoluteGaloisGroup K) (a : K) :
    naturalAction K g (algebraMap K (AlgebraicClosure K) a) =
      algebraMap K (AlgebraicClosure K) a :=
  (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from g).commutes a

/-!
# 2. Composition and inverses

A representation is a homomorphism. The identity acts as the
identity operator and group multiplication corresponds to
composition. Inverse elements undo the action.

Exercise 2. Verify these laws for an arbitrary representation.
-/
variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

theorem action_one (ρ : Representation K G V) (v : V) : ρ 1 v = v := by
  simp

theorem action_mul (ρ : Representation K G V) (g h : G) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by
  rw [map_mul]
  rfl

theorem action_inverse (ρ : Representation K G V) (g : G) (v : V) :
    ρ g⁻¹ (ρ g v) = v :=
  Representation.inv_self_apply ρ g v

/-!
# 3. Fixed vectors

The vectors fixed by every group element form a subspace.
Closure under addition and scalar multiplication follows from
linearity of each operator.

Exercise 3. Build the fixed submodule.
-/
def fixedSpace (ρ : Representation K G V) : Submodule K V where
  carrier := {v | ∀ g, ρ g v = v}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro v w hv hw g
    simp [map_add, hv g, hw g]
  smul_mem' := by
    intro a v hv g
    simp [map_smul, hv g]

theorem fixed_iff (ρ : Representation K G V) (v : V) :
    v ∈ fixedSpace ρ ↔ ∀ g, ρ g v = v := Iff.rfl

/-!
# 4. The kernel

The kernel consists of group elements acting as the identity
on the entire vector space. It is a normal subgroup because
it is the kernel of a homomorphism.

Exercise 4. Characterize membership by testing vectors.
-/
theorem kernel_iff (ρ : Representation K G V) (g : G) :
    g ∈ ρ.ker ↔ ∀ v, ρ g v = v := by
  change ρ g = 1 ↔ _
  constructor
  · intro h v
    rw [h]
    rfl
  · intro h
    ext v
    exact h v

/-!
# 5. Descent through a normal subgroup

If a normal subgroup acts trivially, the action depends only
on the coset of an element. The quotient homomorphism is
constructed by the universal property of the group quotient.

Exercise 5. Define the descended representation and evaluate it.
-/
def descend (ρ : Representation K G V) (N : Subgroup G) [N.Normal]
    (h : N ≤ ρ.ker) : Representation K (G ⧸ N) V :=
  QuotientGroup.lift N ρ h

theorem descend_mk (ρ : Representation K G V) (N : Subgroup G) [N.Normal]
    (h : N ≤ ρ.ker) (g : G) (v : V) :
    descend ρ N h (QuotientGroup.mk g) v = ρ g v := rfl

/-!
# 6. Equality after descent

Two descended representations agreeing on all coset representatives
agree everywhere. Every quotient element has a representative.

Exercise 6. Prove uniqueness.
-/
theorem descend_unique (ρ : Representation K G V) (N : Subgroup G) [N.Normal]
    (h : N ≤ ρ.ker) (σ : Representation K (G ⧸ N) V)
    (hs : ∀ g : G, σ (QuotientGroup.mk g) = ρ g) :
    σ = descend ρ N h := by
  apply MonoidHom.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | _ g => exact hs g

/-!
# 7. Trivial action on a subgroup

Restriction to a subgroup contained in the kernel acts trivially
on every vector. This is the algebraic condition used when
studying inertia in arithmetic representations.

Exercise 7. Derive the pointwise condition.
-/
theorem subgroup_trivial (ρ : Representation K G V) (N : Subgroup G)
    (h : N ≤ ρ.ker) (g : N) (v : V) : ρ (g : G) v = v :=
  (kernel_iff ρ g).1 (h g.property) v

/-!
# 8. Scope

These statements concern algebraic representations. A
Galois representation in arithmetic usually includes a
topology on the coefficient field and continuity of the action.
The ramification filtration and Frobenius operators require
additional local field theory.
-/

/-!
# 8. Equality of operators and kernel cosets

Two group elements act by the same operator precisely when
their relative element lies in the kernel. This identifies the
information lost by the representation.

Exercise 8. Prove the kernel-coset criterion.

Solution. Apply the representation to the relative element.
Its image is the inverse of the first operator times the second.
-/
theorem equal_action_iff (ρ : Representation K G V) (g h : G) :
    ρ g = ρ h ↔ g⁻¹*h ∈ ρ.ker := by
  constructor
  · intro he
    change ρ (g⁻¹*h) = 1
    rw [map_mul, ← he, ← map_mul, inv_mul_cancel, map_one]
  · intro hk
    have he : ρ (g⁻¹*h) = 1 := hk
    calc
      ρ g = ρ g * ρ (g⁻¹*h) := by rw [he, mul_one]
      _ = ρ h := by simpa using (map_mul ρ g (g⁻¹*h)).symm

/-!
# 9. Equality on all vectors

The kernel criterion can be tested pointwise on vectors.
This is useful when comparing actions before choosing a basis.

Exercise 9. Prove the pointwise criterion.

Solution. Use extensionality of linear maps in one direction
and evaluate the equality of operators in the other.
-/
theorem equal_action_pointwise (ρ : Representation K G V) (g h : G) :
    (∀ v, ρ g v = ρ h v) ↔ g⁻¹*h ∈ ρ.ker := by
  rw [← equal_action_iff]
  constructor
  · intro he
    ext v
    exact he v
  · intro he v
    rw [he]

end T12
