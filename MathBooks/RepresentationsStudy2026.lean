import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic.Ring

/-!
# Representations of finite groups

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A8,
*Representations of Finite Groups*, version 0.1.93 (2026).
Source and adaptation are licensed CC BY-NC-SA 4.0.
The prose and exercises are newly written.
-/
namespace AItoBit.RepresentationsStudy2026

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-!
## 1. Actions by linear maps

A representation assigns a linear operator to each group element.
Composition represents multiplication, and inverses recover the
original vector. This gives a useful test for an invariant relation.
-/
theorem identityAction (ρ : Representation k G V) (v : V) :
    ρ 1 v = v := by rw [map_one]; rfl

theorem productAction (ρ : Representation k G V) (g h : G) (v : V) :
    ρ (g*h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

theorem inverseAction (ρ : Representation k G V) (g : G) (v : V) :
    ρ g⁻¹ (ρ g v) = v := Representation.inv_self_apply ρ g v

theorem inverseAction' (ρ : Representation k G V) (g : G) (v : V) :
    ρ g (ρ g⁻¹ v) = v := Representation.self_inv_apply ρ g v

theorem actionBijective (ρ : Representation k G V) (g : G) :
    Function.Bijective (ρ g) := Representation.apply_bijective ρ g

theorem preserveRelation (ρ : Representation k G V)
    (g : G) (a b : k) (v w : V) (h : a • v + b • w = 0) :
    a • ρ g v + b • ρ g w = 0 := by
  rw [← map_smul, ← map_smul, ← map_add, h, map_zero]

/-! Exercise. A vector sent to zero by any group element was already zero. -/
theorem exerciseNoCollapse (ρ : Representation k G V) (g : G) (v : V)
    (h : ρ g v = 0) : v = 0 := by
  calc
    v = ρ g⁻¹ (ρ g v) := (inverseAction ρ g v).symm
    _ = 0 := by rw [h, map_zero]

/-!
## 2. Averaging over the group

Summing the operators over a finite group produces an operator whose
image is fixed pointwise. Left and right multiplication merely
reindex the sum, so averaging commutes with the action.
-/
variable [Fintype G]

theorem averagingInvariant (ρ : Representation k G V) (g : G) (v : V) :
    ρ g (Representation.norm ρ v) = Representation.norm ρ v :=
  Representation.self_norm_apply ρ g v

theorem averagingAfterAction (ρ : Representation k G V) (g : G) (v : V) :
    Representation.norm ρ (ρ g v) = Representation.norm ρ v :=
  Representation.norm_self_apply ρ g v

theorem averagedRelation (ρ : Representation k G V) (a : k) (v w : V) :
    Representation.norm ρ (a • v + w) =
      a • Representation.norm ρ v + Representation.norm ρ w := by
  rw [map_add, map_smul]

theorem averageFixed (ρ : Representation k G V) (v : V)
    (h : ∀ g, ρ g v = v) :
    Representation.norm ρ v = (Fintype.card G : k) • v := by
  classical
  simp [Representation.norm, h, Nat.cast_smul_eq_nsmul]

/-! Exercise. Averaging twice multiplies the first average by the group order. -/
theorem exerciseAverageTwice (ρ : Representation k G V) (v : V) :
    Representation.norm ρ (Representation.norm ρ v) =
      (Fintype.card G : k) • Representation.norm ρ v :=
  averageFixed ρ _ (fun g => averagingInvariant ρ g v)

/-!
## 3. Semisimplicity and characters

When the group order is invertible in the field, averaging makes
linear splittings equivariant. This is the semisimplicity statement
used in Maschke's theorem. For finite-dimensional representations,
the character is the trace of the action and is constant on conjugacy
classes.
-/
variable [Finite G] [NeZero (Nat.card G : k)]

theorem maschke (ρ : Representation k G V) :
    Representation.IsSemisimpleRepresentation ρ := inferInstance

variable [FiniteDimensional k V]

theorem identityCharacter (ρ : Representation k G V) :
    ρ.character 1 = Module.finrank k V := Representation.char_one ρ

theorem conjugacyCharacter (ρ : Representation k G V) (g h : G) :
    ρ.character (h*g*h⁻¹) = ρ.character g :=
  Representation.char_conj ρ g h

theorem exerciseConjugateIdentity (ρ : Representation k G V) (h : G) :
    ρ.character (h*1*h⁻¹) = Module.finrank k V := by
  rw [conjugacyCharacter, identityCharacter]

end AItoBit.RepresentationsStudy2026
