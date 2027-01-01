import FormalAlgebra.Solved.A8

/-!
# A8 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01RepresentationsModules

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch01RepresentationsModules.lean)

```
import Mathlib.RepresentationTheory.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:rgal-lean-inverse"]
def RgalLeanInverse : Prop :=
  ∀ (k G V : Type u) [CommRing k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (g : G), ρ g⁻¹ * ρ g = 1

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:rgal-lean-inverse"]
theorem rgalLeanInverse : RgalLeanInverse.{u} := by
  delta RgalLeanInverse
  intro k G V _ _ _ _ ρ g
  rw [← map_mul, inv_mul_cancel, map_one]

end Math3.Solutions.A8

end
```
-/

/-!
## Ch02Maschke

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch02Maschke.lean)

```
import Mathlib.RepresentationTheory.Maschke
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:msk-lean"]
def MskLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [AddCommGroup V] [Module (MonoidAlgebra k G) V] (p : Submodule (MonoidAlgebra k G) V),
      ∃ q : Submodule (MonoidAlgebra k G) V, IsCompl p q

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:msk-lean"]
theorem mskLean : MskLean.{u} := by
  delta MskLean
  intro k G V _ _ _ _ _ _ p
  exact MonoidAlgebra.Submodule.exists_isCompl p

end Math3.Solutions.A8

end
```
-/

/-!
## Ch03CharactersOrthogonality

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch03CharactersOrthogonality.lean)

```
import Mathlib.RepresentationTheory.Character
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:chor-lean-char-one"]
def ChorLeanCharOne : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V),
      ρ.character 1 = Module.finrank k V

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:chor-lean-char-one"]
theorem chorLeanCharOne : ChorLeanCharOne.{u} := by
  delta ChorLeanCharOne
  intro k G V _ _ _ _ _ ρ
  exact ρ.char_one

end Math3.Solutions.A8

end
```
-/

/-!
## Ch04CharacterTables

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch04CharacterTables.lean)

```
import Mathlib.GroupTheory.GroupAction.CardCommute
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:ctab-lean-commuting"]
def CtabLeanCommuting : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:ctab-lean-commuting"]
theorem ctabLeanCommuting : CtabLeanCommuting.{u} := by
  delta CtabLeanCommuting
  intro G _ _
  exact card_comm_eq_card_conjClasses_mul_card G

end Math3.Solutions.A8

end
```
-/

/-!
## Ch05InductionReciprocity

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch05InductionReciprocity.lean)

```
import Mathlib.RepresentationTheory.Character
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:indr-lean-char-tensor"]
def IndrLeanCharTensor : Prop :=
  ∀ (k G V W : Type u) [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (g : G),
      (ρ.tprod σ).character g = ρ.character g * σ.character g

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:indr-lean-char-tensor"]
theorem indrLeanCharTensor : IndrLeanCharTensor.{u} := by
  delta IndrLeanCharTensor
  intro k G V W _ _ _ _ _ _ _ _ ρ σ g
  rw [Representation.char_tensor, Pi.mul_apply]

end Math3.Solutions.A8

end
```
-/

/-!
## Ch06MackeyTheory

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch06MackeyTheory.lean)

```
import Mathlib.GroupTheory.DoubleCoset
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:mck-lean-double-coset"]
def MckLeanDoubleCoset : Prop :=
  ∀ (G : Type u) [Group G] (H K : Subgroup G) (a : G),
    a ∈ DoubleCoset.doubleCoset a (H : Set G) K

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:mck-lean-double-coset"]
theorem mckLeanDoubleCoset : MckLeanDoubleCoset.{u} := by
  delta MckLeanDoubleCoset
  intro G _ H K a
  exact DoubleCoset.mem_doubleCoset_self H K a

end Math3.Solutions.A8

end
```
-/

/-!
## Ch07BurnsidePaqb

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch07BurnsidePaqb.lean)

```
import Mathlib.RepresentationTheory.Character
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:bpq-lean"]
def BpqLean : Prop :=
  ∀ (k G V : Type u) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) (g h : G),
      IsIntegral ℤ (ρ.character g * ρ.character h + ρ.character (g * h))

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:bpq-lean"]
theorem bpqLean : BpqLean.{u} := by
  delta BpqLean
  intro k G V _ _ _ _ _ _ ρ g h
  exact ((ρ.isIntegral_character g).mul (ρ.isIntegral_character h)).add
    (ρ.isIntegral_character (g * h))

end Math3.Solutions.A8

end
```
-/

/-!
## Ch08SymmetricGroup

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch08SymmetricGroup.lean)

```
import Mathlib.GroupTheory.Perm.Cycle.Type
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:symr-lean-inverse"]
def SymrLeanInverse : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), IsConj σ σ⁻¹

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:symr-lean-inverse"]
theorem symrLeanInverse : SymrLeanInverse := by
  delta SymrLeanInverse
  intro n σ
  exact Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm

end Math3.Solutions.A8

end
```
-/

/-!
## Ch09YoungTableaux

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch09YoungTableaux.lean)

```
import Mathlib.Combinatorics.Young.YoungDiagram
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:ytab-lean-transpose"]
def YtabLeanTranspose : Prop :=
  ∀ μ ν : YoungDiagram, μ.transpose = ν.transpose → μ = ν

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:ytab-lean-transpose"]
theorem ytabLeanTranspose : YtabLeanTranspose := by
  delta YtabLeanTranspose
  intro μ ν h
  rw [← YoungDiagram.transpose_transpose μ, h, YoungDiagram.transpose_transpose]

end Math3.Solutions.A8

end
```
-/

/-!
## Ch10FrobeniusSchur

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch10FrobeniusSchur.lean)

```
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Math3.Core

section


namespace Math3.Exercises.A8

 

@[book "exr:fsi-lean-quaternion"]
def FsiLeanQuaternion : Prop :=
  ∀ i : ZMod (2 * 2),
    orderOf (QuaternionGroup.xa (n := 2) i) = 4 ∧
      QuaternionGroup.xa (n := 2) i ^ 2 = QuaternionGroup.a 2

 


end Math3.Exercises.A8

end

section
namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:fsi-lean-quaternion"]
theorem fsiLeanQuaternion : FsiLeanQuaternion := by
  delta FsiLeanQuaternion
  intro i
  exact ⟨QuaternionGroup.orderOf_xa i, QuaternionGroup.xa_sq i⟩

end Math3.Solutions.A8

end
```
-/

/-!
## Ch11ModularRepresentations

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A8/Ch11ModularRepresentations.lean)

```
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A8

 

@[book "exr:modr-frobenius-lean"]
def ModrFrobeniusLean : Prop :=
  (∀ (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x y : R),
    (x + y) ^ p = x ^ p + y ^ p) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x y : ZMod p), (x + y) ^ p = x ^ p + y ^ p) ∧
      ∀ p : ℕ, (p : ZMod p) = 0

 


end Math3.Exercises.A8

end

section
universe u

namespace Math3.Solutions.A8

open Math3.Exercises.A8

 

@[book "exr:modr-frobenius-lean"]
theorem modrFrobeniusLean : ModrFrobeniusLean.{u} := by
  delta ModrFrobeniusLean
  refine ⟨fun R _ p _ _ x y => ?_, fun p _ x y => ?_, fun p => ZMod.natCast_self p⟩
  · rw [add_pow_char]
  · rw [add_pow_char]

end Math3.Solutions.A8

end
```
-/
