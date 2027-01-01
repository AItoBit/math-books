import FormalAlgebra.Solved.A5

/-!
# A5 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01FieldExtensions

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch01FieldExtensions.lean)

```
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Math3.Core

section


universe u

namespace Math3.Exercises.A5

 

@[book "exr:fext-lean-tower"]
def FextLeanTower : Prop :=
  ∀ (F K L : Type u) [Field F] [Field K] [Field L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L], Module.finrank F K = 2 → Module.finrank K L = 3 →
      Module.finrank F L = 6

 


end Math3.Exercises.A5

end

section
universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:fext-lean-tower"]
theorem fextLeanTower : FextLeanTower.{u} := by
  delta FextLeanTower
  intro F K L _ _ _ _ _ _ _ h1 h2
  rw [← Module.finrank_mul_finrank F K L, h1, h2]

end Math3.Solutions.A5

end
```
-/

/-!
## Ch02SplittingFields

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch02SplittingFields.lean)

```
import Mathlib.RingTheory.Algebraic.Integral
import Math3.Core

section


universe u

namespace Math3.Exercises.A5

 

@[book "exr:splf-lean-algebraic"]
def SplfLeanAlgebraic : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
    Algebra.IsAlgebraic K L

 


end Math3.Exercises.A5

end

section
universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:splf-lean-algebraic"]
theorem splfLeanAlgebraic : SplfLeanAlgebraic.{u} := by
  delta SplfLeanAlgebraic
  intro K L _ _ _ _
  exact Algebra.IsAlgebraic.of_finite K L

end Math3.Solutions.A5

end
```
-/

/-!
## Ch03RulerCompass

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch03RulerCompass.lean)

```
import Mathlib.Data.Nat.Prime.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:rcc-lean-power-of-two"]
def RccLeanPowerOfTwo : Prop :=
  ∀ n : ℕ, ¬3 ∣ 2 ^ n

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:rcc-lean-power-of-two"]
theorem rccLeanPowerOfTwo : RccLeanPowerOfTwo := by
  delta RccLeanPowerOfTwo
  intro n h
  have h3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

end Math3.Solutions.A5

end
```
-/

/-!
## Ch04SeparabilityNormality

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch04SeparabilityNormality.lean)

```
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.NormNum
import Math3.Core

section


open Polynomial

namespace Math3.Exercises.A5

 

@[book "exr:sepn-lean-separable"]
def SepnLeanSeparable : Prop :=
  (X ^ 3 - C (2 : ℚ)).Separable

 


end Math3.Exercises.A5

end

section
open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:sepn-lean-separable"]
theorem sepnLeanSeparable : SepnLeanSeparable := by
  delta SepnLeanSeparable
  exact separable_X_pow_sub_C (2 : ℚ) (by norm_num) (by norm_num)

end Math3.Solutions.A5

end
```
-/

/-!
## Ch05FiniteFields

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch05FiniteFields.lean)

```
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:ffld-lean-generator"]
def FfldLeanGenerator : Prop :=
  (3 : ZMod 7) ^ 6 = 1 ∧ (3 : ZMod 7) ^ 2 ≠ 1 ∧ (3 : ZMod 7) ^ 3 ≠ 1

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:ffld-lean-generator"]
theorem ffldLeanGenerator : FfldLeanGenerator := by
  delta FfldLeanGenerator
  decide

end Math3.Solutions.A5

end
```
-/

/-!
## Ch06FundamentalTheorem

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch06FundamentalTheorem.lean)

```
import Mathlib.FieldTheory.Galois.Basic
import Math3.Core

section


universe u

namespace Math3.Exercises.A5

 

@[book "exr:ftgt-lean-card-aut"]
def FtgtLeanCardAut : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L],
    Module.finrank K L = 6 → Nat.card (L ≃ₐ[K] L) = 6

 


end Math3.Exercises.A5

end

section
universe u

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:ftgt-lean-card-aut"]
theorem ftgtLeanCardAut : FtgtLeanCardAut.{u} := by
  delta FtgtLeanCardAut
  intro K L _ _ _ _ _ h
  rw [IsGalois.card_aut_eq_finrank, h]

end Math3.Solutions.A5

end
```
-/

/-!
## Ch07Cyclotomic

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch07Cyclotomic.lean)

```
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:cycl-lean-phi12"]
def CyclLeanPhi12 : Prop :=
  (Polynomial.cyclotomic 12 ℚ).natDegree = 4

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:cycl-lean-phi12"]
theorem cyclLeanPhi12 : CyclLeanPhi12 := by
  delta CyclLeanPhi12
  rw [Polynomial.natDegree_cyclotomic]
  decide

end Math3.Solutions.A5

end
```
-/

/-!
## Ch08Radicals

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch08Radicals.lean)

```
import Mathlib.FieldTheory.AbelRuffini
import Math3.Core

section


open Polynomial

namespace Math3.Exercises.A5

 

@[book "exr:kumm-lean-x5-minus-2"]
def KummLeanX5Minus2 : Prop :=
  Group.IsSolvable ((X ^ 5 - C (2 : ℚ)).Gal)

 


end Math3.Exercises.A5

end

section
open Polynomial

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:kumm-lean-x5-minus-2"]
theorem kummLeanX5Minus2 : KummLeanX5Minus2 := by
  delta KummLeanX5Minus2
  exact gal_X_pow_sub_C_isSolvable 5 2

end Math3.Solutions.A5

end
```
-/

/-!
## Ch09Quintic

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch09Quintic.lean)

```
import Mathlib.GroupTheory.Solvable
import Mathlib.SetTheory.Cardinal.Basic
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:quin-lean-s5"]
def QuinLeanS5 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬Group.IsSolvable (Equiv.Perm (Fin n))

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:quin-lean-s5"]
theorem quinLeanS5 : QuinLeanS5 := by
  delta QuinLeanS5
  intro n hn
  refine Equiv.Perm.not_isSolvable (Fin n) ?_
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

end Math3.Solutions.A5

end
```
-/

/-!
## Ch10ComputingGaloisGroups

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch10ComputingGaloisGroups.lean)

```
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:cgal-lean-cubic-disc"]
def CgalLeanCubicDisc : Prop :=
  (⟨1, 0, -3, 1⟩ : Cubic ℚ).discr = 81

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:cgal-lean-cubic-disc"]
theorem cgalLeanCubicDisc : CgalLeanCubicDisc := by
  delta CgalLeanCubicDisc
  norm_num [Cubic.discr]

end Math3.Solutions.A5

end
```
-/

/-!
## Ch11AlgebraicClosure

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch11AlgebraicClosure.lean)

```
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Math3.Core

section


namespace Math3.Exercises.A5

 

@[book "exr:aclo-lean"]
def AcloLean : Prop :=
  Transcendental ℤ (liouvilleNumber 10)

 


end Math3.Exercises.A5

end

section
namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:aclo-lean"]
theorem acloLean : AcloLean := by
  delta AcloLean
  exact (liouville_liouvilleNumber (by norm_num)).transcendental

end Math3.Solutions.A5

end
```
-/

/-!
## Ch12InfiniteGalois

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A5/Ch12InfiniteGalois.lean)

```
import Mathlib.FieldTheory.Galois.Infinite
import Math3.Core

section


universe u v

namespace Math3.Exercises.A5

 

@[book "exr:igal-lean"]
def IgalLean : Prop :=
  ∀ (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (L M : IntermediateField k K), L.fixingSubgroup = M.fixingSubgroup → L = M

 


end Math3.Exercises.A5

end

section
universe u v

namespace Math3.Solutions.A5

open Math3.Exercises.A5

 

@[book "exr:igal-lean"]
theorem igalLean : IgalLean.{u, v} := by
  delta IgalLean
  intro k K _ _ _ _ L M h
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, h, InfiniteGalois.fixedField_fixingSubgroup M]

end Math3.Solutions.A5

end
```
-/
