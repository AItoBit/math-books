import FormalAlgebra.Solved.A7

/-!
# A7 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01PrimeSpectrum

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch01PrimeSpectrum.lean)

```
import Mathlib.RingTheory.Nilpotent.Lemmas
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:prsp-lean"]
def PrspLean : Prop :=
  ∀ (R : Type*) [CommRing R], nilradical R = sInf {J : Ideal R | J.IsPrime}

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:prsp-lean"]
theorem prspLean : PrspLean := by
  delta PrspLean
  intro R _
  exact nilradical_eq_sInf R

end Math3.Solutions.A7

end
```
-/

/-!
## Ch02Localization

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch02Localization.lean)

```
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:lclz-lean"]
def LclzLean : Prop :=
  ∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime], IsLocalRing (Localization.AtPrime P)

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:lclz-lean"]
theorem lclzLean : LclzLean := by
  delta LclzLean
  intro R _ P _
  infer_instance

end Math3.Solutions.A7

end
```
-/

/-!
## Ch03NoetherianArtinian

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch03NoetherianArtinian.lean)

```
import Mathlib.RingTheory.HopkinsLevitzki
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:nart-lean"]
def NartLean : Prop :=
  ∀ (R : Type*) [CommRing R], IsArtinianRing R ↔ IsNoetherianRing R ∧ Ring.KrullDimLE 0 R

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:nart-lean"]
theorem nartLean : NartLean := by
  delta NartLean
  intro R _
  exact isArtinianRing_iff_isNoetherianRing_krullDimLE_zero

end Math3.Solutions.A7

end
```
-/

/-!
## Ch04PrimaryDecomposition

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch04PrimaryDecomposition.lean)

```
import Mathlib.RingTheory.Ideal.IsPrimary
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:pdec-lean"]
def PdecLean : Prop :=
  ∀ (R : Type*) [CommRing R] {I : Ideal R}, I.IsPrimary → I.radical.IsPrime

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:pdec-lean"]
theorem pdecLean : PdecLean := by
  delta PdecLean
  intro R _ I hI
  exact Ideal.isPrime_radical hI

end Math3.Solutions.A7

end
```
-/

/-!
## Ch05IntegralExtensions

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch05IntegralExtensions.lean)

```
import Mathlib.RingTheory.Polynomial.RationalRoot
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:intx-lean"]
def IntxLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R], IsIntegrallyClosed R

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:intx-lean"]
theorem intxLean : IntxLean := by
  delta IntxLean
  intro R _ _ _
  exact UniqueFactorizationMonoid.instIsIntegrallyClosed

end Math3.Solutions.A7

end
```
-/

/-!
## Ch06Nullstellensatz

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch06Nullstellensatz.lean)

```
import Mathlib.RingTheory.Nullstellensatz
import Math3.Core

section


namespace Math3.Exercises.A7

open MvPolynomial

 

@[book "exr:nlst-lean"]
def NlstLean : Prop :=
  ∀ {k : Type*} [Field k] [IsAlgClosed k] {n : ℕ} (J : Ideal (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k), (∀ a ∈ zeroLocus k J, aeval a f = 0) → ∃ m : ℕ, f ^ m ∈ J

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

open MvPolynomial

 

@[book "exr:nlst-lean"]
theorem nlstLean : NlstLean := by
  delta NlstLean
  intro k _ _ n J f hf
  have h : f ∈ vanishingIdeal k (zeroLocus k J) := fun a ha => hf a ha
  rw [vanishingIdeal_zeroLocus_eq_radical (K := k) J] at h
  exact h

end Math3.Solutions.A7

end
```
-/

/-!
## Ch07PrincipalIdealTheorem

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch07PrincipalIdealTheorem.lean)

```
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:kpit-lean"]
def KpitLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] (x : R) (p : Ideal R),
    p ∈ (Ideal.span {x}).minimalPrimes → p.height ≤ 1

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:kpit-lean"]
theorem kpitLean : KpitLean := by
  delta KpitLean
  intro R _ _ x p hp
  exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp

end Math3.Solutions.A7

end
```
-/

/-!
## Ch08Completion

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch08Completion.lean)

```
import Mathlib.RingTheory.Filtration
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:acmp-lean"]
def AcmpLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R),
    I ≠ ⊤ → ⨅ n : ℕ, I ^ n = ⊥

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:acmp-lean"]
theorem acmpLean : AcmpLean := by
  delta AcmpLean
  intro R _ _ _ I h
  exact I.iInf_pow_eq_bot_of_isLocalRing h

end Math3.Solutions.A7

end
```
-/

/-!
## Ch09HilbertSamuel

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch09HilbertSamuel.lean)

```
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:hsam-lean"]
def HsamLean : Prop :=
  ∀ (F : Type*) [Field F] [CharZero F] (p : Polynomial F) (d : ℕ),
    ∃! h : Polynomial F, ∃ N : ℕ, ∀ n > N,
      PowerSeries.coeff n (p * PowerSeries.invOneSubPow F d : PowerSeries F) = h.eval (n : F)

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:hsam-lean"]
theorem hsamLean : HsamLean := by
  delta HsamLean
  intro F _ _ p d
  exact Polynomial.existsUnique_hilbertPoly p d

end Math3.Solutions.A7

end
```
-/

/-!
## Ch10ValuationsDedekind

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch10ValuationsDedekind.lean)

```
import Mathlib.RingTheory.DedekindDomain.Basic
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:dede-lean"]
def DedeLean : Prop :=
  ∀ (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A], IsDedekindDomain A

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:dede-lean"]
theorem dedeLean : DedeLean := by
  delta DedeLean
  intro A _ _ _
  exact IsPrincipalIdealRing.isDedekindDomain A

end Math3.Solutions.A7

end
```
-/

/-!
## Ch11RegularLocalRings

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch11RegularLocalRings.lean)

```
import Mathlib.RingTheory.Ideal.Cotangent
import Math3.Core

section


namespace Math3.Exercises.A7

open IsLocalRing

 

@[book "exr:rlr-lean"]
def RlrLean : Prop :=
  ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    Module.finrank (ResidueField R) (CotangentSpace R) = 0 ↔ IsField R

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

open IsLocalRing

 

@[book "exr:rlr-lean"]
theorem rlrLean : RlrLean := by
  delta RlrLean
  intro R _ _ _
  exact finrank_cotangentSpace_eq_zero_iff

end Math3.Solutions.A7

end
```
-/

/-!
## Ch12Flatness

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch12Flatness.lean)

```
import Mathlib.RingTheory.LocalRing.Module
import Math3.Core

section


namespace Math3.Exercises.A7

 

@[book "exr:flt-lean"]
def FltLean : Prop :=
  ∀ (A M : Type*) [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M]
    [Module.FinitePresentation A M] [Module.Flat A M], Module.Free A M

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:flt-lean"]
theorem fltLean : FltLean := by
  delta FltLean
  intro A M _ _ _ _ _ _
  exact Module.free_of_flat_of_isLocalRing

end Math3.Solutions.A7

end
```
-/

/-!
## Ch13GroebnerBases

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A7/Ch13GroebnerBases.lean)

```
import Mathlib.RingTheory.MvPolynomial.Groebner
import Math3.Core

section


namespace Math3.Exercises.A7

open scoped MonomialOrder

universe w

 

@[book "exr:grob-lean"]
def GrobLean : Prop :=
  ∀ (F σ : Type*) [Field F] (m : MonomialOrder.{_, w} σ) (s : ℕ)
    (b : Fin s → MvPolynomial σ F), (∀ i, b i ≠ 0) → ∀ f : MvPolynomial σ F,
      ∃ (q : Fin s → MvPolynomial σ F) (r : MvPolynomial σ F),
        f = ∑ i, q i * b i + r ∧
        (∀ i, m.degree (b i * q i) ≼[m] m.degree f) ∧
        ∀ c ∈ r.support, ∀ i, ¬ m.degree (b i) ≤ c

 


end Math3.Exercises.A7

end

section
namespace Math3.Solutions.A7

open Math3.Exercises.A7

 

@[book "exr:grob-lean"]
theorem grobLean : GrobLean := by
  delta GrobLean
  intro F σ _ m s b hb f
  have hu : ∀ i, IsUnit (m.leadingCoeff (b i)) := fun i =>
    (m.leadingCoeff_ne_zero_iff.mpr (hb i)).isUnit
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hu f
  refine ⟨q, r, ?_, hq, hr⟩
  rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]

end Math3.Solutions.A7

end
```
-/
