import FormalAlgebra.Solved.A10

/-!
# A10 — worked exercises

Selected worked exercises from the Math 3.0 formal corpus by Duc-Tam Nguyen and contributors. The statements and proofs are distributed under Apache 2.0. Unfinished exercise stubs have been removed from this edition. The remaining textbook exercises still require review.
-/

/-!
## Ch01ChainComplexes

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch01ChainComplexes.lean)

```
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:chcx-lean-homotopy"]
def ChcxLeanHomotopy : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f g : A ⟶ B),
    Homotopy f g → ∀ i : ℤ, HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:chcx-lean-homotopy"]
theorem chcxLeanHomotopy : ChcxLeanHomotopy.{u, v} := by
  delta ChcxLeanHomotopy
  intro V _ _ A B f g h i
  exact h.homologyMap_eq i

end Math3.Solutions.A10

end
```
-/

/-!
## Ch02LongExactSequences

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch02LongExactSequences.lean)

```
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:lexh-lean-cone"]
def LexhLeanCone : Prop :=
  ∀ (V : Type u) [Category.{v} V] [Abelian V] (A B : CochainComplex V ℤ) (f : A ⟶ B),
    (CochainComplex.mappingCone f).Acyclic → QuasiIso f

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:lexh-lean-cone"]
theorem lexhLeanCone : LexhLeanCone.{u, v} := by
  delta LexhLeanCone
  intro V _ _ A B f h
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ObjectProperty.trW.mk _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)
    ((HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2 h)

end Math3.Solutions.A10

end
```
-/

/-!
## Ch03Resolutions

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch03Resolutions.lean)

```
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:resl-lean"]
def ReslLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (X : C) (P Q : ProjectiveResolution X),
    Nonempty (HomotopyEquiv P.complex Q.complex)

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:resl-lean"]
theorem reslLean : ReslLean.{u, v} := by
  delta ReslLean
  intro C _ _ X P Q
  exact ⟨ProjectiveResolution.homotopyEquiv P Q⟩

end Math3.Solutions.A10

end
```
-/

/-!
## Ch04DerivedFunctors

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch04DerivedFunctors.lean)

```
import Mathlib.CategoryTheory.Abelian.RightDerived
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:drvf-lean-zero"]
def DrvfLeanZero : Prop :=
  ∀ (C D : Type u) [Category.{v} C] [Category.{v} D] [Abelian C] [Abelian D]
    [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F],
    Nonempty (F.rightDerived 0 ≅ F)

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:drvf-lean-zero"]
theorem drvfLeanZero : DrvfLeanZero.{u, v} := by
  delta DrvfLeanZero
  intro C D _ _ _ _ _ F _ _
  exact ⟨F.rightDerivedZeroIsoSelf⟩

end Math3.Solutions.A10

end
```
-/

/-!
## Ch05ExtTor

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch05ExtTor.lean)

```
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:exto-lean"]
def ExtoLean : Prop :=
  ∀ (m n : ℕ) [NeZero n], Nat.card {x : ZMod n // m • x = 0} = Nat.gcd m n

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:exto-lean"]
theorem extoLean : ExtoLean := by
  delta ExtoLean
  intro m n _
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (G := ZMod n) m
  rw [Nat.card_zmod] at h
  rw [Nat.gcd_comm, ← h]
  rfl

end Math3.Solutions.A10

end
```
-/

/-!
## Ch06GroupCohomology

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch06GroupCohomology.lean)

```
import Mathlib.FieldTheory.Galois.Notation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:grco-lean-hilbert"]
def GrcoLeanHilbert : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (f : Gal(L/K) → Lˣ),
    (∀ g h, f (g * h) = g • f h * f g) → ∃ b : Lˣ, ∀ g, g • b / b = f g

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:grco-lean-hilbert"]
theorem grcoLeanHilbert : GrcoLeanHilbert := by
  delta GrcoLeanHilbert
  intro K L _ _ _ _ f hf
  exact groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf

end Math3.Solutions.A10

end
```
-/

/-!
## Ch07LieHochschild

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch07LieHochschild.lean)

```
import Mathlib.Algebra.Lie.Abelian
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:lieh-lean"]
def LiehLean : Prop :=
  ∀ (R L M N : Type) [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] [AddCommGroup N] [Module R N] [LieRingModule L N]
    [LieModule R L N] (f : M →ₗ⁅R,L⁆ N) (m : M),
    m ∈ LieModule.maxTrivSubmodule R L M → f m ∈ LieModule.maxTrivSubmodule R L N

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:lieh-lean"]
theorem liehLean : LiehLean := by
  delta LiehLean
  intro R L M N _ _ _ _ _ _ _ _ _ _ _ f m hm
  rw [LieModule.mem_maxTrivSubmodule] at hm ⊢
  intro x
  rw [← LieModuleHom.map_lie, hm x, map_zero]

end Math3.Solutions.A10

end
```
-/

/-!
## Ch08SpectralSequences

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch08SpectralSequences.lean)

```
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Math3.Core

section


universe u v

open CategoryTheory Limits

namespace Math3.Exercises.A10

 

@[book "exr:spsq-lean-row"]
def SpsqLeanRow : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (E : E₂CohomologicalSpectralSequence C),
    (∀ pq : ℤ × ℤ, pq.2 ≠ 0 → IsZero ((E.page 2).X pq)) →
      ∀ pq pq' : ℤ × ℤ, (E.page 2).d pq pq' = 0

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory Limits

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:spsq-lean-row"]
theorem spsqLeanRow : SpsqLeanRow.{u, v} := by
  delta SpsqLeanRow
  intro C _ _ E h pq pq'
  by_cases h1 : pq.2 = 0
  · by_cases h2 : pq'.2 = 0
    · refine (E.page 2).shape _ _ fun hr => ?_
      have h3 := congrArg Prod.snd (show pq + (2, 1 - 2) = pq' from hr)
      simp [h1, h2] at h3
    · exact (h _ h2).eq_of_tgt _ _
  · exact (h _ h1).eq_of_src _ _

end Math3.Solutions.A10

end
```
-/

/-!
## Ch09DoubleFiltered

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch09DoubleFiltered.lean)

```
import Mathlib.Algebra.Exact.Basic
import Math3.Core

section


namespace Math3.Exercises.A10

 

@[book "exr:dbcx-lean"]
def DbcxLean : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (d : A →+ A) (e : B →+ B) (f : A →+ B),
    Function.Exact d d → Function.Exact e e → (∀ a, f (d a) = e (f a)) →
      Function.Exact (fun x : A × B => (-d x.1, f x.1 + e x.2))
        (fun x : A × B => (-d x.1, f x.1 + e x.2))

 


end Math3.Exercises.A10

end

section
namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:dbcx-lean"]
theorem dbcxLean : DbcxLean := by
  delta DbcxLean
  intro A B _ _ d e f hd he hf
  rintro ⟨a, b⟩
  constructor
  · intro h
    have h1 : d a = 0 := by simpa using congrArg Prod.fst h
    have h2 : f a + e b = 0 := congrArg Prod.snd h
    obtain ⟨u, rfl⟩ := (hd a).1 h1
    obtain ⟨v, hv⟩ := (he (b + f u)).1 (by
      rw [map_add, ← hf, add_comm]; exact h2)
    exact ⟨(-u, v), by simp [hv]⟩
  · rintro ⟨⟨u, v⟩, h⟩
    have ha : a = -d u := (congrArg Prod.fst h).symm
    have hb : b = f u + e v := (congrArg Prod.snd h).symm
    have h1 : d (d u) = 0 := (hd _).2 ⟨u, rfl⟩
    have h2 : e (e v) = 0 := (he _).2 ⟨v, rfl⟩
    simp [ha, hb, h1, h2, hf]

end Math3.Solutions.A10

end
```
-/

/-!
## Ch10GrothendieckSpectralSequence

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch10GrothendieckSpectralSequence.lean)

```
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Math3.Core

section


universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Exercises.A10

 

@[book "exr:grss-lean-restriction"]
def GrssLeanRestriction : Prop :=
  ∀ (k G : Type u) [CommRing k] [Group G] (A : Rep k G) (S : Subgroup G) [S.Normal],
    IsZero (H1InfRes A S).X₁ → Mono (H1InfRes A S).g

 


end Math3.Exercises.A10

end

section
universe u

open CategoryTheory Limits groupCohomology

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:grss-lean-restriction"]
theorem grssLeanRestriction : GrssLeanRestriction.{u} := by
  delta GrssLeanRestriction
  intro k G _ _ A S _ h
  exact (H1InfRes_exact A S).mono_g (h.eq_of_src _ _)

end Math3.Solutions.A10

end
```
-/

/-!
## Ch11TriangulatedCategories

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch11TriangulatedCategories.lean)

```
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Math3.Core

section


universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Exercises.A10

 

@[book "exr:tria-lean"]
def TriaLean : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C),
    T ∈ (distinguishedTriangles : Set (Triangle C)) → T.mor₁ ≫ T.mor₂ = 0

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory Limits Pretriangulated

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:tria-lean"]
theorem triaLean : TriaLean.{u, v} := by
  delta TriaLean
  intro C _ _ _ _ _ _ T hT
  have h := contractible_distinguished T.obj₁
  obtain ⟨c, hc, _⟩ :=
    complete_distinguished_triangle_morphism _ _ h hT (𝟙 _) T.mor₁ rfl
  exact hc.symm.trans zero_comp

end Math3.Solutions.A10

end
```
-/

/-!
## Ch12DerivedCategories

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch12DerivedCategories.lean)

```
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Math3.Core

section


universe u v w

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:dcat-lean-localization"]
def DcatLeanLocalization : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (K L : CochainComplex C ℤ) (f : K ⟶ L) [QuasiIso f], IsIso (DerivedCategory.Q.map f)

 


end Math3.Exercises.A10

end

section
universe u v w

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:dcat-lean-localization"]
theorem dcatLeanLocalization : DcatLeanLocalization.{u, v, w} := by
  delta DcatLeanLocalization
  intro C _ _ _ K L f _
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  infer_instance

end Math3.Solutions.A10

end
```
-/

/-!
## Ch13TotalDerivedFunctors

[Lean source](https://github.com/AItoBit/math-books/blob/main/FormalAlgebra/Solved/A10/Ch13TotalDerivedFunctors.lean)

```
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Math3.Core

section


universe u v

open CategoryTheory

namespace Math3.Exercises.A10

 

@[book "exr:tdrf-lean"]
def TdrfLean : Prop :=
  ∀ (C D H : Type u) [Category.{v} C] [Category.{v} D] [Category.{v} H] (F : C ⥤ H)
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] (RF RF' : D ⥤ H)
    (α : F ⟶ L ⋙ RF) (β : F ⟶ L ⋙ RF') [RF.IsRightDerivedFunctor α W]
    [RF'.IsRightDerivedFunctor β W], Nonempty (RF ≅ RF')

 


end Math3.Exercises.A10

end

section
universe u v

open CategoryTheory

namespace Math3.Solutions.A10

open Math3.Exercises.A10

 

@[book "exr:tdrf-lean"]
theorem tdrfLean : TdrfLean.{u, v} := by
  delta TdrfLean
  intro C D H _ _ _ F L W _ RF RF' α β _ _
  exact ⟨Functor.rightDerivedUnique RF RF' α β W⟩

end Math3.Solutions.A10

end
```
-/
