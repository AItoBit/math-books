import Math3.A10

/-!
# Homological algebra — formal edition

Chain complexes organize maps whose successive composites vanish. Homology measures the remaining obstruction to exactness, and resolutions and spectral sequences help compute it.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A10 Homological Algebra, Chapter 1: chain complexes and homology

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch01ChainComplexes.lean) · 17 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on complexes, their cohomology and homotopies. It covers:

* cochain complexes, their cohomology and the abelian category of complexes;
* epimorphisms and exactness by covers, the five lemma and the snake lemma;
* homotopies, their action on cohomology and on composites, the homotopy category and additive
  functors;
* quasi-isomorphisms and the shift;
* the Hom complex and the total complex of a double complex.

Not stated here: the Euler characteristic, descent along a cover, the three by three lemma, an
acyclic complex that is not contractible, exact functors on complexes, truncations, the
cohomology of the Hom complex, the tensor product of complexes and its adjunction, the signs of
shifts, and the lemmas on acyclic rows. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.Refinements
import Math3.Core

 

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

 

@[book "def:chcx-complex"]
abbrev ComplexBook (V : Type u) [Category.{v} V] [Preadditive V] : Type (max u v) :=
  CochainComplex V ℤ

 

@[book "def:chcx-cohomology"]
noncomputable abbrev CohomologyBook [Abelian V] (C : CochainComplex V ℤ) (i : ℤ) : V :=
  C.homology i

 

@[book "prop:chcx-abelian"]
theorem chcx_abelian [Abelian V] : Nonempty (Abelian (CochainComplex V ℤ)) :=
  ⟨inferInstance⟩

 

@[book "prop:chcx-covers"]
theorem chcx_covers [Abelian V] {A B : V} (f : A ⟶ B) :
    Epi f ↔ ∀ ⦃X : V⦄ (x : X ⟶ B), ∃ (Y : V) (p : Y ⟶ X) (_ : Epi p) (y : Y ⟶ A),
      p ≫ x = y ≫ f :=
  epi_iff_surjective_up_to_refinements f

 

@[book "prop:chcx-exact-covers"]
theorem chcx_exact_covers [Abelian V] (S : ShortComplex V) :
    S.Exact ↔ ∀ ⦃X : V⦄ (x : X ⟶ S.X₂) (_ : x ≫ S.g = 0),
      ∃ (Y : V) (p : Y ⟶ X) (_ : Epi p) (y : Y ⟶ S.X₁), p ≫ x = y ≫ S.f :=
  S.exact_iff_exact_up_to_refinements

 

@[book "thm:chcx-five"]
theorem chcx_five [Abelian V] {R₁ R₂ : ComposableArrows V 4} (hR₁ : R₁.Exact)
    (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂) (h₀ : Epi (ComposableArrows.app' φ 0))
    (h₁ : IsIso (ComposableArrows.app' φ 1)) (h₃ : IsIso (ComposableArrows.app' φ 3))
    (h₄ : Mono (ComposableArrows.app' φ 4)) : IsIso (ComposableArrows.app' φ 2) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono hR₁ hR₂ φ h₀ h₁ h₃ h₄

 

@[book "thm:chcx-snake"]
theorem chcx_snake [Abelian V] (S : ShortComplex.SnakeInput V) :
    S.composableArrows.Exact :=
  S.snake_lemma

 

@[book "def:chcx-homotopy"]
abbrev HomotopyBook [Preadditive V] {A B : CochainComplex V ℤ} (f g : A ⟶ B) : Type v :=
  Homotopy f g

 

@[book "prop:chcx-homotopy-cohomology"]
theorem chcx_homotopy_cohomology [Abelian V] {A B : CochainComplex V ℤ} {f g : A ⟶ B}
    (h : Homotopy f g) (i : ℤ) :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i :=
  h.homologyMap_eq i

 

@[book "prop:chcx-homotopy-ideal"]
theorem chcx_homotopy_ideal [Preadditive V] {A B : CochainComplex V ℤ} :
    Equivalence (fun f g : A ⟶ B => Nonempty (Homotopy f g)) ∧
    ∀ {A' B' : CochainComplex V ℤ} (e : A' ⟶ A) (h : B ⟶ B') {f g : A ⟶ B},
      Nonempty (Homotopy f g) → Nonempty (Homotopy (e ≫ f ≫ h) (e ≫ g ≫ h)) := by
  refine ⟨⟨fun f => ⟨Homotopy.refl f⟩, fun ⟨s⟩ => ⟨s.symm⟩, fun ⟨s⟩ ⟨t⟩ => ⟨s.trans t⟩⟩, ?_⟩
  intro A' B' e h f g hs
  obtain ⟨s⟩ := hs
  exact ⟨(s.compRight h).compLeft e⟩

 

@[book "def:chcx-homotopy-category"]
abbrev HomotopyCategoryBook (V : Type u) [Category.{v} V] [Preadditive V] : Type (max u v) :=
  HomotopyCategory V (ComplexShape.up ℤ)

 

@[book "prop:chcx-additive-homotopy"]
theorem chcx_additive_homotopy [Preadditive V] {W : Type*} [Category W] [Preadditive W]
    (F : V ⥤ W) [F.Additive] {A B : CochainComplex V ℤ} {f g : A ⟶ B} (h : Homotopy f g) :
    Nonempty (Homotopy ((F.mapHomologicalComplex _).map f)
      ((F.mapHomologicalComplex _).map g)) :=
  ⟨F.mapHomotopy h⟩

 

@[book "def:chcx-quasi-isomorphism"]
def IsQuasiIsoBook [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) : Prop :=
  ∀ i, IsIso (HomologicalComplex.homologyMap f i)

 

theorem chcx_quasi_isomorphism [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) :
    QuasiIso f ↔ IsQuasiIsoBook f := by
  rw [quasiIso_iff]
  exact forall_congr' fun i => quasiIsoAt_iff_isIso_homologyMap f i

 

@[book "def:chcx-shift"]
abbrev ShiftBook [Preadditive V] (n : ℤ) : CochainComplex V ℤ ⥤ CochainComplex V ℤ :=
  shiftFunctor (CochainComplex V ℤ) n

 
theorem chcx_shift [Preadditive V] (C : CochainComplex V ℤ) (n i j : ℤ) :
    ((shiftFunctor (CochainComplex V ℤ) n).obj C).X i = C.X (i + n) ∧
    ((shiftFunctor (CochainComplex V ℤ) n).obj C).d i j = n.negOnePow • C.d (i + n) (j + n) :=
  ⟨rfl, CochainComplex.shiftFunctor_obj_d' C n i j⟩

 

@[book "def:chcx-hom-complex"]
noncomputable abbrev HomComplexBook [Preadditive V] (A B : CochainComplex V ℤ) :
    CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.HomComplex A B

 

@[book "def:chcx-total"]
noncomputable abbrev TotalBook [Preadditive V]
    (C : HomologicalComplex₂ V (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [C.HasTotal (ComplexShape.up ℤ)] : CochainComplex V ℤ :=
  C.total (ComplexShape.up ℤ)

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 2: long exact sequences

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch02LongExactSequences.lean) · 7 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the long exact cohomology sequence and the cone. It covers:

* the long exact sequence of a short exact sequence of complexes and its naturality;
* the cone of a morphism of complexes, and that the cone decides quasi-isomorphisms;
* the rotation of the cone, and the exact sequence of homotopy classes into the cone triangle.

Not stated here: the connecting morphism on cocycles, the Bockstein sequence, the exact
sequence of the cone and its connecting morphism, contractible cones, the cone and the quotient,
the sign of the triangle, degreewise split sequences, the cylinder, the Mayer-Vietoris
sequence, the sequence of a triple and filtered colimits. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Math3.Core

 

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

 

@[book "thm:lexh-long-exact"]
theorem lexh_long_exact [Abelian V] {S : ShortComplex (CochainComplex V ℤ)}
    (hS : S.ShortExact) (i j : ℤ) (hij : i + 1 = j) :
    (ShortComplex.mk _ _ (hS.δ_comp i j hij)).Exact ∧
    (ShortComplex.mk (HomologicalComplex.homologyMap S.f i)
      (HomologicalComplex.homologyMap S.g i) (by
        rw [← HomologicalComplex.homologyMap_comp, S.zero,
          HomologicalComplex.homologyMap_zero])).Exact ∧
    (ShortComplex.mk _ _ (hS.comp_δ i j hij)).Exact :=
  ⟨hS.homology_exact₁ i j hij, hS.homology_exact₂ i, hS.homology_exact₃ i j hij⟩

 

@[book "prop:lexh-natural"]
theorem lexh_natural [Abelian V] {S₁ S₂ : ShortComplex (CochainComplex V ℤ)} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i j : ℤ) (hij : i + 1 = j) :
    HomologicalComplex.homologyMap S₁.f i ≫ HomologicalComplex.homologyMap φ.τ₂ i =
      HomologicalComplex.homologyMap φ.τ₁ i ≫ HomologicalComplex.homologyMap S₂.f i ∧
    HomologicalComplex.homologyMap S₁.g i ≫ HomologicalComplex.homologyMap φ.τ₃ i =
      HomologicalComplex.homologyMap φ.τ₂ i ≫ HomologicalComplex.homologyMap S₂.g i ∧
    hS₁.δ i j hij ≫ HomologicalComplex.homologyMap φ.τ₁ j =
      HomologicalComplex.homologyMap φ.τ₃ i ≫ hS₂.δ i j hij := by
  refine ⟨?_, ?_, HomologicalComplex.HomologySequence.δ_naturality φ hS₁ hS₂ i j hij⟩ <;>
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  · rw [φ.comm₁₂]
  · rw [φ.comm₂₃]

 

@[book "def:lexh-cone"]
noncomputable abbrev ConeBook [Preadditive V] [HasBinaryBiproducts V] {A B : CochainComplex V ℤ}
    (f : A ⟶ B) : CochainComplex V ℤ :=
  CochainComplex.mappingCone f

 

@[book "cor:lexh-cone-qis"]
theorem lexh_cone_qis [Abelian V] {A B : CochainComplex V ℤ} (f : A ⟶ B) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic V).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

 

@[book "thm:lexh-rotation"]
theorem lexh_rotation [Preadditive V] [HasBinaryBiproducts V] {A B : CochainComplex V ℤ}
    (f : A ⟶ B) :
    Nonempty (HomotopyEquiv ((shiftFunctor (CochainComplex V ℤ) (1 : ℤ)).obj A)
      (CochainComplex.mappingCone (CochainComplex.mappingCone.inr f))) :=
  ⟨CochainComplex.mappingCone.rotateHomotopyEquiv f⟩

 

@[book "cor:lexh-hom-sequence"]
theorem lexh_hom_sequence [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]
    {A B : CochainComplex V ℤ} (f : A ⟶ B) (X : HomotopyCategory V (ComplexShape.up ℤ))
    (g : X ⟶ (HomotopyCategory.quotient V _).obj B)
    (hg : g ≫ (HomotopyCategory.quotient V _).map (CochainComplex.mappingCone.inr f) = 0) :
    ∃ h : X ⟶ (HomotopyCategory.quotient V _).obj A,
      g = h ≫ (HomotopyCategory.quotient V _).map f :=
  Pretriangulated.Triangle.coyoneda_exact₂ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) g hg

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 3: resolutions

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch03Resolutions.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on projective and injective objects and resolutions. It covers:

* projective and injective objects, enough of them, and resolutions;
* adjoints of exact functors, and lifting through an exact sequence;
* the comparison theorem and the uniqueness of resolutions up to homotopy;
* Grothendieck categories and their injectives;
* the projective dimension.

Not stated here: the opening example over a ring of three elements, the independence of the
choice, the horseshoe lemma, injective sheaves and the lack of projective sheaves, the pushout of
a mono, resolutions of complexes and maps into complexes of injectives, Schanuel's lemma,
syzygies and the test by one resolution, minimal free resolutions, essential extensions and
injective hulls, and minimal injective resolutions. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Abelian.Refinements
import Math3.Core

 

universe v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

 

@[book "def:resl-projective-injective"]
def IsProjectiveInjectiveBook (P I : V) : Prop :=
  (∀ {B C : V} (g : B ⟶ C) [Epi g] (x : P ⟶ C), ∃ y : P ⟶ B, y ≫ g = x) ∧
    (∀ {A B : V} (f : A ⟶ B) [Mono f] (x : A ⟶ I), ∃ y : B ⟶ I, f ≫ y = x)

 

theorem resl_projective_injective (P I : V) :
    (Projective P ↔ ∀ {B C : V} (g : B ⟶ C) [Epi g] (x : P ⟶ C), ∃ y : P ⟶ B, y ≫ g = x) ∧
    (Injective I ↔ ∀ {A B : V} (f : A ⟶ B) [Mono f] (x : A ⟶ I), ∃ y : B ⟶ I, f ≫ y = x) :=
  ⟨⟨fun h _ _ g _ x => h.factors x g, fun h => ⟨fun f e _ => h e f⟩⟩,
    ⟨fun h _ _ f _ x => h.factors x f, fun h => ⟨fun g f _ => h f g⟩⟩⟩

 

@[book "def:resl-enough"]
abbrev EnoughInjectivesBook (V : Type u) [Category.{v} V] : Prop :=
  EnoughInjectives V

 

@[book "def:resl-resolution"]
abbrev InjectiveResolutionBook [Abelian V] (M : V) : Type (max u v) :=
  InjectiveResolution M

 

@[book "prop:resl-adjoint"]
theorem resl_adjoint {W : Type*} [Category W] (F : V ⥤ W) (G : W ⥤ V) (adj : F ⊣ G) :
    (F.PreservesMonomorphisms → ∀ I : W, Injective I → Injective (G.obj I)) ∧
    (G.PreservesEpimorphisms → ∀ P : V, Projective P → Projective (F.obj P)) :=
  ⟨fun _ I hI => adj.map_injective I hI, fun _ P hP => adj.map_projective P hP⟩

 

@[book "lem:resl-lift"]
theorem resl_lift [Abelian V] (S : ShortComplex V) (hS : S.Exact) {P : V} [Projective P]
    (x : P ⟶ S.X₂) (hx : x ≫ S.g = 0) : ∃ y : P ⟶ S.X₁, y ≫ S.f = x := by
  obtain ⟨A', π, _, x₁, h⟩ := hS.exact_up_to_refinements x hx
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) π
  exact ⟨s ≫ x₁, by rw [Category.assoc, ← h, ← Category.assoc, hs, Category.id_comp]⟩

 

@[book "thm:resl-comparison"]
theorem resl_comparison [Abelian V] {M N : V} (f : M ⟶ N) (P : ProjectiveResolution M)
    (Q : ProjectiveResolution N) :
    (∃ φ : P.complex ⟶ Q.complex, φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f) ∧
    ∀ φ ψ : P.complex ⟶ Q.complex, φ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f →
      ψ ≫ Q.π = P.π ≫ (ChainComplex.single₀ V).map f → Nonempty (Homotopy φ ψ) :=
  ⟨⟨ProjectiveResolution.lift f P Q, ProjectiveResolution.lift_commutes f P Q⟩,
    fun φ ψ hφ hψ => ⟨ProjectiveResolution.liftHomotopy f φ ψ hφ hψ⟩⟩

 

@[book "cor:resl-unique"]
theorem resl_unique [Abelian V] {M : V} (I J : InjectiveResolution M) :
    Nonempty (HomotopyEquiv I.cocomplex J.cocomplex) :=
  ⟨InjectiveResolution.homotopyEquiv I J⟩

 

@[book "def:resl-grothendieck-category"]
abbrev IsGrothendieckBook (V : Type u) [Category.{v} V] [Abelian V] : Prop :=
  IsGrothendieckAbelian.{v} V

 

@[book "thm:resl-grothendieck"]
theorem resl_grothendieck [Abelian V] [IsGrothendieckAbelian.{v} V] : EnoughInjectives V :=
  inferInstance

 

@[book "def:resl-dimension"]
noncomputable abbrev ProjectiveDimensionBook [Abelian V] (M : V) : WithBot ℕ∞ :=
  projectiveDimension M

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 4: derived functors

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch04DerivedFunctors.lean) · 8 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on right and left derived functors and sheaf cohomology. It covers:

* the right and the left derived functors, and their vanishing on injective objects;
* the Mittag-Leffler condition;
* sheaf cohomology, flasque sheaves and flasque kernels;
* the Mayer-Vietoris sequence for two open sets.

Not stated here: the long exact sequence of derived functors, delta functors, effaceable
functors and universality, acyclic objects and dimension shifting, acyclic resolutions,
composition with an exact functor, the derived functors of the limit of a tower and the Milnor
sequence, the pullback of classes, local vanishing, the acyclicity of flasque sheaves, closed
subsets, finite spaces, the interval and the circle. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.MayerVietoris
import Math3.Core

 

universe w v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V] {W : Type*} [Category W]

 

@[book "def:drvf-right"]
noncomputable abbrev RightDerivedBook [Abelian V] [HasInjectiveResolutions V] [Abelian W]
    (F : V ⥤ W) [F.Additive] (i : ℕ) : V ⥤ W :=
  F.rightDerived i

 

@[book "def:drvf-left"]
noncomputable abbrev LeftDerivedBook [Abelian V] [HasProjectiveResolutions V] [Abelian W]
    (F : V ⥤ W) [F.Additive] (i : ℕ) : V ⥤ W :=
  F.leftDerived i

 

theorem drvf_independent [Abelian V] [HasInjectiveResolutions V] [Abelian W] (F G : V ⥤ W)
    [F.Additive] [G.Additive] :
    (∀ (A : V) [Injective A] (i : ℕ), IsZero ((F.rightDerived (i + 1)).obj A)) ∧
    ∀ (_ : F ⟶ G) (i : ℕ), Nonempty (F.rightDerived i ⟶ G.rightDerived i) :=
  ⟨fun A _ i => F.isZero_rightDerived_obj_injective_succ i A,
    fun α i => ⟨NatTrans.rightDerived α i⟩⟩

 

@[book "def:drvf-mittag-leffler"]
abbrev IsMittagLefflerBook (M : ℕᵒᵖ ⥤ Type u) : Prop :=
  M.IsMittagLeffler

 

@[book "def:drvf-sheaf-cohomology"]
abbrev SheafCohomologyBook {X : Type u} [TopologicalSpace X]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (i : ℕ) :
    Type w :=
  F.H i

 

@[book "def:drvf-flasque"]
abbrev IsFlasqueBook {X : TopCat.{u}} (F : TopCat.Sheaf AddCommGrpCat.{u} X) : Prop :=
  F.IsFlasque

 

@[book "lem:drvf-flasque-sequence"]
theorem drvf_flasque_sequence {X : TopCat.{u}}
    {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)} (hS : S.ShortExact) [S.X₁.IsFlasque] :
    (∀ U : TopologicalSpace.Opens X, Epi (S.g.1.app (Opposite.op U))) ∧
    (S.X₂.IsFlasque → S.X₃.IsFlasque) :=
  ⟨fun _ => TopCat.Sheaf.IsFlasque.epi_of_shortExact hS,
    fun _ => TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS⟩

 

@[book "thm:drvf-mayer-vietoris"]
theorem drvf_mayer_vietoris {X : Type u} [TopologicalSpace X]
    [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (U V : TopologicalSpace.Opens X)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁) :
    ((Opens.mayerVietorisSquare U V).sequence F n₀ n₁ h).Exact :=
  (Opens.mayerVietorisSquare U V).sequence_exact F n₀ n₁ h

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 5: Ext and Tor

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch05ExtTor.lean) · 5 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the functors Ext and Tor. It covers:

* the functor Tor and flatness by injectivity on ideals;
* the functor Ext and the projective dimension by the vanishing of Ext;
* the class of an extension and its naturality.

Not stated here: the balance of Tor and of Ext, Tor of abelian groups, Ext over a principal
ideal domain, the extension of the rationals by the integers, the class by a resolution, the
bijection between extensions and Ext, the Baer sum, Yoneda extensions and the Yoneda product,
the Koszul complex, the global dimension, Auslander's test, polynomial rings and Morita
invariance, graded resolutions and Hilbert's syzygy theorem, the Künneth theorem and the
universal coefficients. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Flat.Tensor
import Math3.Core

 

universe w v u

open CategoryTheory Limits

namespace Math3.A10

variable {V : Type u} [Category.{v} V]

 

@[book "def:exto-tor"]
noncomputable abbrev TorBook (R : Type u) [CommRing R] (i : ℕ) :
    ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  Tor (ModuleCat.{u} R) i

 

theorem exto_flat (R : Type u) [CommRing R] (N : Type v) [AddCommGroup N] [Module R N] :
    Module.Flat R N ↔
      ∀ ⦃I : Ideal R⦄, I.FG → Function.Injective (LinearMap.rTensor N I.subtype) :=
  Module.Flat.iff_rTensor_injective

 

@[book "def:exto-ext"]
abbrev ExtBook [Abelian V] [HasExt.{w} V] (M N : V) (i : ℕ) : Type w :=
  Abelian.Ext M N i

 

theorem exto_dimension [Abelian V] [HasExt.{w} V] (M : V) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔
      ∀ (i : ℕ) (_ : n + 1 ≤ i) ⦃X : V⦄ (e : Abelian.Ext M X i), e = 0 :=
  hasProjectiveDimensionLT_iff M (n + 1)

 

@[book "def:exto-class"]
noncomputable abbrev ExtClassBook [Abelian V] [HasExt.{w} V] {S : ShortComplex V}
    (hS : S.ShortExact) : Abelian.Ext S.X₃ S.X₁ 1 :=
  hS.extClass

 

@[book "prop:exto-morphism"]
theorem exto_morphism [Abelian V] [HasExt.{w} V] {S₁ S₂ : ShortComplex V}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (f : S₁ ⟶ S₂) :
    h₁.extClass.comp (Abelian.Ext.mk₀ f.τ₁) (add_zero 1) =
      (Abelian.Ext.mk₀ f.τ₃).comp h₂.extClass (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality h₁ h₂ f

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 6: group cohomology

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch06GroupCohomology.lean) · 9 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the cohomology and the homology of groups. It covers:

* group cohomology and group homology, and the bar resolution;
* the first homology group with trivial coefficients;
* the cohomology of a finite cyclic group;
* the Schur-Zassenhaus theorem, in the existence part;
* Shapiro's lemma;
* Hilbert's Theorem 90.

Not stated here: crossed homomorphisms and the augmentation ideal, free groups, complements and
the first cohomology group, extensions and the second cohomology group, the mean value over the
group and the order that kills, coinduced modules, restriction and corestriction, Sylow
subgroups, the cup product and its rules, the cohomology ring of a cyclic group, profinite
groups and discrete modules, the additive group of a field, Kummer and Artin-Schreier theory,
crossed products and the Brauer group, and cyclic algebras. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Math3.Core

 

universe u

open CategoryTheory TensorProduct

namespace Math3.A10

 

@[book "def:grco-cohomology"]
noncomputable abbrev GroupCohomologyBook {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (n : ℕ) : ModuleCat k :=
  groupCohomology A n

 

@[book "def:grco-homology"]
noncomputable abbrev GroupHomologyBook {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (n : ℕ) : ModuleCat k :=
  groupHomology A n

 

@[book "thm:grco-bar"]
theorem grco_bar (k G : Type u) [CommRing k] [Group G] :
    QuasiIso (Rep.barResolution k G).π ∧
      ∀ n, Projective ((Rep.barResolution k G).complex.X n) :=
  ⟨inferInstance, fun _ => inferInstance⟩

 

@[book "prop:grco-h1-homology"]
theorem grco_h1_homology {k G : Type u} [CommRing k] [Group G] (A : Rep k G) [A.IsTrivial] :
    Nonempty (groupHomology.H1 A ≃+ (Additive (Group.Abelianization G)) ⊗[ℤ] A) :=
  ⟨groupHomology.H1AddEquivOfIsTrivial A⟩

 

@[book "thm:grco-cyclic"]
theorem grco_cyclic {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] (A : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (i : ℕ) [NeZero i] (he : Even i) (j : ℕ) (ho : Odd j) :
    Nonempty (groupCohomology A i ≅ (Rep.FiniteCyclicGroup.normHomCompSub A g).homology) ∧
    Nonempty (groupCohomology A j ≅ (Rep.FiniteCyclicGroup.subCompNormHom A g).homology) :=
  ⟨⟨Rep.FiniteCyclicGroup.groupCohomologyIsoEven (A := A) (g := g) (hg := hg) i he⟩,
    ⟨Rep.FiniteCyclicGroup.groupCohomologyIsoOdd (A := A) (g := g) (hg := hg) j ho⟩⟩

 

@[book "thm:grco-schur-zassenhaus"]
theorem grco_schur_zassenhaus {E : Type u} [Group E] {A : Subgroup E} [A.Normal]
    (hA : Nat.Coprime (Nat.card A) A.index) : ∃ H : Subgroup E, Subgroup.IsComplement' A H :=
  Subgroup.exists_right_complement'_of_coprime hA

 

@[book "thm:grco-shapiro"]
theorem grco_shapiro {k G : Type u} [CommRing k] [Group G] {H : Subgroup G} (B : Rep k H)
    (n : ℕ) : Nonempty (groupCohomology (Rep.coind H.subtype B) n ≅ groupCohomology B n) :=
  ⟨groupCohomology.coindIso B n⟩

 

@[book "thm:grco-hilbert-90"]
theorem grco_hilbert_90 {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (f : (L ≃ₐ[K] L) → Lˣ) (hf : groupCohomology.IsMulCocycle₁ f) :
    groupCohomology.IsMulCoboundary₁ f :=
  groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 7: Lie algebra and Hochschild cohomology

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch07LieHochschild.lean) · 2 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the cohomology of Lie algebras and of associative algebras. It
covers:

* the universal property of the enveloping algebra;
* abelian extensions of Lie algebras and their two-cocycles.

Not stated here: the theorem of Poincare, Birkhoff and Witt, Lie algebra cohomology as Ext and
the Chevalley-Eilenberg resolution, the first cohomology group and derivations, the Casimir
element and Whitehead's lemmas, complete reducibility, Hochschild cohomology and its relation
to Ext, separable algebras, square zero extensions, deformations and the obstruction class,
Wedderburn's principal theorem, the theorem of Hochschild, Kostant and Rosenberg, the dual
numbers, and the theorem of Levi. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.UniversalEnveloping
import Math3.Core

 

open Function LieModule.Cohomology

namespace Math3.A10

attribute [local instance 100] LieRing.ofAssociativeRing

 

@[book "prop:lieh-enveloping"]
theorem lieh_enveloping {R L A : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Ring A]
    [Algebra R A] (f : L →ₗ⁅R⁆ A) :
    ∃! g : UniversalEnvelopingAlgebra R L →ₐ[R] A,
      ∀ x, g (UniversalEnvelopingAlgebra.ι R x) = f x :=
  ⟨UniversalEnvelopingAlgebra.lift R f, fun x => UniversalEnvelopingAlgebra.lift_ι_apply R f x,
    fun g hg => (UniversalEnvelopingAlgebra.lift_unique R f g).mp (funext hg)⟩

 

theorem lieh_extensions {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing M]
    [LieAlgebra R M] [IsLieAbelian M] (E : LieAlgebra.Extension R M L) {s₁ s₂ : L →ₗ[R] E.L}
    (hs₁ : LeftInverse E.proj s₁) (hs₂ : LeftInverse E.proj s₂) :
    letI := E.ringModuleOf
    letI := E.lieModuleOf
    d₁₂ R L M (E.oneCochainOfTwoSplitting hs₁ hs₂) = E.twoCocycleOf hs₁ - E.twoCocycleOf hs₂ :=
  E.d₁₂_oneCochainOfTwoSplitting hs₁ hs₂

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 8: spectral sequences

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch08SpectralSequences.lean) · 2 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on spectral sequences. It covers:

* spectral sequences, their pages, differentials and morphisms.

Not stated here: cycles and boundaries inside the first page, the limit in the first quadrant,
exact couples and the derived couple, explicit pages, filtered complexes over a field,
convergence, edge morphisms, the comparison theorem, the five-term exact sequence, two rows
and two columns, extension problems, and spectral sequences with products. The handbook gives
the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.SpectralSequence.Basic
import Math3.Core

 

universe v u

open CategoryTheory

namespace Math3.A10

 

@[book "def:spsq-spectral-sequence"]
abbrev SpectralSequenceBook (C : Type u) [Category.{v} C] [Abelian C] (a : ℤ) :=
  CohomologicalSpectralSequence C a

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 9: double complexes and filtered complexes

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch09DoubleFiltered.lean) · 2 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the spectral sequences of filtered complexes and of double
complexes. It covers:

* filtered complexes of modules.

Not stated here: the spectral sequence of a filtered complex, the first differential, the
agreement with the exact couple, bounded filtrations and filtrations that are bounded below, the
comparison of filtered complexes, the two spectral sequences of a double complex, staircases,
pages from ranks, exact lines in a half plane, resolutions in each degree, change of rings, the
Kunneth spectral sequence, and the half plane of $\mathbb{Z}/4$. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Math3.Core

 

universe v u

open CategoryTheory

namespace Math3.A10

 

@[book "def:dbcx-filtered"]
structure FilteredComplexBook (R : Type u) [Ring R] where
   
  complex : CochainComplex (ModuleCat.{v} R) ℤ
   
  filt : ℤ → ∀ n : ℤ, Submodule R (complex.X n)
   
  antitone : ∀ p n, filt (p + 1) n ≤ filt p n
   
  d_mem : ∀ p n m (x : complex.X n), x ∈ filt p n → (complex.d n m).hom x ∈ filt p m

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 10: the Grothendieck spectral sequence

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch10GrothendieckSpectralSequence.lean) · 1 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the Grothendieck spectral sequence and its uses. It covers:

* the inflation-restriction sequence in degree one.

Not stated here: hyperderived functors and Cartan-Eilenberg resolutions, the two spectral
sequences of a complex, the Grothendieck spectral sequence and its low corner, the spectral
sequence of Lyndon, Hochschild and Serre, coprime orders, the transgression, Hopf's formula,
the Leray spectral sequence, Cech cohomology and its comparison with derived functors, and
Brauer groups in a tower. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Math3.Core

 

universe u

open CategoryTheory groupCohomology

namespace Math3.A10

 

theorem grss_inflation_restriction {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (S : Subgroup G) [S.Normal] :
    Mono (H1InfRes A S).f ∧ (H1InfRes A S).Exact :=
  ⟨inferInstance, H1InfRes_exact A S⟩

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 11: triangulated categories

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch11TriangulatedCategories.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on triangulated categories. It covers:

* triangulated categories and the octahedral axiom;
* the composites in a distinguished triangle, the long exact sequences, the third object, and
  monomorphisms in a distinguished triangle;
* the homotopy category as a triangulated category;
* homological functors, and adjoints of triangulated functors;
* localizations and the calculus of fractions;
* triangulated subcategories and the calculus of fractions of a Verdier quotient.

Not stated here: compact objects and generators, the Grothendieck group, the universal property
and the kernel of the Verdier quotient, functorial cones, Brown representability, and homotopy
colimits. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated
import Mathlib.CategoryTheory.Localization.CalculusOfFractions
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Math3.Core

 

universe v u v' u'

open CategoryTheory Limits Pretriangulated

namespace Math3.A10

 

@[book "def:tria-triangulated"]
abbrev IsTriangulatedBook (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] : Prop :=
  IsTriangulated C

 

@[book "prop:tria-composites"]
theorem tria_composites {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) :
    T.mor₁ ≫ T.mor₂ = 0 ∧ T.mor₂ ≫ T.mor₃ = 0 ∧ T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 :=
  ⟨comp_distTriang_mor_zero₁₂ T hT, comp_distTriang_mor_zero₂₃ T hT,
    comp_distTriang_mor_zero₃₁ T hT⟩

 

@[book "prop:tria-long-exact"]
theorem tria_long_exact {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) (W : C) :
    (∀ f : W ⟶ T.obj₂, f ≫ T.mor₂ = 0 → ∃ g : W ⟶ T.obj₁, f = g ≫ T.mor₁) ∧
      (∀ f : T.obj₂ ⟶ W, T.mor₁ ≫ f = 0 → ∃ g : T.obj₃ ⟶ W, f = T.mor₂ ≫ g) :=
  ⟨fun f hf => Triangle.coyoneda_exact₂ T hT f hf, fun f hf => Triangle.yoneda_exact₂ T hT f hf⟩

 

@[book "prop:tria-five"]
theorem tria_five {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T T' : Triangle C}
    (φ : T ⟶ T') (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C) :
    (IsIso φ.hom₁ → IsIso φ.hom₂ → IsIso φ.hom₃) ∧ (IsZero T.obj₃ ↔ IsIso T.mor₁) :=
  ⟨fun h₁ h₂ => isIso₃_of_isIso₁₂ φ hT hT' h₁ h₂, T.isZero₃_iff_isIso₁ hT⟩

 

theorem tria_mono_splits {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (T : Triangle C)
    (hT : T ∈ distTriang C) : Mono T.mor₁ ↔ T.mor₃ = 0 :=
  (T.mor₃_eq_zero_iff_mono₁ hT).symm

 

@[book "thm:tria-homotopy-category"]
theorem tria_homotopy_category (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] : IsTriangulated (HomotopyCategory C (ComplexShape.up ℤ)) :=
  inferInstance

 

@[book "def:tria-homological"]
abbrev IsHomologicalBook {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {A : Type u'} [Category.{v'} A] [Abelian A] (F : C ⥤ A) : Prop :=
  F.IsHomological

 

@[book "thm:tria-adjoint"]
theorem tria_adjoint {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) [F.CommShift ℤ] [G.CommShift ℤ] [adj.CommShift ℤ] [F.IsTriangulated] :
    G.IsTriangulated :=
  adj.isTriangulated_rightAdjoint

 

@[book "def:tria-localization"]
abbrev IsLocalizationBook {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L : C ⥤ D) (W : MorphismProperty C) : Prop :=
  L.IsLocalization W

 

@[book "def:tria-calculus"]
abbrev HasCalculusOfFractionsBook {C : Type u} [Category.{v} C] (W : MorphismProperty C) :
    Prop :=
  W.HasRightCalculusOfFractions

 

@[book "thm:tria-fractions"]
theorem tria_fractions {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [W.HasRightCalculusOfFractions]
    {X Y : C} :
    (∀ f : L.obj X ⟶ L.obj Y,
        ∃ φ : W.RightFraction X Y, f = φ.map L (Localization.inverts L W)) ∧
      ∀ f₁ f₂ : X ⟶ Y, L.map f₁ = L.map f₂ ↔ ∃ (X' : C) (s : X' ⟶ X) (_ : W s), s ≫ f₁ = s ≫ f₂ :=
  ⟨fun f => Localization.exists_rightFraction L W f,
    fun f₁ f₂ => MorphismProperty.map_eq_iff_precomp L W f₁ f₂⟩

 

@[book "def:tria-thick"]
abbrev IsTriangulatedSubcategoryBook {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (P : ObjectProperty C) : Prop :=
  P.IsTriangulated

 

theorem tria_verdier_quotient {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (P : ObjectProperty C) [P.IsTriangulated] :
    P.trW.HasLeftCalculusOfFractions ∧ P.trW.HasRightCalculusOfFractions :=
  ⟨inferInstance, inferInstance⟩

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 12: derived categories

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch12DerivedCategories.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on derived categories. It covers:

* the derived category, the morphisms as roofs, and homotopic morphisms;
* the triangulated structure and the triangle of a short exact sequence;
* morphisms out of K-projective and into K-injective complexes, and bounded below complexes of
  injective objects;
* the abelian category in degree $0$, and Ext as morphisms of the derived category;
* K-injective and K-projective complexes, and t-structures.

Not stated here: direct sums in the derived category of modules, small resolutions over a
Noetherian ring, the closure properties of K-projective complexes, resolutions without bounds,
sheaves and Grothendieck categories, hereditary rings and their complexes, the class of a
complex with two cohomology groups, the heart of a t-structure, the tilted t-structure, perfect
complexes, cells, direct summands, compact objects, and rings of finite global dimension. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Math3.Core

 

universe w w' v u

open CategoryTheory Limits Pretriangulated

namespace Math3.A10

 

theorem dcat_homotopy {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {K L : CochainComplex C ℤ} {f g : K ⟶ L} (h : Homotopy f g) :
    DerivedCategory.Q.map f = DerivedCategory.Q.map g :=
  DerivedCategory.Q_map_eq_of_homotopy _ h

 

@[book "def:dcat-derived-category"]
abbrev DerivedCategoryBook (C : Type u) [Category.{v} C] [Abelian C]
    [HasDerivedCategory.{w} C] : Type (max u v) :=
  DerivedCategory C

 

@[book "prop:dcat-roofs"]
theorem dcat_roofs {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {X Y : CochainComplex C ℤ} (f : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    (∃ (X' : CochainComplex C ℤ) (s : X' ⟶ X) (_ : IsIso (DerivedCategory.Q.map s))
        (g : X' ⟶ Y), f = inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g) ∧
      ∃ (Y' : CochainComplex C ℤ) (g : X ⟶ Y') (s : Y ⟶ Y')
        (_ : IsIso (DerivedCategory.Q.map s)),
        f = DerivedCategory.Q.map g ≫ inv (DerivedCategory.Q.map s) :=
  ⟨DerivedCategory.right_fac f, DerivedCategory.left_fac f⟩

 

@[book "thm:dcat-triangulated"]
theorem dcat_triangulated {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] :
    IsTriangulated (DerivedCategory C) ∧ (DerivedCategory.Qh (C := C)).IsTriangulated ∧
      ∀ {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact),
        DerivedCategory.triangleOfSES hS ∈ distTriang (DerivedCategory C) :=
  ⟨inferInstance, inferInstance, fun hS => DerivedCategory.triangleOfSES_distinguished hS⟩

 

@[book "prop:dcat-hom"]
theorem dcat_hom {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P I : CochainComplex C ℤ) [P.IsKProjective] [I.IsKInjective]
    (X : HomotopyCategory C (ComplexShape.up ℤ)) :
    Function.Bijective (DerivedCategory.Qh.map :
      ((HomotopyCategory.quotient _ _).obj P ⟶ X) → _) ∧
    Function.Bijective (DerivedCategory.Qh.map :
      (X ⟶ (HomotopyCategory.quotient _ _).obj I) → _) :=
  ⟨CochainComplex.IsKProjective.Qh_map_bijective P X,
    CochainComplex.IsKInjective.Qh_map_bijective X I⟩

 

@[book "thm:dcat-embedding"]
theorem dcat_embedding (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] :
    (DerivedCategory.singleFunctor C 0).Full ∧ (DerivedCategory.singleFunctor C 0).Faithful :=
  ⟨inferInstance, inferInstance⟩

 

@[book "thm:dcat-ext"]
theorem dcat_ext {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    [HasDerivedCategory.{w'} C] (A B : C) (n : ℕ) :
    Nonempty (Abelian.Ext.{w} A B n ≃ ShiftedHom ((DerivedCategory.singleFunctor C 0).obj A)
      ((DerivedCategory.singleFunctor C 0).obj B) (n : ℤ)) :=
  ⟨Abelian.Ext.homEquiv⟩

 

@[book "thm:dcat-injectives"]
theorem dcat_injectives {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (X : HomotopyCategory C (ComplexShape.up ℤ)) (I : CochainComplex C ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ n : ℤ, Injective (I.X n)] :
    Function.Bijective (DerivedCategory.Qh.map :
      (X ⟶ (HomotopyCategory.quotient _ _).obj I) → _) :=
  haveI := I.isKInjective_of_injective d
  CochainComplex.IsKInjective.Qh_map_bijective X I

 

@[book "def:dcat-k-injective"]
abbrev IsKInjectiveBook {C : Type u} [Category.{v} C] [Abelian C] (I : CochainComplex C ℤ) :
    Prop :=
  I.IsKInjective

 

@[book "def:dcat-t-structure"]
abbrev TStructureBook (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :=
  Triangulated.TStructure C

end Math3.A10
```
-/

/-!
## A10 Homological Algebra, Chapter 13: total derived functors

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A10/Ch13TotalDerivedFunctors.lean) · 2 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on total derived functors. It covers:

* total derived functors by their universal property;
* the existence of the total right derived functor on bounded below complexes, as a triangulated
  functor, for a category with enough injective objects.

Not stated here: adapted classes and the general existence theorem, the four adapted classes,
the derived functor of a composite and its spectral sequence, derived Hom and the derived tensor
product, K-projective complexes and flatness, the derived adjunctions, perfect complexes and
their duals, base change and the projection formula, sheaves, tilting modules and complexes,
Rickard's theorem, and dg enhancements. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Math3.Core

 

universe w w' v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits

namespace Math3.A10

 

@[book "def:tdrf-right"]
def IsTotalRightDerivedBook {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} H] (F : C ⥤ H) (L : C ⥤ D) (RF : D ⥤ H)
    (η : F ⟶ L ⋙ RF) : Prop :=
  ∀ (G : D ⥤ H) (θ : F ⟶ L ⋙ G), ∃! θ' : RF ⟶ G, η ≫ Functor.whiskerLeft L θ' = θ

 

theorem tdrf_right {C : Type u₁} {D : Type u₂} {H : Type u₃} [Category.{v₁} C]
    [Category.{v₂} D] [Category.{v₃} H] (F : C ⥤ H) (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] (RF : D ⥤ H) (α : F ⟶ L ⋙ RF) [RF.IsRightDerivedFunctor α W] :
    IsTotalRightDerivedBook F L RF α := fun G θ =>
  ⟨RF.rightDerivedDesc α W G θ, RF.rightDerived_fac α W G θ, fun _ h =>
    RF.rightDerived_ext α W G _ _ (h.trans (RF.rightDerived_fac α W G θ).symm)⟩

 

theorem tdrf_existence {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
    (F : C ⥤ D) [F.Additive] [EnoughInjectives C] :
    F.rightDerivedFunctorPlus.IsRightDerivedFunctor F.rightDerivedFunctorPlusUnit
        (CochainComplex.Plus.quasiIso C) ∧
      F.rightDerivedFunctorPlus.IsTriangulated ∧
      ∀ X : HomotopyCategory.Plus (InjectiveObject C),
        IsIso (F.rightDerivedFunctorPlusUnith.app
          ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj X)) :=
  ⟨inferInstance, inferInstance, fun _ => inferInstance⟩

end Math3.A10
```
-/
