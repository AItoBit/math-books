import Math3.A5

/-!
# Galois theory — formal edition

Field extensions give roots of polynomials a common home. The symmetries of those roots lead to the correspondence between subgroups and intermediate fields.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A5 Galois Theory, Chapter 1: field extensions and degree

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch01FieldExtensions.lean) · 29 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on field extensions and their degree. It covers:

* extensions, subfields, intermediate fields and adjunction;
* algebraic and transcendental elements and the minimal polynomial;
* the structure of a simple algebraic extension and its degree;
* the norm and the trace;
* the degree of a tower, of a compositum, and the field of algebraic elements.

Not stated here: the identification of the matrix of multiplication with a companion matrix.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic
import Math3.Core

 

universe u v

open Polynomial IntermediateField Module

namespace Math3.A5

 

@[book "def:fext-extension"]
abbrev FieldExtensionBook (L : Type u) [Field L] : Type u :=
  Subfield L

 

@[book "prop:fext-hom-injective"]
theorem fext_hom_injective {K L : Type*} [Field K] [Field L] (σ : K →+* L) :
    Function.Injective σ ∧ Nonempty (K ≃+* σ.fieldRange) :=
  ⟨σ.injective, ⟨σ.rangeRestrictFieldEquiv⟩⟩

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

 

@[book "def:fext-finite"]
def IsFiniteExtensionBook : Prop :=
  FiniteDimensional K L

 

@[book "prop:fext-degree-one"]
theorem fext_degree_one {F : Type*} [Field F] [Algebra F L] (E : IntermediateField F L) :
    finrank E L = 1 ↔ E = ⊤ :=
  IntermediateField.finrank_eq_one_iff_eq_top

 

@[book "def:fext-intermediate"]
abbrev IntermediateFieldBook : Type v :=
  IntermediateField K L

 
example : CompleteLattice (IntermediateFieldBook K L) := inferInstance

 

@[book "def:fext-adjoin"]
def AdjoinBook (S : Set L) : IntermediateField K L :=
  sInf {E : IntermediateField K L | S ⊆ E}

 

@[book "def:fext-adjoin"]
def IsSimpleExtensionBook : Prop :=
  ∃ α : L, K⟮α⟯ = ⊤

 
theorem fext_adjoin (S : Set L) : AdjoinBook K L S = IntermediateField.adjoin K S :=
  le_antisymm (sInf_le (subset_adjoin K S))
    (le_sInf fun _ h => (IntermediateField.adjoin_le_iff).2 h)

 

@[book "prop:fext-adjoin-quotients"]
theorem fext_adjoin_quotients (S : Set L) (α : L) :
    (∀ x : L, x ∈ IntermediateField.adjoin K S ↔ ∃ f g : MvPolynomial S K,
      x = MvPolynomial.aeval Subtype.val f / MvPolynomial.aeval Subtype.val g) ∧
    (IntermediateField.adjoin (IntermediateField.adjoin K S) {α}).restrictScalars K =
      IntermediateField.adjoin K (S ∪ {α}) ∧
    (∀ x : L, x ∈ IntermediateField.adjoin K S ↔
      ∃ T : Finset L, (T : Set L) ⊆ S ∧ x ∈ IntermediateField.adjoin K (T : Set L)) :=
  ⟨fun x => IntermediateField.mem_adjoin_iff K x, IntermediateField.adjoin_adjoin_left K S {α},
    fun _ => ⟨IntermediateField.exists_finset_of_mem_adjoin, fun ⟨_, hT, hx⟩ =>
      IntermediateField.adjoin.mono K _ _ hT hx⟩⟩

 

@[book "prop:fext-sqrt2-sqrt3"]
theorem fext_sqrt2_sqrt3 :
    IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) =
      IntermediateField.adjoin ℚ {Real.sqrt 2 + Real.sqrt 3} := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set E := IntermediateField.adjoin ℚ {Real.sqrt 2 + Real.sqrt 3}
  have ha : Real.sqrt 2 + Real.sqrt 3 ∈ E := IntermediateField.mem_adjoin_simple_self ℚ _
  have e2 : Real.sqrt 2 =
      ((Real.sqrt 2 + Real.sqrt 3) ^ 3 - 9 * (Real.sqrt 2 + Real.sqrt 3)) / 2 := by
    linear_combination (-(Real.sqrt 2 + 3 * Real.sqrt 3) / 2) * h2 +
      (-(3 * Real.sqrt 2 + Real.sqrt 3) / 2) * h3
  have e3 : Real.sqrt 3 =
      (11 * (Real.sqrt 2 + Real.sqrt 3) - (Real.sqrt 2 + Real.sqrt 3) ^ 3) / 2 := by
    linear_combination ((Real.sqrt 2 + 3 * Real.sqrt 3) / 2) * h2 +
      ((3 * Real.sqrt 2 + Real.sqrt 3) / 2) * h3
  have hn : ∀ n : ℕ, (n : ℝ) ∈ E := fun n => IntermediateField.natCast_mem E n
  have h9 : (9 : ℝ) ∈ E := by exact_mod_cast hn 9
  have h11 : (11 : ℝ) ∈ E := by exact_mod_cast hn 11
  have h2' : (2 : ℝ) ∈ E := by exact_mod_cast hn 2
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [e2]
      exact div_mem (sub_mem (pow_mem ha 3) (mul_mem h9 ha)) h2'
    · rw [e3]
      exact div_mem (sub_mem (mul_mem h11 ha) (pow_mem ha 3)) h2'
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (IntermediateField.subset_adjoin ℚ _ (by simp))
      (IntermediateField.subset_adjoin ℚ _ (by simp))

 

@[book "def:fext-algebraic"]
def IsAlgebraicBook (α : L) : Prop :=
  ∃ f : K[X], f ≠ 0 ∧ aeval α f = 0

 
theorem fext_algebraic (α : L) : IsAlgebraicBook K L α ↔ IsAlgebraic K α :=
  Iff.rfl

 

@[book "def:fext-minimal-polynomial"]
def IsMinimalPolynomialBook (α : L) (m : K[X]) : Prop :=
  m.Monic ∧ RingHom.ker (aeval α : K[X] →ₐ[K] L) = Ideal.span {m}

 
@[book "def:fext-minimal-polynomial"]
noncomputable def degreeBook (α : L) : ℕ :=
  (minpoly K α).natDegree

 
theorem fext_minpoly {α : L} (hα : IsIntegral K α) :
    IsMinimalPolynomialBook K L α (minpoly K α) :=
  ⟨minpoly.monic hα, minpoly.ker_aeval_eq_span_minpoly K α⟩

 

@[book "prop:fext-minpoly-unique"]
theorem fext_minpoly_unique {α : L} (hα : IsIntegral K α) :
    Irreducible (minpoly K α) ∧
    (∀ f : K[X], f.Monic → Irreducible f → aeval α f = 0 → f = minpoly K α) ∧
    ((minpoly K α).Monic ∧ aeval α (minpoly K α) = 0 ∧
      ∀ f : K[X], f.Monic → aeval α f = 0 → (minpoly K α).degree ≤ f.degree) :=
  ⟨minpoly.irreducible hα, fun _ hm hi hr => minpoly.eq_of_irreducible_of_monic hi hr hm,
    minpoly.monic hα, minpoly.aeval K α, fun _ hm hr => minpoly.min K α hm hr⟩

 

@[book "thm:fext-simple-structure"]
theorem fext_simple_structure {α : L} (hα : IsIntegral K α) :
    K⟮α⟯.toSubalgebra = Algebra.adjoin K {α} ∧
    (∃ e : AdjoinRoot (minpoly K α) ≃ₐ[K] K⟮α⟯,
      ∀ f : K[X], e (AdjoinRoot.mk _ f) = aeval (AdjoinSimple.gen K α) f) ∧
    (∃ pb : PowerBasis K K⟮α⟯, pb.gen = AdjoinSimple.gen K α ∧
      pb.dim = (minpoly K α).natDegree) := by
  refine ⟨IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
    ⟨IntermediateField.adjoinRootEquivAdjoin K hα, fun f => ?_⟩,
    ⟨IntermediateField.adjoin.powerBasis hα, IntermediateField.adjoin.powerBasis_gen hα,
      IntermediateField.adjoin.powerBasis_dim hα⟩⟩
  rw [← AdjoinRoot.aeval_eq, ← IntermediateField.adjoinRootEquivAdjoin_apply_root K hα]
  exact (aeval_algHom_apply (IntermediateField.adjoinRootEquivAdjoin K hα :
    AdjoinRoot (minpoly K α) →ₐ[K] K⟮α⟯) _ f).symm

 

@[book "thm:fext-degree-minpoly"]
theorem fext_degree_minpoly (α : L) :
    (IsIntegral K α → finrank K K⟮α⟯ = (minpoly K α).natDegree) ∧
    (IsAlgebraic K α ↔ FiniteDimensional K K⟮α⟯) := by
  refine ⟨IntermediateField.adjoin.finrank, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact IntermediateField.adjoin.finiteDimensional h.isIntegral
  · have := (IsIntegral.of_finite K (AdjoinSimple.gen K α)).map
      (IsScalarTower.toAlgHom K K⟮α⟯ L)
    exact this.isAlgebraic

 

@[book "prop:fext-transcendental"]
theorem fext_transcendental {t : L} (ht : Transcendental K t) :
    Nonempty (K[X] ≃ₐ[K] Algebra.adjoin K {t}) ∧
    (∃ e : RatFunc K ≃ₐ[K] K⟮t⟯,
      ∀ u : RatFunc K, (e u : L) = aeval t u.num / aeval t u.denom) ∧
    ¬ FiniteDimensional K K⟮t⟯ :=
  ⟨⟨Polynomial.algEquivOfTranscendental K t ht⟩,
    ⟨RatFunc.algEquivOfTranscendental t ht, RatFunc.algEquivOfTranscendental_apply t ht⟩,
    fun h => ht ((fext_degree_minpoly K L t).2.2 h)⟩

 

@[book "prop:fext-operator-minpoly"]
theorem fext_operator_minpoly [FiniteDimensional K L] (α : L) :
    IsIntegral K α ∧ minpoly K (Algebra.lmul K L α) = minpoly K α ∧
    (Algebra.leftMulMatrix (IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite K α)).basis (AdjoinSimple.gen K α)).charpoly = minpoly K α := by
  refine ⟨IsIntegral.of_finite K α,
    minpoly.algHom_eq (Algebra.lmul K L) (Algebra.lmul_injective) α, ?_⟩
  have h := charpoly_leftMulMatrix (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K α))
  rw [IntermediateField.adjoin.powerBasis_gen] at h
  rw [h, minpoly_gen]

 

@[book "def:fext-norm-trace"]
noncomputable def normBook (β : L) : K :=
  LinearMap.det (Algebra.lmul K L β)

 
@[book "def:fext-norm-trace"]
noncomputable def traceBook (β : L) : K :=
  LinearMap.trace K L (Algebra.lmul K L β)

 
theorem fext_norm_trace (β : L) :
    normBook K L β = Algebra.norm K β ∧ traceBook K L β = Algebra.trace K L β :=
  ⟨(Algebra.norm_apply K β).symm, (Algebra.trace_apply K β).symm⟩

 

@[book "prop:fext-norm-multiplicative"]
theorem fext_norm_multiplicative [FiniteDimensional K L] (β γ : L) (c : K) :
    Algebra.norm K (β * γ) = Algebra.norm K β * Algebra.norm K γ ∧
    Algebra.trace K L (β + γ) = Algebra.trace K L β + Algebra.trace K L γ ∧
    Algebra.norm K (algebraMap K L c) = c ^ finrank K L ∧
    Algebra.trace K L (algebraMap K L c) = finrank K L • c ∧
    (Algebra.norm K β ≠ 0 ↔ β ≠ 0) ∧
    ∀ pb : PowerBasis K L, Algebra.norm K pb.gen = (-1) ^ pb.dim * (minpoly K pb.gen).coeff 0 ∧
      Algebra.trace K L pb.gen = -(minpoly K pb.gen).nextCoeff :=
  ⟨map_mul _ _ _, map_add _ _ _, Algebra.norm_algebraMap c, Algebra.trace_algebraMap c,
    Algebra.norm_ne_zero_iff, fun pb => ⟨Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,
      PowerBasis.trace_gen_eq_nextCoeff_minpoly pb⟩⟩

 

@[book "cor:fext-degree-divides"]
theorem fext_degree_divides [FiniteDimensional K L] :
    (∀ E : IntermediateField K L, finrank K E ∣ finrank K L) ∧
    ∀ α : L, (minpoly K α).natDegree ∣ finrank K L :=
  ⟨fun E => Dvd.intro _ (Module.finrank_mul_finrank K E L),
    fun α => minpoly.degree_dvd (IsIntegral.of_finite K α)⟩

 

@[book "def:fext-compositum"]
def CompositumBook (E F : Subfield L) : Subfield L :=
  sInf {M : Subfield L | E ≤ M ∧ F ≤ M}

 
theorem fext_compositum (E F : Subfield L) : CompositumBook L E F = E ⊔ F :=
  le_antisymm (sInf_le ⟨le_sup_left, le_sup_right⟩) (le_sInf fun _ h => sup_le h.1 h.2)

 

@[book "lem:fext-domain-field"]
theorem fext_domain_field (R : Type*) [CommRing R] [IsDomain R] [Algebra K R]
    [FiniteDimensional K R] : IsField R :=
  isField_of_isIntegral_of_isField' (Field.toIsField K)

 

@[book "prop:fext-compositum-degree"]
theorem fext_compositum_degree (E F : IntermediateField K L) [FiniteDimensional K E] :
    Module.rank F (IntermediateField.adjoin F (E : Set L)) ≤ Module.rank K E ∧
    finrank K ↥(E ⊔ F) ≤ finrank K E * finrank K F ∧
    ((finrank K E).Coprime (finrank K F) → FiniteDimensional K F →
      finrank K ↥(E ⊔ F) = finrank K E * finrank K F) := by
  refine ⟨IntermediateField.adjoin_rank_le_of_isAlgebraic_right F E, finrank_sup_le E F,
    fun hc _ => le_antisymm (finrank_sup_le E F) ?_⟩
  have : FiniteDimensional K ↥(E ⊔ F) := inferInstance
  exact Nat.le_of_dvd finrank_pos (hc.mul_dvd_of_dvd_of_dvd
    (IntermediateField.finrank_dvd_of_le_right le_sup_left)
    (IntermediateField.finrank_dvd_of_le_right le_sup_right))

 

@[book "thm:fext-finite-algebraic"]
theorem fext_finite_algebraic [FiniteDimensional K L] (α : L) :
    IsAlgebraic K α ∧ (minpoly K α).natDegree ∣ finrank K L :=
  ⟨Algebra.IsAlgebraic.isAlgebraic α, minpoly.degree_dvd (IsIntegral.of_finite K α)⟩

 

@[book "prop:fext-finite-generated"]
theorem fext_finite_generated :
    FiniteDimensional K L ↔
      ∃ s : Finset L, (∀ x ∈ s, IsAlgebraic K x) ∧
        IntermediateField.adjoin K (s : Set L) = ⊤ := by
  classical
  constructor
  · intro h
    let b := Module.finBasis K L
    refine ⟨Finset.univ.image b, fun x _ => Algebra.IsAlgebraic.isAlgebraic x, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
    have hs : Submodule.span K (Set.range b) ≤
        (IntermediateField.adjoin K
          ((Finset.univ.image b : Finset L) : Set L)).toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ (by simp)
    exact hs hx
  · rintro ⟨s, hs, htop⟩
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := (s : Set L))
      fun x hx => (hs x hx).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

 

@[book "thm:fext-algebraic-subfield"]
theorem fext_algebraic_subfield :
    ∃ E : IntermediateField K L, ∀ x : L, x ∈ E ↔ IsAlgebraic K x :=
  ⟨algebraicClosure K L, fun _ => mem_algebraicClosure_iff⟩

 

@[book "thm:fext-algebraic-tower"]
theorem fext_algebraic_tower (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [Algebra.IsAlgebraic K E] {α : L} (h : IsAlgebraic E α) :
    IsAlgebraic K α :=
  h.restrictScalars K

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 2: algebraic extensions and splitting fields

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch02SplittingFields.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on splitting fields. It covers:

* split polynomials and the splitting of a product;
* the existence and the uniqueness of splitting fields;
* the extension of an embedding to a simple extension;
* the automorphisms of an extension and their action on the roots;
* symmetric polynomials, the fundamental theorem and Newton's identities;
* the resultant.

Not stated here: the bound $n!$ on the degree of a splitting field, the automorphism group of
$\mathbb{Q}(\sqrt[3]{2}, \omega)$, symmetric functions of the roots, and the resultant that gives
the polynomial of a sum of two roots. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Math3.Core

 

universe u v w

open Polynomial Module

namespace Math3.A5

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

 

@[book "def:splf-splits"]
def SplitsBook (f : K[X]) : Prop :=
  ∃ c : K, ∃ s : Multiset L,
    f.map (algebraMap K L) = C (algebraMap K L c) * (s.map fun a => X - C a).prod

 
theorem splf_splits (f : K[X]) : SplitsBook K L f ↔ (f.map (algebraMap K L)).Splits := by
  constructor
  · rintro ⟨c, s, h⟩
    rw [h]
    refine (Splits.C _).mul (Splits.multisetProd fun g hg => ?_)
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hg
    exact Splits.X_sub_C a
  · intro h
    obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp h
    rw [leadingCoeff_map] at hm
    exact ⟨f.leadingCoeff, m, hm⟩

 

@[book "prop:splf-split-factors"]
theorem splf_split_factors {g h : K[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    ((g * h).map (algebraMap K L)).Splits ↔
      (g.map (algebraMap K L)).Splits ∧ (h.map (algebraMap K L)).Splits := by
  rw [Polynomial.map_mul]
  exact splits_mul (Polynomial.map_ne_zero hg) (Polynomial.map_ne_zero hh)

 

@[book "thm:splf-existence"]
theorem splf_existence (f : K[X]) :
    (f.map (algebraMap K f.SplittingField)).Splits ∧
      Algebra.adjoin K (f.rootSet f.SplittingField) = ⊤ ∧
      FiniteDimensional K f.SplittingField :=
  ⟨SplittingField.splits f, SplittingField.adjoin_rootSet f, inferInstance⟩

 

@[book "def:splf-splitting-field"]
def IsSplittingFieldBook (f : K[X]) : Prop :=
  SplitsBook K L f ∧ IntermediateField.adjoin K (f.rootSet L) = ⊤

 
theorem splf_splitting_field (f : K[X]) :
    IsSplittingFieldBook K L f ↔ IsSplittingField K L f := by
  have halg : ∀ x ∈ f.rootSet L, IsAlgebraic K x := fun x hx =>
    ⟨f, fun h0 => (mem_rootSet'.mp hx).1 (by rw [h0, Polynomial.map_zero]),
      (mem_rootSet'.mp hx).2⟩
  have e := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  rw [IsSplittingFieldBook, splf_splits]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [← e, h2, IntermediateField.top_toSubalgebra]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, IntermediateField.toSubalgebra_injective ?_⟩
    rw [e, h2, IntermediateField.top_toSubalgebra]

 

@[book "prop:splf-degree-bound"]
theorem splf_degree_bound (f : K[X]) (hf : f ≠ 0) [IsSplittingField K L f] :
    FiniteDimensional K L ∧
      ∀ p : K[X], Irreducible p → p ∣ f → p.natDegree ∣ finrank K L := by
  have := IsSplittingField.finiteDimensional L f
  refine ⟨inferInstance, fun p hp hpf => ?_⟩
  have hs : (p.map (algebraMap K L)).Splits :=
    (IsSplittingField.splits L f).of_dvd (Polynomial.map_ne_zero hf)
      (Polynomial.map_dvd _ hpf)
  obtain ⟨a, ha⟩ := hs.exists_eval_eq_zero
    (by rw [degree_map]; exact (degree_pos_of_irreducible hp).ne')
  have ha' : aeval a p = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hm := minpoly.eq_of_irreducible hp ha'
  have hdeg : p.natDegree = (minpoly K a).natDegree := by
    rw [← hm, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero))]
  rw [hdeg]
  exact minpoly.degree_dvd (IsIntegral.of_finite K a)

 

@[book "thm:splf-extension"]
theorem splf_extension {α : L} (hα : IsIntegral K α) (M : Type w) [Field M] [Algebra K M] :
    (∀ β ∈ (minpoly K α).aroots M,
      ∃! τ : IntermediateField.adjoin K {α} →ₐ[K] M,
        τ (IntermediateField.AdjoinSimple.gen K α) = β) ∧
      Nat.card (IntermediateField.adjoin K {α} →ₐ[K] M) ≤ (minpoly K α).natDegree := by
  refine ⟨fun β hβ => ?_, ?_⟩
  · refine ⟨(IntermediateField.algHomAdjoinIntegralEquiv K hα).symm ⟨β, hβ⟩,
      IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hα ⟨β, hβ⟩,
      fun τ hτ => ?_⟩
    refine IntermediateField.algHom_ext_of_eq_adjoin K rfl fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hτ.trans
      (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen K hα ⟨_, hβ⟩).symm
  · have := IntermediateField.adjoin.finiteDimensional hα
    rw [← IntermediateField.adjoin.finrank hα]
    exact card_algHom_le_finrank K _ M

 

@[book "thm:splf-uniqueness"]
theorem splf_uniqueness (f : K[X]) (L' : Type w) [Field L'] [Algebra K L']
    [IsSplittingField K L f] [IsSplittingField K L' f] :
    Nonempty (L ≃ₐ[K] L') ∧ Nat.card (L →ₐ[K] L') ≤ finrank K L ∧
      (f ≠ 0 → (f.map (algebraMap K L')).roots.Nodup →
        Nat.card (L →ₐ[K] L') = finrank K L) := by
  have := IsSplittingField.finiteDimensional L f
  let e : L ≃ₐ[K] L' :=
    (IsSplittingField.algEquiv L f).trans (IsSplittingField.algEquiv L' f).symm
  refine ⟨⟨e⟩, card_algHom_le_finrank K L L', fun hf hd => ?_⟩
  have hsep : f.Separable := (separable_map (algebraMap K L')).mp
    ((nodup_roots_iff_of_splits (Polynomial.map_ne_zero hf) (IsSplittingField.splits L' f)).mp hd)
  have := IsGalois.of_separable_splitting_field (p := f) (F := K) (E := L) hsep
  have h1 : Nat.card (L →ₐ[K] L') = Nat.card (L →ₐ[K] L) :=
    Nat.card_congr
      { toFun := fun φ => (e.symm : L' →ₐ[K] L).comp φ
        invFun := fun ψ => (e : L →ₐ[K] L').comp ψ
        left_inv := fun φ => by ext; simp
        right_inv := fun ψ => by ext; simp }
  rw [h1, ← Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv,
    IsGalois.card_aut_eq_finrank]

 

@[book "cor:splf-unique-over-k"]
theorem splf_unique_over_k (f : K[X]) (L' : Type w) [Field L'] [Algebra K L']
    [IsSplittingField K L f] [IsSplittingField K L' f] : Nonempty (L ≃ₐ[K] L') :=
  ⟨(IsSplittingField.algEquiv L f).trans (IsSplittingField.algEquiv L' f).symm⟩

 

@[book "def:splf-automorphism"]
abbrev AutBook : Type v :=
  L ≃ₐ[K] L

 
theorem splf_automorphism (σ τ : AutBook K L) (x : L) : (σ * τ) x = σ (τ x) :=
  rfl

 
theorem autBook_ext {s : Set L} (hs : IntermediateField.adjoin K s = ⊤) {σ τ : L ≃ₐ[K] L}
    (h : ∀ x ∈ s, σ x = τ x) : σ = τ := by
  let E : IntermediateField K L :=
    { carrier := {x | σ x = τ x}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [map_mul, map_mul, ha, hb]
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add, map_add, ha, hb]
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
      algebraMap_mem' := fun c => by simp only [Set.mem_ofPred_eq, AlgEquiv.commutes]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at *
        rw [map_inv₀, map_inv₀, hx] }
  have hle : IntermediateField.adjoin K s ≤ E := IntermediateField.adjoin_le_iff.mpr h
  ext x
  exact hle (by rw [hs]; exact IntermediateField.mem_top)

 

@[book "prop:splf-roots-permuted"]
theorem splf_roots_permuted (f : K[X]) :
    (∀ σ : L ≃ₐ[K] L, ∀ α : L, aeval α f = 0 → aeval (σ α) f = 0) ∧
    (∀ s : Set L, IntermediateField.adjoin K s = ⊤ →
      ∀ σ τ : L ≃ₐ[K] L, (∀ x ∈ s, σ x = τ x) → σ = τ) := by
  refine ⟨fun σ α h => ?_, fun s hs σ τ h => autBook_ext K L hs h⟩
  rw [show σ α = (σ : L →ₐ[K] L) α from rfl, aeval_algHom_apply, h, map_zero]

 

@[book "prop:splf-roots-permuted"]
theorem splf_roots_permuted_restrict (f : K[X]) [Fact ((f.map (algebraMap K L)).Splits)]
    (hR : IntermediateField.adjoin K (f.rootSet L) = ⊤) :
    Function.Injective ((Gal.galActionHom f L).comp (Gal.restrict f L)) ∧
      ∀ σ : L ≃ₐ[K] L, ∀ x : f.rootSet L,
        ((Gal.galActionHom f L).comp (Gal.restrict f L) σ x : L) = σ x := by
  refine ⟨fun σ τ h => autBook_ext K L hR fun x hx => ?_, fun σ x => ?_⟩
  · have := congrArg (fun π : Equiv.Perm (f.rootSet L) => (π ⟨x, hx⟩ : L)) h
    simpa only [MonoidHom.comp_apply, Gal.galActionHom_restrict] using this
  · exact Gal.galActionHom_restrict f L σ x

 

@[book "thm:splf-aut-bound"]
theorem splf_aut_bound (f : K[X]) [IsSplittingField K L f] :
    Nat.card (L ≃ₐ[K] L) ≤ finrank K L ∧
      (f ≠ 0 → (f.map (algebraMap K L)).roots.Nodup →
        Nat.card (L ≃ₐ[K] L) = finrank K L) := by
  have := IsSplittingField.finiteDimensional L f
  have hc : Nat.card (L ≃ₐ[K] L) = Nat.card (L →ₐ[K] L) :=
    Nat.card_congr (Algebra.IsAlgebraic.algEquivEquivAlgHom K L).toEquiv
  obtain ⟨-, h2, h3⟩ := splf_uniqueness K L f L
  exact ⟨hc ▸ h2, fun hf hd => hc ▸ h3 hf hd⟩

section Symmetric

variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

 

@[book "def:splf-symmetric"]
def IsSymmetricBook (p : MvPolynomial σ R) : Prop :=
  ∀ π : Equiv.Perm σ, MvPolynomial.rename π p = p

 
@[book "def:splf-symmetric"]
noncomputable def esymmBook (k : ℕ) : MvPolynomial σ R :=
  ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, MvPolynomial.X i

 
@[book "def:splf-symmetric"]
noncomputable def psumBook (k : ℕ) : MvPolynomial σ R :=
  ∑ i, MvPolynomial.X i ^ k

 

theorem splf_symmetric (p : MvPolynomial σ R) (k : ℕ) :
    (IsSymmetricBook σ R p ↔ p.IsSymmetric) ∧ esymmBook σ R k = MvPolynomial.esymm σ R k ∧
      psumBook σ R k = MvPolynomial.psum σ R k :=
  ⟨Iff.rfl, rfl, rfl⟩

 

@[book "thm:splf-symmetric-fundamental"]
theorem splf_symmetric_fundamental {n : ℕ} (hn : Fintype.card σ = n) (p : MvPolynomial σ R)
    (hp : p.IsSymmetric) :
    ∃! q : MvPolynomial (Fin n) R,
      MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm σ R (i + 1)) q = p := by
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective R hn.le
    (⟨p, (MvPolynomial.mem_symmetricSubalgebra p).mpr hp⟩ :
      MvPolynomial.symmetricSubalgebra σ R)
  refine ⟨q, by beta_reduce; rw [← MvPolynomial.esymmAlgHom_apply, hq], fun q' hq' => ?_⟩
  beta_reduce at hq'
  apply MvPolynomial.esymmAlgHom_injective R hn.ge
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply, hq', hq]

 

@[book "prop:splf-newton-identities"]
theorem splf_newton_identities (m : ℕ) :
    (m : MvPolynomial σ R) * MvPolynomial.esymm σ R m = (-1) ^ (m + 1) *
      ∑ a ∈ Finset.antidiagonal m with a.1 < m,
        (-1) ^ a.1 * MvPolynomial.esymm σ R a.1 * MvPolynomial.psum σ R a.2 :=
  MvPolynomial.mul_esymm_eq_sum σ R m

end Symmetric

 

@[book "def:splf-resultant"]
noncomputable def resultantBook (f g : K[X]) : L :=
  algebraMap K L f.leadingCoeff ^ g.natDegree *
    ((f.map (algebraMap K L)).roots.map fun a => aeval a g).prod

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 3: constructions with ruler and compass

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch03RulerCompass.lean) · 9 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on ruler and compass. It covers:

* constructible numbers and towers of quadratic extensions;
* the cubics of $\cos 20^\circ$ and of $\cos(2\pi/7)$, and the value of $\cos 72^\circ$;
* the degree of a root of unity of prime power order, and Fermat primes.

Not stated here: the theorems that link constructible numbers to towers of square roots, and so
Wantzel's theorem, the cube, the trisection, the squaring of the circle and the polygons. The
handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.Fermat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.ComputeDegree
import Math3.Core

 

open Polynomial Module Real

namespace Math3.A5

 
def IsOnLineBook (a b z : ℂ) : Prop :=
  ∃ t : ℝ, z = a + t * (b - a)

 

def IsClosedUnderStepsBook (S : Set ℂ) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ z : ℂ, a ≠ b → c ≠ d →
    ¬ (IsOnLineBook a b c ∧ IsOnLineBook a b d) →
    IsOnLineBook a b z → IsOnLineBook c d z → z ∈ S) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ z : ℂ, a ≠ b →
    IsOnLineBook a b z → ‖z - c‖ = ‖d - e‖ → z ∈ S) ∧
  (∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ c' ∈ S, ∀ d' ∈ S, ∀ e' ∈ S, ∀ z : ℂ, c ≠ c' →
    ‖z - c‖ = ‖d - e‖ → ‖z - c'‖ = ‖d' - e'‖ → z ∈ S)

 

@[book "def:rcc-constructible-number"]
def IsConstructibleBook (z : ℂ) : Prop :=
  ∀ S : Set ℂ, 0 ∈ S → 1 ∈ S → IsClosedUnderStepsBook S → z ∈ S

 
@[book "def:rcc-constructible-number"]
def IsConstructibleRealBook (x : ℝ) : Prop :=
  IsConstructibleBook (x : ℂ)

 

@[book "def:rcc-quadratic-tower"]
def IsQuadraticTowerBook {n : ℕ} (K : Fin (n + 1) → IntermediateField ℚ ℂ) : Prop :=
  K 0 = ⊥ ∧ ∀ i : Fin n, K i.castSucc ≤ K i.succ ∧
    IntermediateField.relfinrank (K i.castSucc) (K i.succ) = 2

 
theorem rcc_quadratic_tower {n : ℕ} (K : Fin (n + 1) → IntermediateField ℚ ℂ)
    (hK : IsQuadraticTowerBook K) : finrank ℚ (K (Fin.last n)) = 2 ^ n := by
  have key : ∀ i : ℕ, (hi : i ≤ n) → finrank ℚ (K ⟨i, Nat.lt_succ_of_le hi⟩) = 2 ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Fin.zero_eta, hK.1, IntermediateField.finrank_bot, pow_zero]
    | succ i ih =>
      intro hi
      obtain ⟨hle, h2⟩ := hK.2 ⟨i, hi⟩
      have h := IntermediateField.finrank_bot_mul_relfinrank hle
      rw [h2] at h
      change finrank ℚ (K (Fin.succ ⟨i, hi⟩)) = 2 ^ (i + 1)
      rw [← h, pow_succ]
      exact congrArg (· * 2) (ih (Nat.le_of_succ_le hi))
  exact key n le_rfl

 

theorem rat_root_int {q : ℤ[X]} (hq : q.Monic) {x : ℚ} (hx : aeval x q = 0) :
    ∃ n : ℤ, x = n ∧ n ∣ q.coeff 0 := by
  obtain ⟨n, rfl, hn⟩ := exists_integer_of_is_root_of_monic hq hx
  exact ⟨n, by simp, hn⟩

 
theorem natDegree_minpoly_two_mul {x : ℝ} (hx : IsIntegral ℚ (2 * x)) :
    (minpoly ℚ x).natDegree = (minpoly ℚ (2 * x)).natDegree := by
  have hx' : IsIntegral ℚ x := by
    have e : x = algebraMap ℚ ℝ (1 / 2) * (2 * x) := by
      rw [show algebraMap ℚ ℝ (1 / 2) = 1 / 2 by norm_num]
      ring
    rw [e]
    exact isIntegral_algebraMap.mul hx
  have heq : IntermediateField.adjoin ℚ {x} = IntermediateField.adjoin ℚ {2 * x} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h2 : (2 : ℝ) ∈ IntermediateField.adjoin ℚ {2 * x} := by
        exact_mod_cast natCast_mem (IntermediateField.adjoin ℚ {2 * x}) 2
      have := mul_mem (inv_mem h2) (IntermediateField.mem_adjoin_simple_self ℚ (2 * x))
      rwa [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at this
    · rw [IntermediateField.adjoin_simple_le_iff]
      have h2 : (2 : ℝ) ∈ IntermediateField.adjoin ℚ {x} := by
        exact_mod_cast natCast_mem (IntermediateField.adjoin ℚ {x}) 2
      exact mul_mem h2 (IntermediateField.mem_adjoin_simple_self ℚ x)
  rw [← IntermediateField.adjoin.finrank hx', ← IntermediateField.adjoin.finrank hx, heq]

 
theorem irreducible_cubic_cos20 : Irreducible (X ^ 3 - C 3 * X - 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show natDegree (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 3 by compute_degree!]
    decide
  · intro x hx
    have hq : (X ^ 3 - 3 * X - 1 : ℤ[X]).Monic := by monicity!
    have hx' : aeval x (X ^ 3 - 3 * X - 1 : ℤ[X]) = 0 := by
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      simp only [map_sub, map_pow, aeval_X, map_mul, map_ofNat, map_one]
      exact hx
    obtain ⟨n, rfl, hn⟩ := rat_root_int hq hx'
    have hc : (X ^ 3 - 3 * X - 1 : ℤ[X]).coeff 0 = -1 := by simp
    rw [hc, dvd_neg] at hn
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl | rfl <;> norm_num [IsRoot] at hx

 

@[book "prop:rcc-cos20"]
theorem rcc_cos20 :
    aeval (2 * cos (π / 9)) (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 0 ∧
      Irreducible (X ^ 3 - C 3 * X - 1 : ℚ[X]) ∧ (minpoly ℚ (cos (π / 9))).natDegree = 3 := by
  have hroot : aeval (2 * cos (π / 9)) (X ^ 3 - C 3 * X - 1 : ℚ[X]) = 0 := by
    have h := Real.cos_three_mul (π / 9)
    rw [show 3 * (π / 9) = π / 3 by ring, Real.cos_pi_div_three] at h
    simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast, Rat.cast_ofNat]
    linear_combination (-2 : ℝ) * h
  have hirr := irreducible_cubic_cos20
  have hmon : (X ^ 3 - C 3 * X - 1 : ℚ[X]).Monic := by monicity!
  refine ⟨hroot, hirr, ?_⟩
  rw [natDegree_minpoly_two_mul ⟨_, hmon, hroot⟩,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  compute_degree!

 
theorem irreducible_cubic_heptagon : Irreducible (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [show natDegree (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 3 by compute_degree!]
    decide
  · intro x hx
    have hq : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).Monic := by monicity!
    have hx' : aeval x (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) = 0 := by
      simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hx
      simp only [map_sub, map_add, map_pow, aeval_X, map_mul, map_ofNat, map_one]
      exact hx
    obtain ⟨n, rfl, hn⟩ := rat_root_int hq hx'
    have hc : (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]).coeff 0 = -1 := by simp
    rw [hc, dvd_neg] at hn
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hn) with rfl | rfl <;> norm_num [IsRoot] at hx

 

@[book "prop:rcc-heptagon"]
theorem rcc_heptagon :
    aeval (2 * cos (2 * π / 7)) (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 0 ∧
      Irreducible (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) ∧
      (minpoly ℚ (cos (2 * π / 7))).natDegree = 3 := by
  have h3 := Real.cos_three_mul (2 * π / 7)
  have h4 : cos (4 * (2 * π / 7)) = cos (3 * (2 * π / 7)) := by
    rw [← Real.cos_two_pi_sub (3 * (2 * π / 7))]
    congr 1
    ring
  have h4' : cos (4 * (2 * π / 7)) = 2 * (2 * cos (2 * π / 7) ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * (2 * π / 7) = 2 * (2 * (2 * π / 7)) by ring, Real.cos_two_mul,
      Real.cos_two_mul]
  set c := cos (2 * π / 7) with hcdef
  have hc1 : c ≠ 1 := by
    have : cos (2 * π / 7) < cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos])
        (by positivity)
    rw [Real.cos_zero] at this
    exact this.ne
  have hpoly : 8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1 = 0 := by
    have hprod : (c - 1) * (8 * c ^ 3 + 4 * c ^ 2 - 4 * c - 1) = 0 := by
      linear_combination h4'.symm.trans (h4.trans h3)
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd (sub_eq_zero.mp h) hc1
    · exact h
  have hroot : aeval (2 * c) (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, map_mul, aeval_C, map_one, eq_ratCast,
      Rat.cast_ofNat]
    linear_combination hpoly
  have hirr := irreducible_cubic_heptagon
  have hmon : (X ^ 3 + X ^ 2 - C 2 * X - 1 : ℚ[X]).Monic := by monicity!
  refine ⟨hroot, hirr, ?_⟩
  rw [natDegree_minpoly_two_mul ⟨_, hmon, hroot⟩,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot hmon]
  compute_degree!

 

@[book "prop:rcc-pentagon"]
theorem rcc_pentagon : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  linear_combination (1 / 8 : ℝ) * h5

 

@[book "lem:rcc-prime-power"]
theorem rcc_prime_power {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    (minpoly ℚ (Complex.exp (2 * π * Complex.I / ((p ^ a : ℕ) : ℂ)))).natDegree =
      p ^ (a - 1) * (p - 1) := by
  have hpos : 0 < p ^ a := pow_pos hp.pos a
  have hζ := Complex.isPrimitiveRoot_exp (p ^ a) hpos.ne'
  rw [← cyclotomic_eq_minpoly_rat hζ hpos, natDegree_cyclotomic, Nat.totient_prime_pow hp ha]

 

@[book "def:rcc-fermat-prime"]
def IsFermatPrimeBook (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, p = 2 ^ 2 ^ k + 1

 
theorem rcc_fermat_prime (p : ℕ) :
    IsFermatPrimeBook p ↔ p.Prime ∧ ∃ k : ℕ, p = Nat.fermatNumber k :=
  Iff.rfl

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 4: separability and normality

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch04SeparabilityNormality.lean) · 23 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on separable and normal extensions. It covers:

* the formal derivative, its rules and multiple roots;
* separable polynomials, elements and extensions, and the case of characteristic 0;
* the form of an inseparable polynomial in characteristic $p$;
* perfect fields and separability in a tower;
* normal extensions, splitting fields and the normal closure;
* the count of embeddings, the separable degree and the bound on automorphisms;
* the primitive element theorem.

Not stated here: the extension $\mathbb{F}_p(s, t) / \mathbb{F}_p(s^p, t^p)$ with no primitive
element. The handbook gives the reason.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Math3.Core

 

universe u v w

open Polynomial Module IntermediateField

namespace Math3.A5

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

 

@[book "def:sepn-formal-derivative"]
noncomputable def formalDerivativeBook {K : Type u} [Field K] (f : K[X]) : K[X] :=
  f.sum fun n a => C (a * n) * X ^ (n - 1)

 
theorem sepn_formal_derivative {K : Type u} [Field K] (f : K[X]) :
    formalDerivativeBook f = derivative f :=
  (derivative_apply f).symm

 

@[book "prop:sepn-derivative-rules"]
theorem sepn_derivative_rules {K : Type u} [Field K] (f g : K[X]) (c : K) (n : ℕ) :
    derivative (f + g) = derivative f + derivative g ∧
      derivative (C c * f) = C c * derivative f ∧
      derivative (f * g) = derivative f * g + f * derivative g ∧
      derivative (f ^ n) = C (n : K) * f ^ (n - 1) * derivative f ∧
      derivative (C c) = 0 :=
  ⟨derivative_add, derivative_C_mul c f, derivative_mul, derivative_pow f n, derivative_C⟩

 

@[book "thm:sepn-multiple-root"]
theorem sepn_multiple_root [DecidableEq K] [DecidableEq L] {f : K[X]} (hf : f ≠ 0) :
    (∀ α : L, aeval α f = 0 →
      (1 < (f.map (algebraMap K L)).rootMultiplicity α ↔ aeval α (derivative f) = 0)) ∧
    EuclideanDomain.gcd (f.map (algebraMap K L)) ((derivative f).map (algebraMap K L)) =
      (EuclideanDomain.gcd f (derivative f)).map (algebraMap K L) ∧
    ((f.map (algebraMap K f.SplittingField)).roots.Nodup ↔ IsCoprime f (derivative f)) ∧
    (CharZero K → ∀ α : L, aeval α f = 0 →
      (derivative (f.map (algebraMap K L))).rootMultiplicity α =
        (f.map (algebraMap K L)).rootMultiplicity α - 1) := by
  refine ⟨fun α hα => ?_, gcd_map _, ?_, fun hK α hα => ?_⟩
  · rw [one_lt_rootMultiplicity_iff_isRoot (map_ne_zero hf), derivative_map, IsRoot.def,
      IsRoot.def, eval_map_algebraMap, eval_map_algebraMap]
    exact and_iff_right hα
  · exact (nodup_roots_iff_of_splits (map_ne_zero hf) (SplittingField.splits f)).trans
      (separable_map _)
  · have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    apply derivative_rootMultiplicity_of_root
    rwa [IsRoot.def, eval_map_algebraMap]

 

@[book "def:sepn-separable"]
def IsSeparablePolyBook {K : Type u} [Field K] (f : K[X]) : Prop :=
  (f.map (algebraMap K f.SplittingField)).roots.Nodup

 
@[book "def:sepn-separable"]
def IsSeparableEltBook (α : L) : Prop :=
  IsSeparablePolyBook (minpoly K α)

 
@[book "def:sepn-separable"]
def IsSeparableExtBook : Prop :=
  ∀ α : L, IsSeparableEltBook K L α

 
theorem sepn_separable_poly {f : K[X]} (hf : f ≠ 0) : IsSeparablePolyBook f ↔ f.Separable :=
  (nodup_roots_iff_of_splits (map_ne_zero hf) (SplittingField.splits f)).trans (separable_map _)

 
theorem sepn_separable_elt {α : L} (hα : IsIntegral K α) :
    IsSeparableEltBook K L α ↔ IsSeparable K α :=
  sepn_separable_poly K (minpoly.ne_zero hα)

 
theorem sepn_separable_ext [Algebra.IsAlgebraic K L] :
    IsSeparableExtBook K L ↔ Algebra.IsSeparable K L := by
  have hint : ∀ α : L, IsIntegral K α := fun α => Algebra.IsIntegral.isIntegral α
  refine ⟨fun h => ⟨fun α => (sepn_separable_elt K L (hint α)).mp (h α)⟩, fun h α => ?_⟩
  exact (sepn_separable_elt K L (hint α)).mpr (Algebra.IsSeparable.isSeparable K α)

 

@[book "thm:sepn-char-zero"]
theorem sepn_char_zero {f : K[X]} (hf : Irreducible f) :
    (f.Separable ↔ derivative f ≠ 0) ∧ (CharZero K → f.Separable) :=
  ⟨separable_iff_derivative_ne_zero hf, fun _ => hf.separable⟩

 

@[book "thm:sepn-char-zero"]
theorem sepn_char_zero_ext [CharZero K] [Algebra.IsAlgebraic K L] : Algebra.IsSeparable K L :=
  inferInstance

 

@[book "prop:sepn-inseparable-form"]
theorem sepn_inseparable_form (p : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]) :
    derivative f = 0 ↔ ∃ g : K[X], f = expand K p g := by
  constructor
  · intro h
    exact ⟨contract p f, (expand_contract p h (Fact.out : p.Prime).ne_zero).symm⟩
  · rintro ⟨g, rfl⟩
    rw [derivative_expand]
    simp

 

@[book "prop:sepn-inseparable-form"]
theorem sepn_inseparable_form_irreducible (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]}
    (hf : Irreducible f) (hs : ¬ f.Separable) : ∃ g : K[X], f = expand K p g :=
  (sepn_inseparable_form K p f).mp (not_not.mp (mt (separable_iff_derivative_ne_zero hf).mpr hs))

 

@[book "def:sepn-perfect"]
def IsPerfectBook : Prop :=
  ∀ f : K[X], Irreducible f → f.Separable

 
theorem sepn_perfect : IsPerfectBook K ↔ PerfectField K :=
  ⟨fun h => ⟨fun hf => h _ hf⟩, fun _ _ hf => PerfectField.separable_of_irreducible hf⟩

 

@[book "thm:sepn-perfect-fields"]
theorem sepn_perfect_fields (p : ℕ) [Fact p.Prime] :
    (CharZero K → PerfectField K) ∧
      (∀ [CharP K p], PerfectField K ↔ Function.Surjective (frobenius K p)) ∧
      (Finite K → PerfectField K) := by
  refine ⟨fun _ => inferInstance, ?_, fun _ => inferInstance⟩
  intro _
  refine ⟨fun _ => surjective_frobenius K p, fun h => ?_⟩
  have := PerfectRing.ofSurjective K p h
  exact PerfectRing.toPerfectField K p

 

@[book "prop:sepn-tower"]
theorem sepn_tower (E : Type w) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] :
    (∀ α : L, IsSeparable K α → IsSeparable E α) ∧
      (Algebra.IsSeparable K L → Algebra.IsSeparable E L ∧ Algebra.IsSeparable K E) :=
  ⟨fun _ h => h.tower_top E, fun _ =>
    ⟨Algebra.isSeparable_tower_top_of_isSeparable K E L,
      Algebra.isSeparable_tower_bot_of_isSeparable K E L⟩⟩

 

@[book "def:sepn-normal"]
def IsNormalBook : Prop :=
  Algebra.IsAlgebraic K L ∧ ∀ f : K[X], Irreducible f → (∃ α : L, aeval α f = 0) →
    (f.map (algebraMap K L)).Splits

 
theorem sepn_normal : IsNormalBook K L ↔ Normal K L := by
  constructor
  · rintro ⟨halg, h⟩
    exact { toIsAlgebraic := halg
            splits' := fun x => h _ (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
              ⟨x, minpoly.aeval K x⟩ }
  · intro h
    refine ⟨h.toIsAlgebraic, fun f hf ⟨α, hα⟩ => ?_⟩
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
    have heq : f = minpoly K α * C f.leadingCoeff := by
      rw [← minpoly.eq_of_irreducible hf hα, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1,
        mul_one]
    rw [heq, Polynomial.map_mul, Polynomial.map_C]
    exact (h.splits α).mul (Splits.C _)

 

@[book "thm:sepn-normal-splitting"]
theorem sepn_normal_splitting [FiniteDimensional K L] :
    Normal K L ↔ ∃ f : K[X], IsSplittingField K L f :=
  ⟨fun _ => Normal.exists_isSplittingField K L, fun ⟨f, _⟩ => Normal.of_isSplittingField f⟩

 

@[book "def:sepn-normal-closure"]
def IsNormalClosureBook (M : Type w) [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] : Prop :=
  Normal K M ∧ ∀ N : IntermediateField L M, Normal K N → N = ⊤

 

@[book "thm:sepn-embeddings"]
theorem sepn_embeddings [FiniteDimensional K L] (M : Type w) [Field M] [Algebra K M]
    (hM : ∀ x : L, ((minpoly K x).map (algebraMap K M)).Splits) :
    Nat.card (L →ₐ[K] M) = Field.finSepDegree K L ∧ Nat.card (L →ₐ[K] M) ≤ finrank K L ∧
      (Nat.card (L →ₐ[K] M) = finrank K L ↔ Algebra.IsSeparable K L) := by
  have h : Field.finSepDegree K L = Nat.card (L →ₐ[K] M) :=
    Field.finSepDegree_eq_of_adjoin_splits K L M (IntermediateField.adjoin_univ K L)
      fun s _ => ⟨IsIntegral.of_finite K s, hM s⟩
  rw [← h]
  exact ⟨rfl, Field.finSepDegree_le_finrank (F := K) (E := L),
    Field.finSepDegree_eq_finrank_iff (F := K) (E := L)⟩

 

@[book "def:sepn-separable-degree"]
noncomputable def sepDegreeBook : ℕ :=
  Nat.card (L →ₐ[K] AlgebraicClosure L)

 
theorem sepn_separable_degree : sepDegreeBook K L = Field.finSepDegree K L :=
  rfl

 

@[book "cor:sepn-separable-tower"]
theorem sepn_separable_tower (E : Type w) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [FiniteDimensional K L] :
    Field.finSepDegree K L = Field.finSepDegree E L * Field.finSepDegree K E ∧
      (Algebra.IsSeparable K L ↔ Algebra.IsSeparable E L ∧ Algebra.IsSeparable K E) := by
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  refine ⟨?_, ⟨fun _ => ⟨Algebra.isSeparable_tower_top_of_isSeparable K E L,
    Algebra.isSeparable_tower_bot_of_isSeparable K E L⟩, fun ⟨_, _⟩ =>
      Algebra.IsSeparable.trans (F := K) (E := E) (K := L)⟩⟩
  rw [mul_comm, Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K E L]

 

@[book "cor:sepn-separable-tower"]
theorem sepn_separable_adjoin {S : Set L} (hS : adjoin K S = ⊤)
    (h : ∀ x ∈ S, IsSeparable K x) : Algebra.IsSeparable K L := by
  have h' := (isSeparable_adjoin_iff_isSeparable (F := K) (S := S)).mpr h
  rw [hS] at h'
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

 

@[book "prop:sepn-aut-equality"]
theorem sepn_aut_equality [FiniteDimensional K L] :
    Nat.card (L ≃ₐ[K] L) ≤ Field.finSepDegree K L ∧ Field.finSepDegree K L ≤ finrank K L ∧
      (Nat.card (L ≃ₐ[K] L) = finrank K L ↔ Normal K L ∧ Algebra.IsSeparable K L) := by
  refine ⟨?_, Field.finSepDegree_le_finrank (F := K) (E := L), ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · let i : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
    have hne : Nat.card (L →ₐ[K] AlgebraicClosure L) ≠ 0 := NeZero.ne (Field.finSepDegree K L)
    have : Finite (L →ₐ[K] AlgebraicClosure L) := Nat.finite_of_card_ne_zero hne
    exact Nat.card_le_card_of_injective (fun σ : L ≃ₐ[K] L => i.comp σ.toAlgHom)
      fun σ τ hστ => AlgEquiv.ext fun x => i.toRingHom.injective (DFunLike.congr_fun hστ x)
  · exact (isGalois_iff.mp (IsGalois.of_card_aut_eq_finrank K L h)).symm
  · have : IsGalois K L := isGalois_iff.mpr ⟨h2, h1⟩
    exact IsGalois.card_aut_eq_finrank K L

 

@[book "thm:sepn-primitive-element"]
theorem sepn_primitive_element [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ α : L, K⟮α⟯ = ⊤ :=
  Field.exists_primitive_element K L

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 5: finite fields

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch05FiniteFields.lean) · 14 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on finite fields. It covers:

* finite fields and the roots of $x^q - x$;
* the existence and the uniqueness of the field with $p^n$ elements;
* generators of the multiplicative group and the discrete logarithm;
* the subfields of a finite field;
* the Frobenius automorphism and the Galois group of a finite field;
* the factorization of $x^{p^n} - x$ and Rabin's test;
* linear feedback shift registers.

Not stated here: the conjugates of an element and its minimal polynomial, and the period of a
shift register. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

 

universe u v

open Polynomial Module Finset UniqueFactorizationMonoid

namespace Math3.A5

 

@[book "def:ffld-finite-field"]
def IsFiniteFieldBook (F : Type u) [Field F] : Prop :=
  Finite F

 

@[book "prop:ffld-roots-xq"]
theorem ffld_roots_xq (F : Type u) [Field F] [Fintype F] :
    (∀ a : F, a ^ Fintype.card F = a) ∧
      (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
  refine ⟨FiniteField.pow_card, ?_⟩
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hmon : (X ^ Fintype.card F - X : F[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  symm
  calc ∏ a : F, (X - C a)
      = ((X ^ Fintype.card F - X : F[X]).roots.map fun a => X - C a).prod := by
        rw [FiniteField.roots_X_pow_card_sub_X]
        rfl
    _ = _ := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
        rw [FiniteField.roots_X_pow_card_sub_X, natDegree_X_pow_sub_X h1]
        exact Finset.card_univ)

 

@[book "thm:ffld-existence"]
theorem ffld_existence (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) (L : Type v) [Field L]
    [Algebra (ZMod p) L] [IsSplittingField (ZMod p) L (X ^ p ^ n - X)] :
    (X ^ p ^ n - X : (ZMod p)[X]).Separable ∧ (∀ a : L, a ^ p ^ n = a) ∧ Nat.card L = p ^ n := by
  have hcard : Nat.card L = p ^ n := by
    rw [Nat.card_congr (IsSplittingField.algEquiv L (X ^ p ^ n - X : (ZMod p)[X])).toEquiv]
    exact GaloisField.card p n hn
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos
    (Fact.out : p.Prime).pos n).ne')
  have : Fintype L := Fintype.ofFinite L
  refine ⟨galois_poly_separable p (p ^ n) (dvd_pow_self p hn), fun a => ?_, hcard⟩
  rw [← hcard, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card a

 

@[book "thm:ffld-uniqueness"]
theorem ffld_uniqueness (F F' : Type u) [Field F] [Field F'] [Fintype F] [Fintype F']
    (h : Fintype.card F = Fintype.card F') : Nonempty (F ≃+* F') :=
  ⟨FiniteField.ringEquivOfCardEq h⟩

section Generator

variable {F : Type u} [Field F] [Fintype F]

 

@[book "def:ffld-generator"]
def IsGeneratorBook (g : Fˣ) : Prop :=
  ∀ a : Fˣ, ∃ k < Fintype.card F - 1, g ^ k = a

 
@[book "def:ffld-generator"]
noncomputable def discreteLogBook (g : Fˣ) (hg : IsGeneratorBook g) (a : Fˣ) : ℕ :=
  (hg a).choose

 
theorem ffld_discreteLog_spec (g : Fˣ) (hg : IsGeneratorBook g) (a : Fˣ) :
    discreteLogBook g hg a < Fintype.card F - 1 ∧ g ^ discreteLogBook g hg a = a :=
  (hg a).choose_spec

 

@[book "prop:ffld-generators"]
theorem ffld_generators [DecidableEq F] :
    (IsCyclic Fˣ ∧ Fintype.card Fˣ = Fintype.card F - 1) ∧
      (∀ g : Fˣ, orderOf g = Fintype.card F - 1 → ∀ k : ℕ,
        (orderOf (g ^ k) = Fintype.card F - 1 ↔ Nat.Coprime k (Fintype.card F - 1))) ∧
      #{g : Fˣ | orderOf g = Fintype.card F - 1} = Nat.totient (Fintype.card F - 1) ∧
      (∀ a : Fˣ, orderOf a = Fintype.card F - 1 ↔
        ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card F - 1 → a ^ ((Fintype.card F - 1) / ℓ) ≠ 1) := by
  have hc : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hpos : 0 < Fintype.card F - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  refine ⟨⟨inferInstance, hc⟩, fun g hg k => ?_, ?_, fun a => ⟨fun ha ℓ hℓ hdvd => ?_, fun h => ?_⟩⟩
  · rw [orderOf_pow, hg, Nat.div_eq_self, Nat.coprime_comm]
    exact ⟨fun h => h.resolve_left hpos.ne', Or.inr⟩
  · rw [← hc]
    exact IsCyclic.card_orderOf_eq_totient dvd_rfl
  · apply pow_ne_one_of_lt_orderOf
    · exact (Nat.div_pos (Nat.le_of_dvd hpos hdvd) hℓ.pos).ne'
    · rw [ha]
      exact Nat.div_lt_self hpos hℓ.one_lt
  · refine orderOf_eq_of_pow_and_pow_div_prime ?_ h
    rw [← hc]
    exact pow_card_eq_one

end Generator

 
theorem subfield_eq_setOf_pow_eq {K : Type u} [Field K] [Finite K] {N : ℕ} (E : Subfield K)
    (hE : Nat.card E = N) : (E : Set K) = {a | a ^ N = a} := by
  classical
  have hsub : (E : Set K) ⊆ {a | a ^ N = a} := by
    intro a ha
    have : Fintype E := Fintype.ofFinite E
    have h := FiniteField.pow_card (⟨a, ha⟩ : E)
    rw [Fintype.card_eq_nat_card, hE] at h
    exact congrArg Subtype.val h
  have hN : 1 < N := by
    rw [← hE]
    exact Finite.one_lt_card
  have hS : {a : K | a ^ N = a} = ((X ^ N - X : K[X]).roots.toFinset : Set K) := by
    ext a
    simp [mem_roots (X_pow_sub_X_ne_zero hN), sub_eq_zero]
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  rw [hS, Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hE]
  calc _ ≤ Multiset.card (X ^ N - X : K[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ N - X : K[X]).natDegree := card_roots' _
    _ = N := natDegree_X_pow_sub_X hN

 

@[book "thm:ffld-subfields"]
theorem ffld_subfields (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Fintype K] [CharP K p]
    {n : ℕ} (hK : Fintype.card K = p ^ n) :
    (∀ E : Subfield K, ∃ m, m ∣ n ∧ Nat.card E = p ^ m) ∧
      (∀ m, m ∣ n → ∃! E : Subfield K, Nat.card E = p ^ m) ∧
      (∀ (m : ℕ) (E : Subfield K), Nat.card E = p ^ m → (E : Set K) = {a | a ^ p ^ m = a}) := by
  have hp : p.Prime := Fact.out
  have hK' : Nat.card K = p ^ n := by rw [Nat.card_eq_fintype_card, hK]
  refine ⟨fun E => ?_, fun m hm => ?_, fun m E hE => subfield_eq_setOf_pow_eq E hE⟩
  · have hd : Nat.card K = Nat.card E ^ finrank E K := Module.natCard_eq_pow_finrank
    have hpn : Nat.card E ∣ p ^ n := by
      rw [← hK', hd]
      exact dvd_pow_self _ Module.finrank_pos.ne'
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hpn
    refine ⟨m, ⟨finrank E K, ?_⟩, hm⟩
    rw [hm, ← pow_mul, hK'] at hd
    exact Nat.pow_right_injective hp.one_lt hd
  · have hn : n ≠ 0 := by
      rintro rfl
      have := Fintype.one_lt_card (α := K)
      rw [hK, pow_zero] at this
      exact lt_irrefl _ this
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact hn (Nat.eq_zero_of_zero_dvd hm)
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have hfr : finrank (ZMod p) K = n := by
      have := FiniteField.pow_finrank_eq_card p K
      rw [hK] at this
      exact Nat.pow_right_injective hp.one_lt this
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
      (K := GaloisField p m) (L := K) (by rw [GaloisField.finrank p hm0, hfr]; exact hm)
    have hcard : Nat.card f.fieldRange.toSubfield = p ^ m := by
      rw [← GaloisField.card p m hm0]
      exact Nat.card_congr (AlgHom.equivFieldRange f).toEquiv.symm
    refine ⟨f.fieldRange.toSubfield, hcard, fun E hE => SetLike.coe_injective ?_⟩
    rw [subfield_eq_setOf_pow_eq E hE, subfield_eq_setOf_pow_eq _ hcard]

 

@[book "def:ffld-frobenius"]
def frobeniusBook {F : Type u} [Field F] (p : ℕ) (a : F) : F :=
  a ^ p

 
theorem ffld_frobenius {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (a : F) :
    frobeniusBook p a = frobenius F p a :=
  rfl

 

@[book "thm:ffld-galois-cyclic"]
theorem ffld_galois_cyclic (p : ℕ) [Fact p.Prime] {m n : ℕ} (E : Type u) (L : Type v) [Field E]
    [Field L] [Algebra E L] [Fintype E] [Finite L] (hE : Fintype.card E = p ^ m)
    (hL : Nat.card L = p ^ n) :
    IsCyclic (L ≃ₐ[E] L) ∧ Nat.card (L ≃ₐ[E] L) = n / m ∧
      Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic E L) = ⊤ ∧
      ∀ x : L, FiniteField.frobeniusAlgEquivOfAlgebraic E L x = x ^ p ^ m := by
  have hp : p.Prime := Fact.out
  have : Module.Finite E L := .of_finite
  have hd : Nat.card L = Nat.card E ^ finrank E L := Module.natCard_eq_pow_finrank
  rw [hL, Nat.card_eq_fintype_card (α := E), hE, ← pow_mul] at hd
  have hn : n = m * finrank E L := Nat.pow_right_injective hp.one_lt hd
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := Fintype.one_lt_card (α := E)
      rw [hE, pow_zero] at this
      exact absurd this (lt_irrefl _)
    · exact h
  refine ⟨inferInstance, ?_, ?_, fun x => ?_⟩
  · rw [IsGalois.card_aut_eq_finrank, hn, Nat.mul_div_cancel_left _ hm]
  · rw [eq_top_iff]
    rintro g -
    obtain ⟨k, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow E L).2 g
    exact Subgroup.npow_mem_zpowers _ _
  · simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, hE]

 

@[book "thm:ffld-factor-xq"]
theorem ffld_factor_xq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ s : Finset (ZMod p)[X], (∀ g, g ∈ s ↔ g.Monic ∧ Irreducible g ∧ g.natDegree ∣ n) ∧
      (X ^ p ^ n - X : (ZMod p)[X]) = ∏ g ∈ s, g := by
  classical
  have hp : p.Prime := Fact.out
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn hp.one_lt
  have hf0 : (X ^ p ^ n - X : (ZMod p)[X]) ≠ 0 := X_pow_sub_X_ne_zero h1
  have hmon : (X ^ p ^ n - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast h1)
  have hsep : (X ^ p ^ n - X : (ZMod p)[X]).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p hn)
  have hnodup := (squarefree_iff_nodup_normalizedFactors hf0).mp hsep.squarefree
  have hmem : ∀ g, g ∈ (normalizedFactors (X ^ p ^ n - X : (ZMod p)[X])).toFinset ↔
      g.Monic ∧ Irreducible g ∧ g.natDegree ∣ n := by
    intro g
    rw [Multiset.mem_toFinset, mem_normalizedFactors_iff' hf0]
    constructor
    · rintro ⟨hi, hnorm, hd⟩
      refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp hnorm, hi, ?_⟩
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod]
      exact hd
    · rintro ⟨hm, hi, hd⟩
      refine ⟨hi, hm.normalize_eq_self, ?_⟩
      rw [hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod] at hd
      exact hd
  refine ⟨_, hmem, ?_⟩
  have hprod : Associated (∏ g ∈ (normalizedFactors (X ^ p ^ n - X : (ZMod p)[X])).toFinset, g)
      (X ^ p ^ n - X) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id']
    exact prod_normalizedFactors hf0
  exact (eq_of_monic_of_associated (monic_prod_of_monic _ _ fun g hg => ((hmem g).mp hg).1)
    hmon hprod).symm

 

@[book "prop:ffld-rabin"]
theorem ffld_rabin (p : ℕ) [Fact p.Prime] {f : (ZMod p)[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ f ∣ X ^ p ^ f.natDegree - X ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ f.natDegree → IsCoprime f (X ^ p ^ (f.natDegree / ℓ) - X) := by
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd, Nat.card_zmod]
  apply and_congr_right
  intro _
  constructor
  · intro h ℓ hℓ hdvd
    exact h _ (Nat.div_dvd_of_dvd hdvd) (Nat.div_lt_self hd hℓ.one_lt).ne
  · intro h m hm hmne
    obtain ⟨k, hk⟩ := hm
    have hk1 : k ≠ 1 := by
      rintro rfl
      exact hmne (by rw [hk, mul_one])
    obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd hk1
    have hℓN : ℓ ∣ f.natDegree := hk ▸ dvd_mul_of_dvd_right hℓk m
    have hmdvd : m ∣ f.natDegree / ℓ := by
      obtain ⟨j, rfl⟩ := hℓk
      refine ⟨j, ?_⟩
      rw [hk, ← mul_assoc, mul_comm m ℓ, mul_assoc, Nat.mul_div_cancel_left _ hℓ.pos]
    exact (h ℓ hℓ hℓN).of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd hmdvd)

 

@[book "def:ffld-lfsr"]
def lfsrStepBook {n : ℕ} (c s : Fin (n + 1) → ZMod 2) : Fin (n + 1) → ZMod 2 :=
  fun i => (if h : (i : ℕ) = 0 then 0 else s ⟨i - 1, by have := i.isLt; omega⟩) +
    c i * s (Fin.last n)

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 6: the fundamental theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch06FundamentalTheorem.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the fundamental theorem of Galois theory. It covers:

* the Galois group of an extension and of a polynomial, and its action on the roots;
* fixed fields, characters, Dedekind's theorem and Artin's theorem;
* Galois extensions and their characterizations;
* minimal polynomials as products over orbits;
* the fundamental theorem and conjugate fields;
* the fundamental theorem of algebra.

Not stated here: the three worked examples with $V_4$, $S_3$ and $D_4$, the theorem on
constructible numbers and 2-groups, and the Galois groups of composite fields. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Math3.Core

 

universe u v

open Polynomial Module IntermediateField

open scoped Pointwise

namespace Math3.A5

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

 

@[book "def:ftgt-galois-group"]
abbrev GaloisGroupBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Type v :=
  L ≃ₐ[K] L

 
theorem ftgt_galois_group (σ τ : GaloisGroupBook K L) (x : L) : (σ * τ) x = σ (τ x) :=
  rfl

 

@[book "def:ftgt-poly-group"]
abbrev polyGaloisGroupBook (f : K[X]) : Type u :=
  f.Gal

 
theorem ftgt_poly_group (f : K[X]) [IsSplittingField K L f] :
    Nonempty (polyGaloisGroupBook f ≃* (L ≃ₐ[K] L)) :=
  ⟨AlgEquiv.autCongr (IsSplittingField.algEquiv L f).symm⟩

 

theorem orbit_eq_rootSet [Normal K L] {g : K[X]} (hg : Irreducible g) {α : L}
    (hα : α ∈ g.rootSet L) : MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L := by
  have hg0 := hg.ne_zero
  have hm : g * C g.leadingCoeff⁻¹ = minpoly K α :=
    minpoly.eq_of_irreducible hg (mem_rootSet.mp hα).2
  ext β
  rw [← Normal.minpoly_eq_iff_mem_orbit L, eq_comm,
    minpoly.eq_iff_aeval_minpoly_eq_zero (Algebra.IsIntegral.isIntegral α), ← hm, mem_rootSet]
  simp [hg0]

 

@[book "prop:ftgt-transitive"]
theorem ftgt_transitive {f : K[X]} (hsep : f.Separable) [IsSplittingField K L f] :
    (∀ g : K[X], Irreducible g → ∀ α ∈ g.rootSet L,
        MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L) ∧
      (0 < f.natDegree → (Irreducible f ↔
        ∀ α ∈ f.rootSet L, ∀ β ∈ f.rootSet L, ∃ σ : L ≃ₐ[K] L, σ α = β)) ∧
      (Irreducible f → f.natDegree ∣ Nat.card (L ≃ₐ[K] L)) := by
  have hG : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  have hsplit : (f.map (algebraMap K L)).Splits := IsSplittingField.splits L f
  have hcard : Fintype.card (f.rootSet L) = f.natDegree := card_rootSet_eq_natDegree hsep hsplit
  have h1 : ∀ g : K[X], Irreducible g → ∀ α ∈ g.rootSet L,
      MulAction.orbit (L ≃ₐ[K] L) α = g.rootSet L := fun g hg α hα => orbit_eq_rootSet hg hα
  have hroot : 0 < f.natDegree → ∃ α, α ∈ f.rootSet L := by
    intro hd
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hd
    obtain ⟨a, ha⟩ := hsplit.exists_eval_eq_zero
      (by rw [degree_map]; exact (natDegree_pos_iff_degree_pos.mp hd).ne')
    exact ⟨a, mem_rootSet.mpr ⟨hf0, by rwa [aeval_def, eval₂_eq_eval_map]⟩⟩
  refine ⟨h1, fun hd => ⟨fun hf α hα β hβ => ?_, fun ht => ?_⟩, fun hf => ?_⟩
  · rw [← h1 f hf α hα] at hβ
    obtain ⟨σ, hσ⟩ := hβ
    exact ⟨σ, hσ⟩
  · obtain ⟨α, hα⟩ := hroot hd
    have hf0 : f ≠ 0 := (mem_rootSet.mp hα).1
    have hαi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
    have hm0 : minpoly K α ≠ 0 := minpoly.ne_zero hαi
    have hmα : α ∈ (minpoly K α).rootSet L := mem_rootSet.mpr ⟨hm0, minpoly.aeval K α⟩
    have hsub : f.rootSet L ⊆ (minpoly K α).rootSet L := by
      intro β hβ
      obtain ⟨σ, rfl⟩ := ht α hα β hβ
      rw [← h1 _ (minpoly.irreducible hαi) α hmα]
      exact ⟨σ, rfl⟩
    have hle : f.natDegree ≤ (minpoly K α).natDegree := by
      rw [← hcard, ← card_rootSet_eq_natDegree (IsGalois.separable K α) (IsGalois.splits K α)]
      exact Set.card_le_card hsub
    obtain ⟨q, hq⟩ := minpoly.dvd K α (mem_rootSet.mp hα).2
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hf0 hq
    have hdeg : f.natDegree = (minpoly K α).natDegree + q.natDegree := by
      rw [hq, natDegree_mul hm0 hq0]
    have hqd : q.natDegree = 0 := by omega
    rw [natDegree_eq_zero] at hqd
    obtain ⟨c, rfl⟩ := hqd
    have hc : c ≠ 0 := by
      rintro rfl
      exact hq0 C_0
    rw [hq]
    exact (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))).mpr
      (minpoly.irreducible hαi)
  · obtain ⟨α, hα⟩ := hroot (Irreducible.natDegree_pos hf)
    rw [← Subgroup.index_mul_card (MulAction.stabilizer (L ≃ₐ[K] L) α),
      MulAction.index_stabilizer, h1 f hf α hα, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      hcard]
    exact dvd_mul_right _ _

 

@[book "def:ftgt-fixed-field"]
def fixedFieldBook {L : Type v} [Field L] (H : Set (L ≃+* L)) : Subfield L where
  carrier := {a | ∀ h ∈ H, h a = a}
  mul_mem' {a b} ha hb := by
    intro h hh
    rw [map_mul, ha h hh, hb h hh]
  one_mem' := by
    intro h _
    exact map_one h
  add_mem' {a b} ha hb := by
    intro h hh
    rw [map_add, ha h hh, hb h hh]
  zero_mem' := by
    intro h _
    exact map_zero h
  neg_mem' {a} ha := by
    intro h hh
    rw [map_neg, ha h hh]
  inv_mem' a ha := by
    intro h hh
    rw [map_inv₀, ha h hh]

 

theorem ftgt_fixed_field (H : Subgroup (L ≃ₐ[K] L)) (x : L) :
    x ∈ fixedField H ↔ x ∈ fixedFieldBook (AlgEquiv.toRingEquiv '' (H : Set (L ≃ₐ[K] L))) := by
  rw [mem_fixedField_iff]
  constructor
  · rintro h _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  · intro h σ hσ
    exact h _ ⟨σ, hσ, rfl⟩

 

@[book "def:ftgt-character"]
abbrev CharacterBook (G : Type*) (L : Type v) [Group G] [Field L] : Type _ :=
  G →* Lˣ

 

@[book "thm:ftgt-dedekind"]
theorem ftgt_dedekind {G : Type*} [Group G] {n : ℕ} (χ : Fin n → CharacterBook G L)
    (hχ : Function.Injective χ) (c : Fin n → L) (h : ∀ g : G, ∑ i, c i * (χ i g : L) = 0) :
    c = 0 := by
  have hinj : Function.Injective fun i => (Units.coeHom L).comp (χ i) := by
    intro i j hij
    exact hχ (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun hij g))
  have hli := (linearIndependent_monoidHom G L).comp _ hinj
  funext i
  refine Fintype.linearIndependent_iff.mp hli c ?_ i
  funext g
  simpa using h g

 

@[book "thm:ftgt-artin"]
theorem ftgt_artin (H : Type*) [Group H] [Fintype H] [MulSemiringAction H L] [FaithfulSMul H L] :
    finrank (FixedPoints.subfield H L) L = Fintype.card H ∧
      ∀ σ : L ≃ₐ[FixedPoints.subfield H L] L, ∃! h : H, ∀ x : L, σ x = h • x := by
  refine ⟨FixedPoints.finrank_eq_card H L, fun σ => ?_⟩
  obtain ⟨h, hh⟩ := (FixedPoints.toAlgAutMulEquiv H L).surjective σ
  refine ⟨h, fun x => by rw [← hh]; rfl, fun h' hh' => ?_⟩
  apply (FixedPoints.toAlgAutMulEquiv H L).injective
  rw [hh]
  ext x
  exact (hh' x).symm

 

@[book "def:ftgt-galois-extension"]
def IsGaloisExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  Normal K L ∧ Algebra.IsSeparable K L

 
theorem ftgt_galois_extension (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    IsGaloisExtBook K L ↔ IsGalois K L := by
  rw [isGalois_iff, IsGaloisExtBook, and_comm]

 

@[book "thm:ftgt-galois-equiv"]
theorem ftgt_galois_equiv [FiniteDimensional K L] : List.TFAE [
    ∃ f : K[X], f.Separable ∧ f.IsSplittingField K L,
    IsGaloisExtBook K L,
    Nat.card (L ≃ₐ[K] L) = finrank K L,
    fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥] := by
  have h := IsGalois.tfae (F := K) (E := L)
  have hb : IsGaloisExtBook K L ↔ IsGalois K L := ftgt_galois_extension K L
  tfae_have 1 ↔ 2 := (h.out 4 1).trans hb.symm
  tfae_have 3 ↔ 2 := (h.out 3 1).trans hb.symm
  tfae_have 4 ↔ 2 := (h.out 2 1).trans hb.symm
  tfae_finish

 

@[book "prop:ftgt-orbit-minpoly"]
theorem ftgt_orbit_minpoly [FiniteDimensional K L] [IsGalois K L] [DecidableEq L] (α : L) :
    (minpoly K α).map (algebraMap K L) =
        ∏ β ∈ Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α), (X - C β) ∧
      (minpoly K α).natDegree = (Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α)).card ∧
      (minpoly K α).natDegree = (MulAction.stabilizer (L ≃ₐ[K] L) α).index := by
  have hi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hmα : α ∈ (minpoly K α).rootSet L :=
    mem_rootSet.mpr ⟨minpoly.ne_zero hi, minpoly.aeval K α⟩
  have ho := orbit_eq_rootSet (minpoly.irreducible hi) hmα
  have hoi : MulAction.orbit (L ≃ₐ[K] L) α =
      ↑(Finset.univ.image fun σ : L ≃ₐ[K] L => σ α) := by
    ext β
    simp [MulAction.mem_orbit_iff, AlgEquiv.smul_def]
  have hs : Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α) =
      ((minpoly K α).map (algebraMap K L)).roots.toFinset := by
    ext β
    rw [← Finset.mem_coe, ← hoi, ho, mem_rootSet', Multiset.mem_toFinset, mem_roots', IsRoot.def,
      eval_map_algebraMap]
  have hprod : (minpoly K α).map (algebraMap K L) =
      ∏ β ∈ ((minpoly K α).map (algebraMap K L)).roots.toFinset, (X - C β) := by
    have hsep : (minpoly K α).Separable := IsGalois.separable K α
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (nodup_roots hsep.map)]
    exact (IsGalois.splits K α).eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hdeg : (minpoly K α).natDegree = (Finset.univ.image (fun σ : L ≃ₐ[K] L => σ α)).card := by
    rw [← natDegree_map (algebraMap K L), hprod, hs, natDegree_finsetProd_X_sub_C_eq_card]
  refine ⟨by rw [hs]; exact hprod, hdeg, ?_⟩
  rw [hdeg, MulAction.index_stabilizer, hoi, Set.ncard_coe_finset]

 

@[book "prop:ftgt-galois-over-intermediate"]
theorem ftgt_galois_over_intermediate [FiniteDimensional K L] [IsGalois K L]
    (E : IntermediateField K L) :
    IsGalois E L ∧ Nonempty (E.fixingSubgroup ≃* (L ≃ₐ[E] L)) ∧
      Nat.card E.fixingSubgroup = finrank E L :=
  ⟨inferInstance, ⟨E.fixingSubgroupEquiv⟩, IsGalois.card_fixingSubgroup_eq_finrank E⟩

 

@[book "prop:ftgt-conjugate-fields"]
theorem ftgt_conjugate_fields [FiniteDimensional K L] [IsGalois K L] (E : IntermediateField K L)
    (H : Subgroup (L ≃ₐ[K] L)) (σ : L ≃ₐ[K] L) :
    (E.map (σ : L →ₐ[K] L)).fixingSubgroup = MulAut.conj σ • E.fixingSubgroup ∧
      fixedField (MulAut.conj σ • H) = (fixedField H).map (σ : L →ₐ[K] L) := by
  refine ⟨IsGalois.map_fixingSubgroup E σ, ?_⟩
  conv_lhs => rw [← fixingSubgroup_fixedField H, ← IsGalois.map_fixingSubgroup]
  exact IsGalois.fixedField_fixingSubgroup _

 

@[book "thm:ftgt-fundamental"]
theorem ftgt_fundamental [FiniteDimensional K L] [IsGalois K L] :
    (∀ H : Subgroup (L ≃ₐ[K] L), (fixedField H).fixingSubgroup = H) ∧
      (∀ E : IntermediateField K L, fixedField E.fixingSubgroup = E) ∧
      (∀ E₁ E₂ : IntermediateField K L, E₁ ≤ E₂ ↔ E₂.fixingSubgroup ≤ E₁.fixingSubgroup) ∧
      (∀ E : IntermediateField K L,
        finrank E L = Nat.card E.fixingSubgroup ∧ finrank K E = E.fixingSubgroup.index) ∧
      (∀ E : IntermediateField K L, IsGalois K E ↔ E.fixingSubgroup.Normal) ∧
      (∀ (E : IntermediateField K L) [IsGalois K E],
        Function.Surjective
          (AlgEquiv.restrictNormalHom E : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E)) ∧
        (AlgEquiv.restrictNormalHom E : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E)).ker = E.fixingSubgroup ∧
        Nonempty (((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) ≃* (E ≃ₐ[K] E))) := by
  refine ⟨fun H => fixingSubgroup_fixedField H, fun E => IsGalois.fixedField_fixingSubgroup E,
    fun E₁ E₂ => ?_, fun E => ⟨(IsGalois.card_fixingSubgroup_eq_finrank E).symm,
      finrank_eq_fixingSubgroup_index L E⟩, fun E => ⟨fun _ => inferInstance, fun _ => ?_⟩,
    fun E _ => ⟨AlgEquiv.restrictNormalHom_surjective L, restrictNormalHom_ker E, ⟨?_⟩⟩⟩
  · rw [← le_fixedField_iff_le_fixingSubgroup, IsGalois.fixedField_fixingSubgroup]
  · have h := IsGalois.of_fixedField_normal_subgroup E.fixingSubgroup
    rwa [IsGalois.fixedField_fixingSubgroup] at h
  · exact (QuotientGroup.quotientMulEquivOfEq (restrictNormalHom_ker E).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective L))

 

@[book "thm:ftgt-fta"]
theorem ftgt_fta (f : ℂ[X]) (hf : 0 < degree f) : ∃ z : ℂ, IsRoot f z :=
  Complex.exists_root hf

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 7: cyclotomic extensions

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch07Cyclotomic.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on cyclotomic extensions. It covers:

* roots of unity and the cyclic group they form;
* cyclotomic fields and cyclotomic polynomials, the product formula and integer coefficients;
* the irreducibility of $\Phi_n$ and the Galois group of $\mathbb{Q}(\zeta_n)$;
* Gauss periods and abelian extensions;
* cyclotomic polynomials modulo a prime and primes congruent to 1 modulo $n$.

Not stated here: the coefficients of $\Phi_{105}$, composites and intersections of cyclotomic
fields, the subfields given by Gauss periods, the periods of 17, the Gauss-Wantzel theorem, the
quadratic subfield, quadratic fields inside cyclotomic fields, and the Kronecker-Weber theorem.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Math3.Core

 

universe u v

open Polynomial Module IntermediateField

namespace Math3.A5

 

@[book "prop:cycl-roots-cyclic"]
theorem cycl_roots_cyclic (F : Type u) [Field F] (n : ℕ) [NeZero n] :
    (IsCyclic (rootsOfUnity n F) ∧ Nat.card (rootsOfUnity n F) ∣ n) ∧
      ((n : F) ≠ 0 → (X ^ n - 1 : F[X]).Splits → Nat.card (rootsOfUnity n F) = n) ∧
      (∀ (p : ℕ) [Fact p.Prime] [CharP F p] (k m : ℕ),
        rootsOfUnity (p ^ k * m) F = rootsOfUnity m F) := by
  refine ⟨⟨inferInstance, ?_⟩, fun hn hspl => ?_, fun p _ _ k m => ?_⟩
  · rw [← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd.mpr fun g =>
      orderOf_dvd_of_pow_eq_one (Subtype.ext ((mem_rootsOfUnity n g.1).mp g.2))
  · have hsep : (X ^ n - C (1 : F)).Separable := separable_X_pow_sub_C 1 hn one_ne_zero
    have hspl' : (X ^ n - C (1 : F)).Splits := by rwa [C_1]
    have hcard : (nthRoots n (1 : F)).card = n := by
      rw [nthRoots, ← hspl'.natDegree_eq_card_roots, natDegree_X_pow_sub_C]
    have hnd : (nthRoots n (1 : F)).Nodup := nodup_roots hsep
    classical
    rw [Nat.card_congr (rootsOfUnityEquivNthRoots F n),
      Nat.card_congr (Equiv.subtypeEquivRight fun x => Multiset.mem_toFinset.symm),
      Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcard]
  · ext ζ
    exact mem_rootsOfUnity_prime_pow_mul_iff F p k m

 

@[book "def:cycl-cyclotomic-field"]
noncomputable def cyclotomicFieldBook (n : ℕ) : IntermediateField ℚ ℂ :=
  ℚ⟮Complex.exp (2 * Real.pi * Complex.I / n)⟯

 
theorem cycl_cyclotomic_field (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (cyclotomicFieldBook n) :=
  (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).intermediateField_adjoin_isCyclotomicExtension ℚ

 
noncomputable def cyclotomicZetaBook (n : ℕ) : cyclotomicFieldBook n :=
  AdjoinSimple.gen ℚ (Complex.exp (2 * Real.pi * Complex.I / n))

 

@[book "def:cycl-cyclotomic-polynomial"]
noncomputable def cyclotomicPolyBook (n : ℕ) : ℂ[X] :=
  ∏ μ ∈ primitiveRoots n ℂ, (X - C μ)

 
theorem cycl_cyclotomic_polynomial {n : ℕ} (hn : n ≠ 0) :
    cyclotomicPolyBook n = cyclotomic n ℂ :=
  (cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn)).symm

 

@[book "prop:cycl-product"]
theorem cycl_product {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, cyclotomicPolyBook d = X ^ n - 1 := by
  rw [Finset.prod_congr rfl fun d hd =>
    cycl_cyclotomic_polynomial (Nat.pos_of_mem_divisors hd).ne']
  exact prod_cyclotomic_eq_X_pow_sub_one hn ℂ

 

@[book "thm:cycl-integer-coeffs"]
theorem cycl_integer_coeffs {n : ℕ} (hn : n ≠ 0) :
    ∃ g : ℤ[X], g.Monic ∧ g.map (Int.castRingHom ℂ) = cyclotomicPolyBook n :=
  ⟨cyclotomic n ℤ, cyclotomic.monic n ℤ, by
    rw [map_cyclotomic_int, cycl_cyclotomic_polynomial hn]⟩

 

@[book "thm:cycl-irreducible"]
theorem cycl_irreducible {n : ℕ} (hn : 0 < n) :
    (cyclotomic n ℚ).map (algebraMap ℚ ℂ) = cyclotomicPolyBook n ∧
      Irreducible (cyclotomic n ℚ) ∧
      (∀ μ : ℂ, IsPrimitiveRoot μ n → minpoly ℚ μ = cyclotomic n ℚ) ∧
      finrank ℚ (cyclotomicFieldBook n) = n.totient := by
  have hx := Complex.isPrimitiveRoot_exp n hn.ne'
  refine ⟨by rw [map_cyclotomic, cycl_cyclotomic_polynomial hn.ne'],
    cyclotomic.irreducible_rat hn, fun μ hμ => (cyclotomic_eq_minpoly_rat hμ hn).symm, ?_⟩
  rw [cyclotomicFieldBook, adjoin.finrank (hx.isIntegral hn).tower_top,
    ← cyclotomic_eq_minpoly_rat hx hn, natDegree_cyclotomic]

 

@[book "thm:cycl-galois-group"]
theorem cycl_galois_group (n : ℕ) [NeZero n] :
    ∃ e : (ZMod n)ˣ ≃* (cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n),
      (∀ (a : (ZMod n)ˣ) (σ : cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n),
        σ (cyclotomicZetaBook n) = cyclotomicZetaBook n ^ (a : ZMod n).val ↔ σ = e a) ∧
      (∀ σ τ : cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n, σ * τ = τ * σ) ∧
      Nat.card (cyclotomicFieldBook n ≃ₐ[ℚ] cyclotomicFieldBook n) = n.totient := by
  have hx := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  have : IsCyclotomicExtension {n} ℚ (cyclotomicFieldBook n) := cycl_cyclotomic_field n
  have hz : IsPrimitiveRoot (cyclotomicZetaBook n) n :=
    IsPrimitiveRoot.coe_submonoidClass_iff.mp hx
  have hirr := cyclotomic.irreducible_rat (NeZero.pos n)
  set f := IsCyclotomicExtension.autEquivPow (cyclotomicFieldBook n) hirr
  have hspec : ∀ σ, σ (cyclotomicZetaBook n) = cyclotomicZetaBook n ^ (f σ : ZMod n).val :=
    fun σ => IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one _ hirr σ hz.pow_eq_one
  refine ⟨f.symm, fun a σ => ⟨fun h => ?_, fun h => ?_⟩, fun σ τ => ?_, ?_⟩
  · rw [MulEquiv.eq_symm_apply]
    rw [hspec σ] at h
    exact Units.ext (ZMod.val_injective n (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))
  · rw [h, hspec, MulEquiv.apply_symm_apply]
  · exact f.injective (by rw [map_mul, map_mul, mul_comm])
  · rw [← Nat.card_congr f.symm.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

open scoped Classical in
 

@[book "def:cycl-gauss-period"]
noncomputable def gaussPeriodBook (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ)
    (a : ZMod p) : ℂ :=
  ∑ h : H, Complex.exp (2 * Real.pi * Complex.I / p) ^ (a * ((h : (ZMod p)ˣ) : ZMod p)).val

 

@[book "def:cycl-abelian-extension"]
def IsAbelianExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  FiniteDimensional K L ∧ IsGalois K L ∧ ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ

 
theorem cycl_abelian_extension (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    IsAbelianExtBook K L ↔ FiniteDimensional K L ∧ IsAbelianGalois K L := by
  constructor
  · rintro ⟨hf, hg, hc⟩
    exact ⟨hf, { toIsGalois := hg, toIsMulCommutative := ⟨⟨hc⟩⟩ }⟩
  · rintro ⟨hf, ha⟩
    exact ⟨hf, ha.toIsGalois, fun σ τ => ha.is_comm.comm σ τ⟩

 

@[book "thm:cycl-mod-q"]
theorem cycl_mod_q {n q : ℕ} [Fact q.Prime] (hqn : ¬q ∣ n) :
    ∃ s : Finset (ZMod q)[X], (∀ g ∈ s, g.Monic ∧ Irreducible g ∧
        g.natDegree = orderOf (q : ZMod n)) ∧
      s.card = n.totient / orderOf (q : ZMod n) ∧ cyclotomic n (ZMod q) = ∏ g ∈ s, g := by
  classical
  have hq : q.Prime := Fact.out
  have hcop : q.Coprime n := hq.coprime_iff_not_dvd.mpr hqn
  have hK : Fintype.card (ZMod q) = q ^ 1 := by rw [ZMod.card, pow_one]
  have he : orderOf (ZMod.unitOfCoprime (q ^ 1) (hcop.pow_left 1)) = orderOf (q : ZMod n) := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, pow_one]
  have hn0 : NeZero (n : ZMod q) := ⟨fun h => hqn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
  have hc0 : cyclotomic n (ZMod q) ≠ 0 := cyclotomic_ne_zero n (ZMod q)
  have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hc0).mp
    (squarefree_cyclotomic n (ZMod q))
  have hmem : ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors (cyclotomic n (ZMod q))).toFinset,
      g.Monic ∧ Irreducible g ∧ g.natDegree = orderOf (q : ZMod n) := by
    intro g hg
    rw [Multiset.mem_toFinset] at hg
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hg
    refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor g hg), hi, ?_⟩
    rw [natDegree_of_mem_normalizedFactors_cyclotomic hK hcop.symm.symm hg, he]
  refine ⟨_, hmem, by rw [normalizedFactors_cyclotomic_card hK hcop, he], ?_⟩
  have hprod : Associated
      (∏ g ∈ (UniqueFactorizationMonoid.normalizedFactors (cyclotomic n (ZMod q))).toFinset, g)
      (cyclotomic n (ZMod q)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup,
      Multiset.map_id']
    exact UniqueFactorizationMonoid.prod_normalizedFactors hc0
  exact (eq_of_monic_of_associated (monic_prod_of_monic _ _ fun g hg => (hmem g hg).1)
    (cyclotomic.monic n (ZMod q)) hprod).symm

 

@[book "prop:cycl-primes-1-mod-n"]
theorem cycl_primes_1_mod_n {n : ℕ} (hn : 0 < n) :
    (∀ (a : ℤ) (q : ℕ), q.Prime → ¬q ∣ n → (q : ℤ) ∣ (cyclotomic n ℤ).eval a →
        q ≡ 1 [MOD n]) ∧
      {q : ℕ | q.Prime ∧ q ≡ 1 [MOD n]}.Infinite := by
  refine ⟨fun a q hq hqn hdvd => ?_, Set.infinite_of_not_bddAbove ?_⟩
  · have : Fact q.Prime := ⟨hq⟩
    have hn0 : NeZero (n : ZMod q) := ⟨fun h => hqn ((ZMod.natCast_eq_zero_iff n q).mp h)⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (a : ZMod q) := by
      rw [← map_cyclotomic_int, IsRoot.def, eval_intCast_map, eq_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have hprim : IsPrimitiveRoot (a : ZMod q) n := isRoot_cyclotomic_iff.mp hroot
    have hpow := ZMod.pow_card_sub_one_eq_one (hprim.ne_zero hn.ne')
    exact ((Nat.modEq_iff_dvd' hq.one_lt.le).mpr ((hprim.pow_eq_one_iff_dvd _).mp hpow)).symm
  · rintro ⟨b, hb⟩
    obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one b hn.ne'
    exact absurd (hb ⟨hp, hmod⟩) (not_le.mpr hlt)

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 8: solution by radicals

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch08Radicals.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on solution by radicals. It covers:

* Cardano's formula, radical extensions and solvability by radicals;
* pure equations and Kummer extensions, Lagrange resolvents and cyclic extensions;
* the norm and the trace by conjugates, Hilbert's Theorem 90 and the rational points of the
  circle;
* the cubic and the quartic by resolvents.

Not stated here: the Galois group of $x^5 - 2$, Artin-Schreier extensions, the normal closure of
a radical extension, and Galois's criterion. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Math3.Core

 

universe u v

open Polynomial Module IntermediateField

namespace Math3.A5

 
theorem prod_three_linear {M : Type v} [Field M] (a b c : M) :
    (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 + C (-(a + b + c)) * X ^ 2 + C (a * b + a * c + b * c) * X + C (-(a * b * c)) := by
  simp only [map_neg, map_add, map_mul]
  ring

 
theorem vieta_depressed_cubic {M : Type v} [Field M] {p q a b c : M}
    (h : (X ^ 3 + C p * X + C q : M[X]) = (X - C a) * (X - C b) * (X - C c)) :
    a + b + c = 0 ∧ a * b + a * c + b * c = p ∧ a * b * c = -q := by
  rw [prod_three_linear] at h
  have h2 := congrArg (fun P => P.coeff 2) h
  have h1 := congrArg (fun P => P.coeff 1) h
  have h0 := congrArg (fun P => P.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  norm_num at h2 h1 h0
  exact ⟨by grind, by grind, by grind⟩

 
theorem cube_root_sum {M : Type v} [Field M] {ω : M} (hω : IsPrimitiveRoot ω 3) :
    ω ^ 2 + ω + 1 = 0 := by
  have h3 := hω.pow_eq_one
  have h1 : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by norm_num))
  have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left h1

 

@[book "prop:kumm-cardano"]
theorem kumm_cardano {p q d u v ω : ℂ} (hd : d ^ 2 = q ^ 2 / 4 + p ^ 3 / 27)
    (hd0 : -q / 2 + d ≠ 0) (hu : u ^ 3 = -q / 2 + d) (hv : v = -p / (3 * u))
    (hω : IsPrimitiveRoot ω 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  have hω1 := cube_root_sum hω
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hd0 (by rw [← hu]; ring)
  have huv : 3 * u * v = -p := by
    rw [hv]
    field_simp
  have hv3 : v ^ 3 = -q / 2 - d := by
    have h : (-q / 2 + d) * (v ^ 3 - (-q / 2 - d)) = 0 := by
      linear_combination (1 / 27 * (9 * u ^ 2 * v ^ 2 - 3 * u * v * p + p ^ 2)) * huv -
        v ^ 3 * hu + hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
  rw [prod_three_linear]
  have e1 : -(u + v + (ω * u + ω ^ 2 * v) + (ω ^ 2 * u + ω * v)) = 0 := by
    linear_combination (-(u + v)) * hω1
  have e2 : (u + v) * (ω * u + ω ^ 2 * v) + (u + v) * (ω ^ 2 * u + ω * v) +
      (ω * u + ω ^ 2 * v) * (ω ^ 2 * u + ω * v) = p := by
    linear_combination ((u ^ 2 + v ^ 2) * ω + u * v * (ω * (ω - 1) + 3)) * hω1 - huv
  have e3 : -((u + v) * (ω * u + ω ^ 2 * v) * (ω ^ 2 * u + ω * v)) = q := by
    linear_combination (-((u + v) * ((ω - 1) * (u ^ 2 + v ^ 2) + (ω ^ 2 - ω + 1) * u * v))) *
      hω1 - hu - hv3
  rw [e1, e2, e3, C_0, zero_mul, add_zero]

 

inductive IsRadicalTowerBook (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] :
    IntermediateField K L → Prop
   
  | base : IsRadicalTowerBook K ⊥
   
  | step {E : IntermediateField K L} (α : L) (n : ℕ) (hn : 0 < n) (hα : α ^ n ∈ E) :
      IsRadicalTowerBook K E → IsRadicalTowerBook K (E ⊔ K⟮α⟯)

 

@[book "def:kumm-radical-extension"]
def IsRadicalExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  IsRadicalTowerBook K (⊤ : IntermediateField K L)

 

@[book "def:kumm-solvable-radicals"]
def SolvableByRadBook (K : Type u) [Field K] (f : K[X]) : Prop :=
  ∃ (R : Type u) (_ : Field R) (_ : Algebra K R),
    IsRadicalExtBook K R ∧ ∃ L : IntermediateField K R, IsSplittingField K L f

 

@[book "thm:kumm-pure"]
theorem kumm_pure {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L] [Algebra K L]
    {n : ℕ} (hn : 0 < n) {ζ a : K} (hζ : IsPrimitiveRoot ζ n) (ha : a ≠ 0) {α : L}
    (hα : α ^ n = algebraMap K L a) (htop : K⟮α⟯ = ⊤) :
    (IsSplittingField K L (X ^ n - C a) ∧ IsGalois K L) ∧
      (∃ φ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n), Function.Injective φ ∧
        ∀ (σ : L ≃ₐ[K] L) (k : ZMod n),
          σ α = algebraMap K L ζ ^ k.val * α ↔ φ σ = Multiplicative.ofAdd k) ∧
      (IsCyclic (L ≃ₐ[K] L) ∧ Nat.card (L ≃ₐ[K] L) ∣ n ∧
        finrank K L = Nat.card (L ≃ₐ[K] L) ∧
        α ^ Nat.card (L ≃ₐ[K] L) ∈ Set.range (algebraMap K L) ∧
        (Nat.card (L ≃ₐ[K] L) = n ↔ Irreducible (X ^ n - C a))) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hζ' := hζ.map_of_injective (algebraMap K L).injective
  set ζ' := algebraMap K L ζ
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', eq_comm, map_eq_zero] at hα
    exact ha hα
  have halg : IsAlgebraic K α :=
    ⟨X ^ n - C a, X_pow_sub_C_ne_zero hn a, by simp [hα]⟩
  have hadj : Algebra.adjoin K {α} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic halg, htop, top_toSubalgebra]
  
  have hspl : IsSplittingField K L (X ^ n - C a) := by
    constructor
    · rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot hζ' hα
    · rw [eq_top_iff, ← hadj]
      apply Algebra.adjoin_mono
      rw [Set.singleton_subset_iff, mem_rootSet_of_ne (X_pow_sub_C_ne_zero hn a), aeval_def,
        eval₂_sub, eval₂_X_pow, eval₂_C, hα, sub_self]
  have hfin : FiniteDimensional K L := IsSplittingField.finiteDimensional L (X ^ n - C a)
  have hsep : (X ^ n - C a).Separable :=
    separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hn.ne') ha
  have hgal : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  
  have hpowval : ∀ m : ℕ, ζ' ^ (m % n) = ζ' ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hζ'.pow_eq_one, one_pow, mul_one]
  have key : ∀ σ : L ≃ₐ[K] L, ∃ k : ZMod n, σ α = ζ' ^ k.val * α := fun σ => by
    have hroot : (σ α / α) ^ n = 1 := by
      rw [div_pow, ← map_pow, hα, AlgEquiv.commutes, div_self ((_root_.map_ne_zero _).mpr ha)]
    obtain ⟨i, hi, e⟩ := hζ'.eq_pow_of_pow_eq_one hroot
    refine ⟨i, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, e, div_mul_cancel₀ _ hα0]
  have uniq : ∀ k m : ZMod n, ζ' ^ k.val * α = ζ' ^ m.val * α → k = m := fun k m h =>
    ZMod.val_injective n (hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (mul_right_cancel₀ hα0 h))
  choose k hk using key
  have hmul : ∀ σ τ : L ≃ₐ[K] L, k (σ * τ) = k σ + k τ := fun σ τ => by
    apply uniq
    rw [← hk, AlgEquiv.mul_apply, hk τ, map_mul, map_pow, AlgEquiv.commutes, hk σ,
      ZMod.val_add, hpowval, pow_add]
    ring
  have hone : k 1 = 0 := by
    apply uniq
    rw [← hk, AlgEquiv.one_apply, ZMod.val_zero, pow_zero, one_mul]
  let φ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n) :=
    { toFun := fun σ => Multiplicative.ofAdd (k σ)
      map_one' := by rw [hone]; rfl
      map_mul' := fun σ τ => by rw [hmul]; rfl }
  have hinj : Function.Injective φ := fun σ τ h => by
    have hkk : k σ = k τ := Multiplicative.ofAdd.injective h
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    change σ α = τ α
    rw [hk σ, hk τ, hkk]
  have hφ : ∀ (σ : L ≃ₐ[K] L) (m : ZMod n),
      σ α = ζ' ^ m.val * α ↔ φ σ = Multiplicative.ofAdd m := fun σ m => by
    constructor
    · intro h
      exact congrArg Multiplicative.ofAdd (uniq _ _ ((hk σ).symm.trans h))
    · intro h
      rw [hk σ, Multiplicative.ofAdd.injective h]
  
  have hcyc : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_injective φ hinj
  have hdvd : Nat.card (L ≃ₐ[K] L) ∣ n := by
    rw [Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    have := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
  have hrank : finrank K L = Nat.card (L ≃ₐ[K] L) := (IsGalois.card_aut_eq_finrank K L).symm
  set d := Nat.card (L ≃ₐ[K] L)
  have hfix : α ^ d ∈ Set.range (algebraMap K L) := by
    rw [← IntermediateField.mem_bot,
      ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
    rintro ⟨σ, -⟩
    change σ (α ^ d) = α ^ d
    have h1 : (φ σ) ^ d = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
    have h2 : (d * (k σ).val : ZMod n) = 0 := by
      have : d • k σ = 0 := by
        rw [← ofAdd_eq_one, ofAdd_nsmul]
        exact h1
      rwa [nsmul_eq_mul, ← ZMod.natCast_zmod_val (k σ)] at this
    have h3 : n ∣ d * (k σ).val := by
      rw [← Nat.cast_mul] at h2
      exact (ZMod.natCast_eq_zero_iff _ _).mp h2
    rw [map_pow, hk σ, mul_pow, ← pow_mul, mul_comm (k σ).val d,
      (hζ'.pow_eq_one_iff_dvd _).mpr h3, one_mul]
  refine ⟨⟨hspl, hgal⟩, ⟨φ, hinj, hφ⟩, hcyc, hdvd, hrank, hfix, ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hfix
    have := irreducible_X_pow_sub_C_of_root_adjoin_eq_top (K := K) (a := a)
      (by rw [hrank, h, hα]) htop
    rwa [hrank, h] at this
  · have hint : IsIntegral K α := halg.isIntegral
    have hmin : X ^ n - C a = minpoly K α :=
      minpoly.eq_of_irreducible_of_monic h (by simp [hα]) (monic_X_pow_sub_C a hn.ne')
    have := adjoin.finrank hint
    rw [htop, finrank_top', ← hmin, natDegree_X_pow_sub_C, hrank] at this
    exact this

 

@[book "def:kumm-kummer"]
def IsKummerExtBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Prop :=
  (∃ ζ : K, IsPrimitiveRoot ζ n) ∧
    ∃ α : L, α ^ n ∈ Set.range (algebraMap K L) ∧ K⟮α⟯ = ⊤

 

@[book "def:kumm-resolvent"]
def lagrangeResolventBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (n : ℕ) (ζ : K) (θ : L) : L :=
  ∑ i ∈ Finset.range n, algebraMap K L ζ ^ i * (σ ^ i) θ

 

@[book "thm:kumm-cyclic"]
theorem kumm_cyclic {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)] {n : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hcard : Nat.card (L ≃ₐ[K] L) = n) :
    ∃ β : L, β ^ n ∈ Set.range (algebraMap K L) ∧ K⟮β⟯ = ⊤ := by
  have hf : finrank K L = n := (IsGalois.card_aut_eq_finrank K L).symm.trans hcard
  subst hf
  exact exists_root_adjoin_eq_top_of_isCyclic K L ⟨ζ, (mem_primitiveRoots finrank_pos).mpr hζ⟩

 

@[book "prop:kumm-norm-product"]
theorem kumm_norm_product {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (β : L) :
    algebraMap K L (Algebra.norm K β) = ∏ τ : L ≃ₐ[K] L, τ β ∧
      algebraMap K L (Algebra.trace K L β) = ∑ τ : L ≃ₐ[K] L, τ β :=
  ⟨Algebra.norm_eq_prod_automorphisms K β, trace_eq_sum_automorphisms β⟩

 

@[book "thm:kumm-hilbert90"]
theorem kumm_hilbert90 {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {σ : L ≃ₐ[K] L} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (β : L) :
    Algebra.norm K β = 1 ↔ ∃ γ : L, γ ≠ 0 ∧ β = γ / σ γ := by
  have : IsCyclic (L ≃ₐ[K] L) := ⟨σ, hσ⟩
  constructor
  · intro h
    obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ h
    exact ⟨y, y.ne_zero, hy.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    have hn : Algebra.norm K (σ γ) = Algebra.norm K γ := by
      apply (algebraMap K L).injective
      rw [Algebra.norm_eq_prod_automorphisms, Algebra.norm_eq_prod_automorphisms]
      exact Fintype.prod_equiv (Equiv.mulRight σ) _ _ fun τ => rfl
    have hσγ : σ γ ≠ 0 := (map_ne_zero σ).mpr hγ
    have h2 := congrArg (Algebra.norm K) (div_mul_cancel₀ γ hσγ)
    rw [map_mul, hn] at h2
    exact mul_right_cancel₀ (Algebra.norm_ne_zero_iff.mpr hγ) (h2.trans (one_mul _).symm)

 

@[book "prop:kumm-pythagorean"]
theorem kumm_pythagorean :
    (∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      x = (m ^ 2 - n ^ 2) / (m ^ 2 + n ^ 2) ∧ y = 2 * m * n / (m ^ 2 + n ^ 2)) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      ∃ t : ℚ, (a : ℚ) = t * (m ^ 2 - n ^ 2) ∧ (b : ℚ) = t * (2 * m * n) ∧
        (c : ℚ) = t * (m ^ 2 + n ^ 2)) := by
  have circle : ∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → ∃ m n : ℤ, Int.gcd m n = 1 ∧
      x = (m ^ 2 - n ^ 2) / (m ^ 2 + n ^ 2) ∧ y = 2 * m * n / (m ^ 2 + n ^ 2) := by
    intro x y h
    by_cases hx : x = -1
    · have hy : y = 0 := by
        subst hx
        have : y ^ 2 = 0 := by linear_combination h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      refine ⟨0, 1, by simp, ?_, ?_⟩ <;> simp [hx, hy]
    have h1x : 1 + x ≠ 0 := fun h0 => hx (by linear_combination h0)
    set t : ℚ := y / (1 + x) with ht
    have htdef : t * (1 + x) = y := by rw [ht]; field_simp
    have keyx : x * (1 + t ^ 2) = 1 - t ^ 2 := by
      have e : (1 + x) * (x * (1 + t ^ 2) - (1 - t ^ 2)) = 0 := by
        linear_combination h + (t * (1 + x) + y) * htdef
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h1x)
    have keyy : y * (1 + t ^ 2) = 2 * t := by
      have e : (1 + x) * (y * (1 + t ^ 2) - 2 * t) = 0 := by
        linear_combination (y * t - 2 - (x - 1)) * htdef + t * h
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left h1x)
    have hnum : (t.num : ℚ) = t * t.den := t.mul_den_eq_num.symm
    have hden : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
    refine ⟨t.den, t.num, ?_, ?_, ?_⟩
    · rw [Int.gcd_comm]
      exact t.reduced
    · push_cast
      rw [eq_div_iff (by positivity), hnum]
      linear_combination (t.den : ℚ) ^ 2 * keyx
    · push_cast
      rw [eq_div_iff (by positivity), hnum]
      linear_combination (t.den : ℚ) ^ 2 * keyy
  refine ⟨circle, fun a b c ha hb hc habc => ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := by positivity
  have hq : ((a : ℚ) / c) ^ 2 + ((b : ℚ) / c) ^ 2 = 1 := by
    have : ((a : ℚ)) ^ 2 + (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast habc
    field_simp
    linear_combination this
  obtain ⟨m, n, hmn, hxa, hyb⟩ := circle _ _ hq
  have hs : ((m : ℚ) ^ 2 + (n : ℚ) ^ 2) ≠ 0 := by
    intro h0
    rw [h0, div_zero, div_eq_zero_iff] at hxa
    rcases hxa with h | h
    · exact ha.ne' (by exact_mod_cast h)
    · exact hc0 h
  refine ⟨m, n, hmn, c / (m ^ 2 + n ^ 2), ?_, ?_, ?_⟩
  · rw [div_eq_iff hc0] at hxa
    rw [hxa]
    field_simp
  · rw [div_eq_iff hc0] at hyb
    rw [hyb]
    field_simp
  · field_simp

 

@[book "thm:kumm-cubic"]
theorem kumm_cubic {K : Type u} {M : Type v} [Field K] [CharZero K] [Field M] [Algebra K M]
    (p q : K) {ω x₁ x₂ x₃ r₁ r₂ δ : M} (hω : IsPrimitiveRoot ω 3)
    (hf : (X ^ 3 + C p * X + C q).map (algebraMap K M) =
      (X - C x₁) * (X - C x₂) * (X - C x₃))
    (hr₁ : r₁ = x₁ + ω * x₂ + ω ^ 2 * x₃) (hr₂ : r₂ = x₁ + ω ^ 2 * x₂ + ω * x₃)
    (hδ : δ = (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) :
    (r₁ * r₂ = -3 * algebraMap K M p ∧ r₁ ^ 3 + r₂ ^ 3 = -27 * algebraMap K M q ∧
      r₁ ^ 3 - r₂ ^ 3 = 3 * (ω - ω ^ 2) * δ) ∧
      δ ^ 2 = algebraMap K M (-4 * p ^ 3 - 27 * q ^ 2) ∧
      x₁ = (r₁ + r₂) / 3 ∧ x₂ = (ω ^ 2 * r₁ + ω * r₂) / 3 ∧ x₃ = (ω * r₁ + ω ^ 2 * r₂) / 3 := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hω1 := cube_root_sum hω
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] at hf
  obtain ⟨e1, e2, e3⟩ := vieta_depressed_cubic hf
  simp only [map_sub, map_mul, map_pow, map_neg, map_ofNat]
  subst hr₁ hr₂ hδ
  refine ⟨⟨by grind, by grind, by grind⟩, by grind, by grind, by grind, by grind⟩

 
theorem vieta_depressed_quartic {M : Type v} [Field M] {p q r a b c d : M}
    (h : (X ^ 4 + C p * X ^ 2 + C q * X + C r : M[X]) =
      (X - C a) * (X - C b) * (X - C c) * (X - C d)) :
    a + b + c + d = 0 ∧ a * b + a * c + a * d + b * c + b * d + c * d = p ∧
      a * b * c + a * b * d + a * c * d + b * c * d = -q ∧ a * b * c * d = r := by
  have e : (X - C a) * (X - C b) * (X - C c) * (X - C d) =
      X ^ 4 + C (-(a + b + c + d)) * X ^ 3 +
        C (a * b + a * c + a * d + b * c + b * d + c * d) * X ^ 2 +
        C (-(a * b * c + a * b * d + a * c * d + b * c * d)) * X + C (a * b * c * d) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [e] at h
  have h3 := congrArg (fun P => P.coeff 3) h
  have h2 := congrArg (fun P => P.coeff 2) h
  have h1 := congrArg (fun P => P.coeff 1) h
  have h0 := congrArg (fun P => P.coeff 0) h
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h3 h2 h1 h0
  norm_num at h3 h2 h1 h0
  clear h e
  exact ⟨by grind, by grind, by grind, by grind⟩

 

@[book "thm:kumm-quartic"]
theorem kumm_quartic {K : Type u} {M : Type v} [Field K] [CharZero K] [Field M] [Algebra K M]
    (p q r : K) {x₁ x₂ x₃ x₄ : M}
    (hf : (X ^ 4 + C p * X ^ 2 + C q * X + C r).map (algebraMap K M) =
      (X - C x₁) * (X - C x₂) * (X - C x₃) * (X - C x₄))
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₁₄ : x₁ ≠ x₄) (h₂₃ : x₂ ≠ x₃) (h₂₄ : x₂ ≠ x₄)
    (h₃₄ : x₃ ≠ x₄) :
    let s₁ := x₁ + x₂
    let s₂ := x₁ + x₃
    let s₃ := x₁ + x₄
    ((-s₁ ^ 2 ≠ -s₂ ^ 2 ∧ -s₁ ^ 2 ≠ -s₃ ^ 2 ∧ -s₂ ^ 2 ≠ -s₃ ^ 2) ∧
      -s₁ ^ 2 = (x₁ + x₂) * (x₃ + x₄) ∧ -s₂ ^ 2 = (x₁ + x₃) * (x₂ + x₄) ∧
      -s₃ ^ 2 = (x₁ + x₄) * (x₂ + x₃) ∧
      (X ^ 3 - C (2 * p) * X ^ 2 + C (p ^ 2 - 4 * r) * X + C (q ^ 2)).map (algebraMap K M) =
        (X - C (-s₁ ^ 2)) * (X - C (-s₂ ^ 2)) * (X - C (-s₃ ^ 2))) ∧
      s₁ * s₂ * s₃ = -algebraMap K M q ∧
      x₁ = (s₁ + s₂ + s₃) / 2 ∧ x₂ = (s₁ - s₂ - s₃) / 2 ∧ x₃ = (-s₁ + s₂ - s₃) / 2 ∧
      x₄ = (-s₁ - s₂ + s₃) / 2 := by
  intro s₁ s₂ s₃
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C] at hf ⊢
  obtain ⟨e1, e2, e3, e4⟩ := vieta_depressed_quartic hf
  have hx₄ : x₄ = -(x₁ + x₂ + x₃) := by linear_combination e1
  have hp : algebraMap K M p = x₁ * x₂ + x₁ * x₃ + x₁ * x₄ + x₂ * x₃ + x₂ * x₄ + x₃ * x₄ :=
    e2.symm
  have hq : algebraMap K M q = -(x₁ * x₂ * x₃ + x₁ * x₂ * x₄ + x₁ * x₃ * x₄ + x₂ * x₃ * x₄) := by
    linear_combination e3
  have hr : algebraMap K M r = x₁ * x₂ * x₃ * x₄ := e4.symm
  have d12 : -s₁ ^ 2 - -s₂ ^ 2 = (x₁ - x₄) * (x₃ - x₂) := by
    simp only [s₁, s₂]; rw [hx₄]; ring
  have d13 : -s₁ ^ 2 - -s₃ ^ 2 = (x₁ - x₃) * (x₄ - x₂) := by
    simp only [s₁, s₃]; rw [hx₄]; ring
  have d23 : -s₂ ^ 2 - -s₃ ^ 2 = (x₁ - x₂) * (x₄ - x₃) := by
    simp only [s₂, s₃]; rw [hx₄]; ring
  refine ⟨⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := d12; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₄ (sub_eq_zero.mp h')
    · exact h₂₃ (sub_eq_zero.mp h').symm
  · have := d13; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₃ (sub_eq_zero.mp h')
    · exact h₂₄ (sub_eq_zero.mp h').symm
  · have := d23; rw [h, sub_self] at this
    rcases mul_eq_zero.mp this.symm with h' | h'
    · exact h₁₂ (sub_eq_zero.mp h')
    · exact h₃₄ (sub_eq_zero.mp h').symm
  · simp only [s₁]; rw [hx₄]; ring
  · simp only [s₂]; rw [hx₄]; ring
  · simp only [s₃]; rw [hx₄]; ring
  · rw [prod_three_linear]
    have c2 : -(-s₁ ^ 2 + -s₂ ^ 2 + -s₃ ^ 2) = -(2 * algebraMap K M p) := by
      simp only [s₁, s₂, s₃]; rw [hp, hx₄]; ring
    have c1 : -s₁ ^ 2 * -s₂ ^ 2 + -s₁ ^ 2 * -s₃ ^ 2 + -s₂ ^ 2 * -s₃ ^ 2 =
        algebraMap K M p ^ 2 - 4 * algebraMap K M r := by
      simp only [s₁, s₂, s₃]; rw [hp, hr, hx₄]; ring
    have c0 : -(-s₁ ^ 2 * -s₂ ^ 2 * -s₃ ^ 2) = algebraMap K M q ^ 2 := by
      simp only [s₁, s₂, s₃]; rw [hq, hx₄]; ring
    rw [c2, c1, c0]
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_neg]
    ring
  · simp only [s₁, s₂, s₃]; rw [hq, hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring
  · simp only [s₁, s₂, s₃]; rw [hx₄]; ring

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 9: the quintic

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch09Quintic.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the quintic. It covers:

* the general polynomial;
* the three real roots of $x^5 - 4x + 2$ and its Galois group $S_5$;
* complex conjugation in the Galois group, and a $p$-cycle with a transposition;
* polynomials of prime degree with exactly two nonreal roots;
* transitive subgroups, Tschirnhaus transformations and Bring's form.

The proofs about $x^5 - 4x + 2$ follow the file `Archive/Wiedijk100Theorems/AbelRuffini.lean`
of Mathlib, by Thomas Browning.

Not stated here: the Galois group of the general polynomial, the Abel-Ruffini theorem for the
general polynomial, the construction of polynomials with group $S_p$, the transitive subgroups of
$S_5$, solvable quintics, and the criterion of Galois for degree 5. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Math3.Core

 

universe u v

open Polynomial IntermediateField

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

namespace Math3.A5

 

@[book "def:quin-general-polynomial"]
noncomputable def generalPolynomialBook (K : Type u) [Field K] (n : ℕ) :
    (FractionRing (MvPolynomial (Fin n) K))[X] :=
  X ^ n + ∑ i : Fin n,
    C ((-1) ^ (i.val + 1) *
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.X i)) * X ^ (n - (i.val + 1))

 
noncomputable def quinPhi (R : Type*) [CommRing R] (a b : ℕ) : R[X] :=
  X ^ 5 - C (a : R) * X + C (b : R)

 
@[simp]
theorem quinPhi_map {R S : Type*} [CommRing R] [CommRing S] (a b : ℕ) (f : R →+* S) :
    (quinPhi R a b).map f = quinPhi S a b := by
  simp [quinPhi]

 
@[simp]
theorem quinPhi_coeff_zero {R : Type*} [CommRing R] (a b : ℕ) :
    (quinPhi R a b).coeff 0 = (b : R) := by
  simp [quinPhi, coeff_X_pow]

 
@[simp]
theorem quinPhi_coeff_five {R : Type*} [CommRing R] (a b : ℕ) :
    (quinPhi R a b).coeff 5 = 1 := by
  simp [quinPhi, -map_natCast]

 
theorem quinPhi_degree {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).degree = ((5 : ℕ) : WithBot ℕ) := by
  suffices degree (X ^ 5 - C (a : R) * X) = ((5 : ℕ) : WithBot ℕ) by
    rwa [quinPhi, degree_add_eq_left_of_degree_lt]
    convert! (degree_C_le (R := R)).trans_lt (WithBot.coe_lt_coe.mpr (show 0 < 5 by simp))
  rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
  exact (degree_C_mul_X_le (a : R)).trans_lt (WithBot.coe_lt_coe.mpr (show 1 < 5 by simp))

 
theorem quinPhi_natDegree {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).natDegree = 5 :=
  natDegree_eq_of_degree_eq_some (quinPhi_degree a b)

 
theorem quinPhi_monic {R : Type*} [CommRing R] [Nontrivial R] (a b : ℕ) :
    (quinPhi R a b).Monic := by
  rw [Monic, Polynomial.leadingCoeff, quinPhi_natDegree, quinPhi_coeff_five]

 
theorem quinPhi_irreducible (a b p : ℕ) (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hp2b : ¬p ^ 2 ∣ b) : Irreducible (quinPhi ℚ a b) := by
  rw [← quinPhi_map a b (Int.castRingHom ℚ), ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast]
  on_goal 1 =>
    apply irreducible_of_eisenstein_criterion
    · rwa [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero),
        Int.prime_iff_natAbs_prime]
    · rw [(quinPhi_monic a b).leadingCoeff, Ideal.mem_span_singleton]
      exact mod_cast mt Nat.dvd_one.mp hp.ne_one
    · intro n hn
      rw [Ideal.mem_span_singleton]
      rw [quinPhi_degree] at hn; norm_cast at hn
      interval_cases n <;>
      simp +decide only [quinPhi, coeff_X_pow, coeff_C, Int.natCast_dvd_natCast.mpr,
        hpb, ite_true, coeff_C_mul, ite_false, coeff_X_zero, hpa, coeff_add, zero_add, mul_zero,
        coeff_sub, add_zero, zero_sub, dvd_neg, neg_zero, dvd_mul_of_dvd_left]
    · simp only [quinPhi_degree, ← WithBot.coe_zero]
      decide
    · rw [quinPhi_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact mt Int.natCast_dvd_natCast.mp hp2b
  all_goals exact Monic.isPrimitive (quinPhi_monic a b)

attribute [local simp] map_ofNat in
 
theorem quinPhi_real_roots_le (a b : ℕ) : Fintype.card ((quinPhi ℚ a b).rootSet ℝ) ≤ 3 := by
  rw [← quinPhi_map a b (algebraMap ℤ ℚ), quinPhi, ← one_mul (X ^ 5), ← C_1]
  apply (card_rootSet_le_derivative _).trans
    (Nat.succ_le_succ ((card_rootSet_le_derivative _).trans (Nat.succ_le_succ _)))
  suffices (Polynomial.rootSet (C (20 : ℚ) * X ^ 3) ℝ).Subsingleton by
    norm_num [Fintype.card_le_one_iff_subsingleton, ← mul_assoc] at *
    exact this
  rw [rootSet_C_mul_X_pow] <;>
  norm_num

 
theorem quinPhi_complex_roots (a b : ℕ) (h : (quinPhi ℚ a b).Separable) :
    Fintype.card ((quinPhi ℚ a b).rootSet ℂ) = 5 :=
  (card_rootSet_eq_natDegree h (IsAlgClosed.splits _)).trans (quinPhi_natDegree a b)

 

@[book "prop:quin-real-roots"]
theorem quin_real_roots :
    Fintype.card ((X ^ 5 - C 4 * X + C 2 : ℚ[X]).rootSet ℝ) = 3 ∧
      (∃ x ∈ Set.Ioo (-2 : ℝ) (-1), x ^ 5 - 4 * x + 2 = 0) ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 5 - 4 * x + 2 = 0) ∧
      (∃ x ∈ Set.Ioo (1 : ℝ) 2, x ^ 5 - 4 * x + 2 = 0) := by
  have hc : ∀ s : Set ℝ, ContinuousOn (fun x : ℝ => x ^ 5 - 4 * x + 2) s :=
    fun s => by fun_prop
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) (hc _)
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo _ _)
  refine ⟨?_, ⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩, ⟨z, hz, hfz⟩⟩
  have hΦ : (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = quinPhi ℚ 4 2 := by simp [quinPhi]
  rw [hΦ]
  refine le_antisymm (quinPhi_real_roots_le 4 2) ?_
  have hne : quinPhi ℚ 4 2 ≠ 0 := (quinPhi_monic 4 2).ne_zero
  have key : ↑({x, y, z} : Finset ℝ) ⊆ (quinPhi ℚ 4 2).rootSet ℝ := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff, mem_rootSet_of_ne hne]
    simp only [quinPhi, map_add, map_sub, map_mul, map_pow, aeval_X, Nat.cast_ofNat,
      map_ofNat]
    exact ⟨hfx, hfy, hfz⟩
  have hxy : x ≠ y := ne_of_lt (by linarith [hx.2, hy.1])
  have hxz : x ≠ z := ne_of_lt (by linarith [hx.2, hz.1])
  have hyz : y ≠ z := ne_of_lt (by linarith [hy.2, hz.1])
  have h3 : ({x, y, z} : Finset ℝ).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
  simp only [Finset.coe_sort_coe, Fintype.card_coe, h3]

 
noncomputable def conjGalBook (f : ℚ[X]) : f.Gal :=
  Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ)

 

@[book "prop:quin-conjugation"]
theorem quin_conjugation (f : ℚ[X]) :
    (∀ x : f.rootSet ℂ, (Gal.galActionHom f ℂ (conjGalBook f) x : ℂ) = (starRingEnd ℂ) x) ∧
      (∀ x : f.rootSet ℂ, Gal.galActionHom f ℂ (conjGalBook f) x = x ↔ (x : ℂ).im = 0) ∧
      (Fintype.card (f.rootSet ℂ) = Fintype.card (f.rootSet ℝ) + 2 →
        (Gal.galActionHom f ℂ (conjGalBook f)).IsSwap) := by
  have h1 : ∀ x : f.rootSet ℂ,
      (Gal.galActionHom f ℂ (conjGalBook f) x : ℂ) = (starRingEnd ℂ) x := fun x => by
    rw [conjGalBook, Gal.galActionHom_restrict]
    rfl
  refine ⟨h1, fun x => ?_, fun h => ?_⟩
  · rw [Subtype.ext_iff, h1]
    exact Complex.conj_eq_iff_im
  · rw [← Equiv.Perm.card_support_eq_two]
    apply Nat.add_left_cancel
    rw [← h, ← Set.toFinset_card (f.rootSet ℝ), ← Set.toFinset_card (f.rootSet ℂ)]
    exact (Gal.card_complex_roots_eq_card_real_add_card_not_gal_inv f).symm

 

@[book "prop:quin-cycle-transposition"]
theorem quin_cycle_transposition {p : ℕ} (hp : p.Prime) {σ τ : Equiv.Perm (Fin p)}
    (hσ : σ.IsCycle) (hσp : σ.support.card = p) (hτ : τ.IsSwap) :
    Subgroup.closure ({σ, τ} : Set (Equiv.Perm (Fin p))) = ⊤ :=
  Equiv.Perm.closure_prime_cycle_swap (by rwa [Fintype.card_fin]) hσ
    (Finset.eq_univ_of_card _ (by rw [hσp, Fintype.card_fin])) hτ

 
theorem quinPhi_gal (a b : ℕ) (hab : b < a) (h_irred : Irreducible (quinPhi ℚ a b)) :
    Function.Bijective (Gal.galActionHom (quinPhi ℚ a b) ℂ) := by
  apply Gal.galActionHom_bijective_of_prime_degree' h_irred
  · simp only [quinPhi_natDegree]; decide
  · rw [quinPhi_complex_roots a b h_irred.separable, Nat.succ_le_succ_iff]
    exact (quinPhi_real_roots_le a b).trans (Nat.le_succ 3)
  · simp_rw [quinPhi_complex_roots a b h_irred.separable, Nat.succ_le_succ_iff]
    have q_ne_zero : quinPhi ℚ a b ≠ 0 := (quinPhi_monic a b).ne_zero
    obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y : ℝ, x ≠ y ∧ aeval x (quinPhi ℚ a b) = 0 ∧
        aeval y (quinPhi ℚ a b) = 0 := by
      let f : ℝ → ℝ := fun x : ℝ => aeval x (quinPhi ℚ a b)
      have hf : f = fun x : ℝ => x ^ 5 - a * x + b := by simp [f, quinPhi]
      have hc : ∀ s : Set ℝ, ContinuousOn f s := fun s => (quinPhi ℚ a b).continuousOn_aeval
      have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr (Nat.one_le_of_lt hab)
      have hle : (0 : ℝ) ≤ 1 := zero_le_one
      have hf0 : 0 ≤ f 0 := by simp [hf]
      by_cases hb : (1 : ℝ) - a + b < 0
      · have hf1 : f 1 < 0 := by simp [hf, hb]
        have hfa : 0 ≤ f a := by
          simp_rw [hf, ← sq]
          refine add_nonneg (sub_nonneg.mpr (pow_right_mono₀ ha ?_)) ?_ <;> norm_num
        obtain ⟨x, ⟨-, hx1⟩, hx2⟩ :=
          intermediate_value_Ico' hle (hc _) (Set.mem_Ioc.mpr ⟨hf1, hf0⟩)
        obtain ⟨y, ⟨hy1, -⟩, hy2⟩ :=
          intermediate_value_Ioc ha (hc _) (Set.mem_Ioc.mpr ⟨hf1, hfa⟩)
        exact ⟨x, y, (hx1.trans hy1).ne, hx2, hy2⟩
      · replace hb : (b : ℝ) = a - 1 := by linarith [show (b : ℝ) + 1 ≤ a from mod_cast hab]
        have hf1 : f 1 = 0 := by simp [hf, hb]
        have hfa :=
          calc
            f (-a) = (a : ℝ) ^ 2 - (a : ℝ) ^ 5 + b := by
              norm_num [hf, ← sq, sub_eq_add_neg, add_comm, Odd.neg_pow (by decide : Odd 5)]
            _ ≤ (a : ℝ) ^ 2 - (a : ℝ) ^ 3 + (a - 1) := by gcongr <;> linarith
            _ = -((a : ℝ) - 1) ^ 2 * (a + 1) := by ring
            _ ≤ 0 := by nlinarith
        have ha' := neg_nonpos.mpr (hle.trans ha)
        obtain ⟨x, ⟨-, hx1⟩, hx2⟩ :=
          intermediate_value_Icc ha' (hc _) (Set.mem_Icc.mpr ⟨hfa, hf0⟩)
        exact ⟨x, 1, (hx1.trans_lt zero_lt_one).ne, hx2, hf1⟩
    have key : ↑({x, y} : Finset ℝ) ⊆ (quinPhi ℚ a b).rootSet ℝ := by
      simp [Set.insert_subset, mem_rootSet_of_ne q_ne_zero, hx, hy]
    convert! Fintype.card_le_of_embedding (Set.embeddingOfSubset _ _ key)
    simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_singleton,
      Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp hxy)]

 

@[book "thm:quin-example"]
theorem quin_example :
    Function.Bijective (Gal.galActionHom (X ^ 5 - C 4 * X + C 2 : ℚ[X]) ℂ) ∧
      ∀ x : ℂ, aeval x (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = 0 → x ∉ solvableByRad ℚ ℂ := by
  have hΦ : (X ^ 5 - C 4 * X + C 2 : ℚ[X]) = quinPhi ℚ 4 2 := by simp [quinPhi]
  rw [hΦ]
  have hirr := quinPhi_irreducible 4 2 2 Nat.prime_two (by decide) (by decide) (by decide)
  have hbij := quinPhi_gal 4 2 (by decide) hirr
  refine ⟨hbij, fun x hx hrad => ?_⟩
  have := isSolvable_gal_of_irreducible hrad hirr hx
  refine Equiv.Perm.not_isSolvable _ (le_of_eq ?_) (Group.isSolvable_of_surjective hbij.2)
  rw_mod_cast [Cardinal.mk_fintype, quinPhi_complex_roots 4 2 hirr.separable]

 

@[book "thm:quin-prime-two-nonreal"]
theorem quin_prime_two_nonreal {p : ℕ} (hp : p.Prime) {f : ℚ[X]} (hirr : Irreducible f)
    (hdeg : f.natDegree = p)
    (hroots : Fintype.card (f.rootSet ℂ) = Fintype.card (f.rootSet ℝ) + 2) :
    Function.Bijective (Gal.galActionHom f ℂ) ∧
      (5 ≤ p → ∀ x : ℂ, aeval x f = 0 → x ∉ solvableByRad ℚ ℂ) := by
  have hbij := Gal.galActionHom_bijective_of_prime_degree hirr (by rw [hdeg]; exact hp) hroots
  refine ⟨hbij, fun h5 x hx hrad => ?_⟩
  have := isSolvable_gal_of_irreducible hrad hirr hx
  have hcard : Fintype.card (f.rootSet ℂ) = p := by
    rw [card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _), hdeg]
  refine Equiv.Perm.not_isSolvable (f.rootSet ℂ) ?_ (Group.isSolvable_of_surjective hbij.2)
  rw [Cardinal.mk_fintype, hcard]
  exact_mod_cast h5

 

@[book "def:quin-transitive-subgroup"]
def IsTransitiveSubgroupBook {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ i j : Fin n, ∃ σ ∈ G, σ i = j

 

theorem rootSet_minpoly_subset {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (E : IntermediateField K L) [Normal K E] {γ : L} (hγ : γ ∈ E) :
    (minpoly K γ).rootSet L ⊆ E := by
  intro r hr
  rw [mem_rootSet] at hr
  have hs := (inferInstance : Normal K E).splits ⟨γ, hγ⟩
  rw [IntermediateField.minpoly_eq] at hs
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hr.1) (i := algebraMap E L)
    (x := r) (by rw [IsRoot.def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      eval_map_algebraMap]; exact hr.2)
  rw [← hy]
  exact y.2

 

@[book "prop:quin-bring"]
theorem quin_bring {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {f : K[X]} (hf : Irreducible f) {α : L} (hα : aeval α f = 0)
    (hsplit : (f.map (algebraMap K L)).Splits) (g : K[X])
    (hdeg : (minpoly K (aeval α g)).natDegree = f.natDegree) :
    K⟮aeval α g⟯ = K⟮α⟯ ∧
      adjoin K ((minpoly K (aeval α g)).rootSet L) = adjoin K (f.rootSet L) := by
  set β := aeval α g
  have hαint : IsIntegral K α := IsAlgebraic.isIntegral ⟨f, hf.ne_zero, hα⟩
  have hfin : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hαint
  have hβmem : β ∈ K⟮α⟯ := by
    have : β = (K⟮α⟯.val) (aeval (AdjoinSimple.gen K α) g) := by
      rw [← aeval_algHom_apply]
      rfl
    rw [this]
    exact Subtype.mem _
  have hβint : IsIntegral K β :=
    (IsIntegral.of_finite K (⟨β, hβmem⟩ : K⟮α⟯)).map K⟮α⟯.val
  have hmin : f * C f.leadingCoeff⁻¹ = minpoly K α := minpoly.eq_of_irreducible hf hα
  have hdegα : (minpoly K α).natDegree = f.natDegree := by
    rw [← hmin, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hf.ne_zero))]
  have heq : K⟮β⟯ = K⟮α⟯ := by
    apply IntermediateField.eq_of_le_of_finrank_eq (adjoin_simple_le_iff.mpr hβmem)
    rw [adjoin.finrank hβint, adjoin.finrank hαint, hdeg, hdegα]
  refine ⟨heq, ?_⟩
  set A := adjoin K (f.rootSet L)
  have : IsSplittingField K A f := adjoin_rootSet_isSplittingField hsplit
  have hA : Normal K A := Normal.of_isSplittingField f
  have hαA : α ∈ A := subset_adjoin _ _ (mem_rootSet.mpr ⟨hf.ne_zero, hα⟩)
  have hβA : β ∈ A := adjoin_simple_le_iff.mpr hαA hβmem
  have hqA : (minpoly K β).rootSet L ⊆ A := rootSet_minpoly_subset A hβA
  have hqsplit : ((minpoly K β).map (algebraMap K L)).Splits := by
    have hs := hA.splits ⟨β, hβA⟩
    rw [IntermediateField.minpoly_eq] at hs
    have := hs.map (algebraMap A L)
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
  set B := adjoin K ((minpoly K β).rootSet L)
  have : IsSplittingField K B (minpoly K β) := adjoin_rootSet_isSplittingField hqsplit
  have hB : Normal K B := Normal.of_isSplittingField (minpoly K β)
  have hβB : β ∈ B :=
    subset_adjoin _ _ (mem_rootSet.mpr ⟨minpoly.ne_zero hβint, minpoly.aeval K β⟩)
  have hαB : α ∈ B := by
    have : α ∈ K⟮β⟯ := heq ▸ mem_adjoin_simple_self K α
    exact adjoin_simple_le_iff.mpr hβB this
  have hfB : f.rootSet L ⊆ B := by
    intro r hr
    apply rootSet_minpoly_subset B hαB
    rw [mem_rootSet] at hr ⊢
    refine ⟨minpoly.ne_zero hαint, ?_⟩
    rw [← hmin, aeval_mul, hr.2, zero_mul]
  exact le_antisymm (adjoin_le_iff.mpr hqA) (adjoin_le_iff.mpr hfB)

 

@[book "def:quin-bring-form"]
def IsBringFormBook {K : Type u} [Field K] (f : K[X]) : Prop :=
  ∃ a : K, f = X ^ 5 + X + C a

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 10: computing Galois groups

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch10ComputingGaloisGroups.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on computing Galois groups. It covers:

* the discriminant of a polynomial and its formula by the derivative, with the cubic case;
* the discriminant and the alternating group;
* the resolvent cubic of a quartic and resolvent polynomials.

Not stated here: the group of a cubic, the transitive subgroups of $S_4$, the group of a quartic,
telling $C_4$ from $D_4$, Dedekind's theorem, the reduction of $x^4 + 1$, Chebotarev's density
theorem and the density of a pattern, the rational roots of resolvents, the solvable transitive
groups of degree 5, the sextic resolvent, abelian groups over $\mathbb{Q}$ and Hilbert's
irreducibility theorem. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Basic
import Math3.Core

 

universe u v

open Polynomial

namespace Math3.A5

 
def deltaBook {L : Type v} [Field L] {n : ℕ} (α : Fin n → L) : L :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j)

 

@[book "def:cgal-discriminant"]
def discrRootsBook {L : Type v} [Field L] {n : ℕ} (a : L) (α : Fin n → L) : L :=
  a ^ (2 * n - 2) * deltaBook α ^ 2

 
theorem sum_card_Ioi (n : ℕ) : ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) / 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Finset.sum_range_reflect (fun i => i) n,
    Finset.sum_range_id]

 
theorem deltaBook_eq {L : Type v} [Field L] {n : ℕ} (α : Fin n → L) :
    deltaBook α = (-1) ^ (∑ i : Fin n, (Finset.Ioi i).card) * (Matrix.vandermonde α).det := by
  rw [Matrix.det_vandermonde, deltaBook, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_neg]
  simp only [neg_sub]

 
theorem eval_derivative_prod_X_sub_C {L : Type v} [Field L] {n : ℕ} (α : Fin n → L)
    (k : Fin n) :
    (derivative (∏ i, (X - C (α i)))).eval (α k) = ∏ j ∈ Finset.univ.erase k, (α k - α j) := by
  have h := Finset.mul_prod_erase Finset.univ (fun i => X - C (α i)) (Finset.mem_univ k)
  beta_reduce at h
  rw [← h, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp only [eval_sub, eval_X, eval_C]

 
theorem discrRootsBook_three {L : Type v} [Field L] (a r₁ r₂ r₃ : L) :
    discrRootsBook a ![r₁, r₂, r₃] = a ^ 4 * ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext x; fin_cases x <;> simp
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext x; fin_cases x <;> simp
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext x; fin_cases x <;> simp
  simp only [discrRootsBook, deltaBook, Fin.prod_univ_three, h0, h1, h2]
  simp

 

@[book "prop:cgal-cubic-formula"]
theorem cgal_cubic_formula {L : Type v} [Field L] :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (a : L) (α : Fin n → L),
      discrRootsBook a α = (-1) ^ (n * (n - 1) / 2) * a ^ (n - 2) *
        ∏ i, (derivative (C a * ∏ j, (X - C (α j)))).eval (α i)) ∧
    (∀ p q r₁ r₂ r₃ : L,
      (X ^ 3 + C p * X + C q : L[X]) = (X - C r₁) * (X - C r₂) * (X - C r₃) →
      discrRootsBook 1 ![r₁, r₂, r₃] = -4 * p ^ 3 - 27 * q ^ 2) ∧
    (∀ a b c d r₁ r₂ r₃ : L, (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : L[X]) =
        C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) →
      discrRootsBook a ![r₁, r₂, r₃] =
        b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
          18 * a * b * c * d) := by
  have general : ∀ a b c d r₁ r₂ r₃ : L, (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : L[X]) =
      C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) →
      discrRootsBook a ![r₁, r₂, r₃] =
        b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 +
          18 * a * b * c * d := by
    intro a b c d r₁ r₂ r₃ h
    have e : C a * ((X - C r₁) * (X - C r₂) * (X - C r₃)) =
        C a * X ^ 3 + C (-(a * (r₁ + r₂ + r₃))) * X ^ 2 +
          C (a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * X + C (-(a * (r₁ * r₂ * r₃))) := by
      simp only [map_neg, map_add, map_mul]
      ring
    rw [e] at h
    have h2 := congrArg (fun P => P.coeff 2) h
    have h1 := congrArg (fun P => P.coeff 1) h
    have h0 := congrArg (fun P => P.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
    norm_num at h2 h1 h0
    clear h e
    have hb : b = -(a * (r₁ + r₂ + r₃)) := by grind
    have hc : c = a * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) := by grind
    have hd : d = -(a * (r₁ * r₂ * r₃)) := by grind
    rw [discrRootsBook_three]
    subst hb hc hd
    ring
  refine ⟨fun {n} hn a α => ?_, fun p q r₁ r₂ r₃ h => ?_, general⟩
  · have hsplit : ∀ k : Fin n, ∏ j ∈ Finset.univ.erase k, (α k - α j) =
        (∏ j ∈ Finset.Ioi k, (α k - α j)) * ∏ j ∈ Finset.Iio k, (α k - α j) := fun k => by
      rw [← Finset.compl_singleton, ← Finset.Ioi_disjUnion_Iio, Finset.prod_disjUnion]
    have hswap : ∏ k : Fin n, ∏ j ∈ Finset.Iio k, (α k - α j) = (Matrix.vandermonde α).det := by
      rw [Matrix.det_vandermonde]
      exact Finset.prod_comm' (fun k j => by simp)
    have hprod : ∏ i, (derivative (C a * ∏ j, (X - C (α j)))).eval (α i) =
        a ^ n * (deltaBook α * (Matrix.vandermonde α).det) := by
      simp only [derivative_C_mul, eval_mul, eval_C, eval_derivative_prod_X_sub_C, hsplit,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hswap]
      rfl
    rw [hprod, discrRootsBook, deltaBook_eq, sum_card_Ioi, show 2 * n - 2 = (n - 2) + n by omega,
      pow_add]
    ring
  · have h' : (C 1 * X ^ 3 + C 0 * X ^ 2 + C p * X + C q : L[X]) =
        C 1 * ((X - C r₁) * (X - C r₂) * (X - C r₃)) := by
      simp only [C_1, C_0, one_mul, zero_mul, add_zero]
      exact h
    rw [general 1 0 p q r₁ r₂ r₃ h']
    ring

 
theorem det_vandermonde_comp_perm {L : Type v} [Field L] {n : ℕ} (α : Fin n → L)
    (π : Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (α ∘ π)).det = Equiv.Perm.sign π * (Matrix.vandermonde α).det := by
  rw [← Matrix.det_permute]
  rfl

 

@[book "thm:cgal-discriminant-square"]
theorem cgal_discriminant_square {K : Type u} {L : Type v} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {n : ℕ} (hn : 2 ≤ n) {f : K[X]}
    (hdeg : f.natDegree = n) {α : Fin n → L} (hα : Function.Injective α)
    (hf : f.map (algebraMap K L) = C (algebraMap K L f.leadingCoeff) * ∏ i, (X - C (α i))) :
    (∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (deltaBook α) = Equiv.Perm.sign π * deltaBook α) ∧
    ((∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      Equiv.Perm.sign π = 1) ↔
      ∃ c : K, algebraMap K L c ^ 2 = discrRootsBook (algebraMap K L f.leadingCoeff) α) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hdeg
    omega
  have ha : algebraMap K L f.leadingCoeff ≠ 0 := by simpa using hf0
  have hδ : deltaBook α ≠ 0 := by
    rw [deltaBook_eq]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hα)
  have hV : ∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (Matrix.vandermonde α).det = Equiv.Perm.sign π * (Matrix.vandermonde α).det := by
    intro σ π hσ
    have h1 : σ (Matrix.vandermonde α).det =
        ((σ : L →+* L).mapMatrix (Matrix.vandermonde α)).det :=
      RingHom.map_det (σ : L →+* L) _
    have h2 : (σ : L →+* L).mapMatrix (Matrix.vandermonde α) = Matrix.vandermonde (α ∘ π) := by
      ext i j
      simp [Matrix.vandermonde_apply, hσ]
    rw [h1, h2, det_vandermonde_comp_perm]
  have part1 : ∀ (σ : L ≃ₐ[K] L) (π : Equiv.Perm (Fin n)), (∀ i, σ (α i) = α (π i)) →
      σ (deltaBook α) = Equiv.Perm.sign π * deltaBook α := by
    intro σ π hσ
    rw [deltaBook_eq, map_mul, hV σ π hσ, map_pow, map_neg, map_one]
    ring
  have hsqrt : discrRootsBook (algebraMap K L f.leadingCoeff) α =
      (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) ^ 2 := by
    rw [discrRootsBook, show 2 * n - 2 = (n - 1) * 2 by omega, pow_mul]
    ring
  refine ⟨part1, ⟨fun H => ?_, ?_⟩⟩
  · have hroot : ∀ r : L, aeval r f = 0 → ∃ j, r = α j := by
      intro r hr
      have h : eval r (f.map (algebraMap K L)) = 0 := by rw [eval_map_algebraMap, hr]
      rw [hf, eval_mul, eval_C, eval_prod] at h
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h ha
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h
        exact ⟨j, by simpa [sub_eq_zero] using hj⟩
    have hαroot : ∀ i, aeval (α i) f = 0 := by
      intro i
      rw [← eval_map_algebraMap, hf, eval_mul, eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    have hperm : ∀ σ : L ≃ₐ[K] L, ∃ π : Equiv.Perm (Fin n), ∀ i, σ (α i) = α (π i) := by
      intro σ
      have hex : ∀ i, ∃ j, σ (α i) = α j := fun i => by
        apply hroot
        have h := aeval_algHom_apply (σ : L →ₐ[K] L) (α i) f
        rw [hαroot i, map_zero] at h
        exact h
      choose g hg using hex
      have hinj : Function.Injective g := fun i i' h => hα (σ.injective (by rw [hg, hg, h]))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hg⟩
    have hfix : deltaBook α ∈ Set.range (algebraMap K L) := by
      rw [← IntermediateField.mem_bot,
        ← OrderIso.map_bot IsGalois.intermediateFieldEquivSubgroup.symm]
      rintro ⟨σ, -⟩
      change σ (deltaBook α) = deltaBook α
      obtain ⟨π, hπ⟩ := hperm σ
      rw [part1 σ π hπ, H σ π hπ, Units.val_one, Int.cast_one, one_mul]
    obtain ⟨d, hd⟩ := hfix
    refine ⟨f.leadingCoeff ^ (n - 1) * d, ?_⟩
    rw [hsqrt, map_mul, map_pow, hd]
  · rintro ⟨c, hc⟩ σ π hσ
    have key : (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) ^ 2 =
        algebraMap K L c ^ 2 := by
      rw [hc, hsqrt]
    have hfixed : σ (algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α) =
        algebraMap K L f.leadingCoeff ^ (n - 1) * deltaBook α := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp key with h | h <;> rw [h] <;> simp
    rw [map_mul, map_pow, AlgEquiv.commutes, part1 σ π hσ] at hfixed
    have h1 : (Equiv.Perm.sign π : L) * deltaBook α = deltaBook α :=
      mul_left_cancel₀ (pow_ne_zero _ ha) hfixed
    have h2 : ((Equiv.Perm.sign π : ℤ) : L) = 1 :=
      mul_right_cancel₀ hδ (h1.trans (one_mul _).symm)
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · exact h
    · rw [h] at h2
      norm_num at h2

 

@[book "def:cgal-resolvent-cubic"]
noncomputable def resolventCubicBook {L : Type v} [Field L] (α : Fin 4 → L) : L[X] :=
  (X - C (α 0 * α 1 + α 2 * α 3)) * (X - C (α 0 * α 2 + α 1 * α 3)) *
    (X - C (α 0 * α 3 + α 1 * α 2))

 

@[book "def:cgal-resolvent"]
noncomputable def resolventBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (α : Fin n → L) (F : MvPolynomial (Fin n) K) : L[X] :=
  open Classical in
  ∏ G ∈ Finset.univ.image (fun τ : Equiv.Perm (Fin n) => MvPolynomial.rename τ F),
    (X - C (MvPolynomial.aeval α G))

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 11: algebraic closure

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch11AlgebraicClosure.lean) · 23 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on algebraically closed fields and transcendence. It covers:

* algebraically closed fields and the four equivalent forms of the definition;
* the algebraic closure, its existence and its uniqueness up to isomorphism;
* the subfields of the algebraic closure of $\mathbb{F}_p$;
* the countability of the algebraic numbers and Liouville's theorem;
* algebraic independence, transcendence bases and the transcendence degree;
* the classification of algebraically closed fields;
* rational functions, Lüroth's theorem and the rational parametrization of the circle.

Not stated here: the transcendence of $e$ and $\pi$. The handbook gives the reason.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.NumberTheory.Transcendental.Liouville.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Math3.Core

 

universe u v w

open Polynomial IntermediateField

namespace Math3.A5

 

@[book "def:aclo-closed"]
def IsAlgClosedBook (F : Type u) [Field F] : Prop :=
  ∀ p : F[X], 0 < p.degree → ∃ x, p.IsRoot x

 
theorem isAlgClosedBook_iff (F : Type u) [Field F] : IsAlgClosedBook F ↔ IsAlgClosed F := by
  constructor
  · intro H
    exact IsAlgClosed.of_exists_root F fun p _ hirr => H p (degree_pos_of_irreducible hirr)
  · intro H p hp
    exact IsAlgClosed.exists_root p hp.ne'

 

@[book "thm:aclo-closed-equiv"]
theorem aclo_closed_equiv (F : Type u) [Field F] :
    List.TFAE [IsAlgClosedBook F,
      ∀ p : F[X], 0 < p.degree →
        ∃ s : Multiset F, p = C p.leadingCoeff * (s.map fun a => X - C a).prod,
      ∀ p : F[X], Irreducible p ↔ p.degree = 1,
      ∀ (E : Type u) [Field E] [Algebra F E] [Algebra.IsAlgebraic F E],
        Function.Bijective (algebraMap F E)] := by
  have h1 := isAlgClosedBook_iff F
  tfae_have 1 → 2 := fun H p _ => by
    have := h1.mp H
    exact ⟨p.roots, (IsAlgClosed.splits p).eq_prod_roots⟩
  tfae_have 2 → 1 := fun H p hp => by
    obtain ⟨s, hs⟩ := H p hp
    have hsplit : p.Splits := splits_iff_exists_multiset.mpr ⟨s, hs⟩
    exact hsplit.exists_eval_eq_zero hp.ne'
  tfae_have 1 → 3 := fun H p => by
    have := h1.mp H
    exact ⟨IsAlgClosed.degree_eq_one_of_irreducible F, irreducible_of_degree_eq_one⟩
  tfae_have 3 → 1 := fun H => h1.mpr (IsAlgClosed.of_exists_root F fun p _ hirr =>
    exists_root_of_degree_eq_one ((H p).mp hirr))
  tfae_have 1 → 4 := fun H E _ _ _ => by
    have := h1.mp H
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  tfae_have 4 → 1 := fun H p hp => by
    have hp0 : p ≠ 0 := ne_zero_of_degree_gt hp
    have hu : ¬IsUnit p := fun hu => by
      rw [degree_eq_zero_of_isUnit hu] at hp
      exact lt_irrefl _ hp
    obtain ⟨q, hq, hqp⟩ := WfDvdMonoid.exists_irreducible_factor hu hp0
    have := Fact.mk hq
    have : Module.Finite F (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
    obtain ⟨x, hx⟩ := (H (AdjoinRoot q)).2 (AdjoinRoot.root q)
    have h2 : aeval (AdjoinRoot.root q) q = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [← hx, aeval_algebraMap_apply, coe_aeval_eq_eval] at h2
    have hq0 : q.eval x = 0 :=
      (algebraMap F (AdjoinRoot q)).injective (h2.trans (map_zero _).symm)
    obtain ⟨r, rfl⟩ := hqp
    exact ⟨x, by simp [IsRoot, eval_mul, hq0]⟩
  tfae_finish

 

@[book "prop:aclo-qbar-closed"]
theorem aclo_qbar_closed (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] :
    (∀ x : L, x ∈ algebraicClosure K L ↔ IsAlgebraic K x) ∧
      IsAlgClosed (algebraicClosure K L) ∧ IsAlgClosed (algebraicClosure ℚ ℂ) := by
  refine ⟨fun _ => mem_algebraicClosure_iff, ?_, ?_⟩
  · have h : IsAlgClosure K (algebraicClosure K L) := inferInstance
    exact h.isAlgClosed
  · have h : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := inferInstance
    exact h.isAlgClosed

 

@[book "def:aclo-closure"]
def IsAlgClosureBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] : Prop :=
  Algebra.IsAlgebraic K L ∧ IsAlgClosed L

 

@[book "thm:aclo-existence"]
theorem aclo_existence (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), IsAlgClosureBook K L :=
  ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, inferInstance⟩

 

@[book "thm:aclo-uniqueness"]
theorem aclo_uniqueness {K : Type u} {L : Type v} {C : Type w} [Field K] [Field L] [Field C]
    [Algebra K L] [Algebra.IsAlgebraic K L] [IsAlgClosed C] (σ : K →+* C) :
    (∃ τ : L →+* C, τ.comp (algebraMap K L) = σ) ∧
      (∀ τ : L →+* C, τ.comp (algebraMap K L) = σ → IsAlgClosed L →
        (letI := σ.toAlgebra; Algebra.IsAlgebraic K C) → Function.Bijective τ) ∧
      (∀ (L' : Type w) [Field L'] [Algebra K L'], IsAlgClosed L → IsAlgClosureBook K L' →
        Nonempty (L ≃ₐ[K] L')) := by
  refine ⟨?_, ?_, ?_⟩
  · let := σ.toAlgebra
    refine ⟨(IsAlgClosed.lift (R := K) (S := L) (M := C)).toRingHom, ?_⟩
    ext x
    exact (IsAlgClosed.lift (R := K) (S := L) (M := C)).commutes x
  · intro τ hτ hL hC
    let := σ.toAlgebra
    have hC' : Algebra.IsAlgebraic K C := hC
    let := τ.toAlgebra
    have : IsScalarTower K L C := IsScalarTower.of_algebraMap_eq' hτ.symm
    have : Algebra.IsAlgebraic L C := Algebra.IsAlgebraic.tower_top (K := K) L
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := C)
  · intro L' _ _ hL h'
    have : IsAlgClosure K L := ⟨hL, inferInstance⟩
    have : IsAlgClosure K L' := ⟨h'.2, h'.1⟩
    exact ⟨IsAlgClosure.equiv K L L'⟩

 

@[book "prop:aclo-fpbar"]
theorem aclo_fpbar (p : ℕ) [hp : Fact p.Prime] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    [CharP Ω p] (m : ℕ) (hm : 1 ≤ m) :
    ∃ E : Subfield Ω, (∀ x, x ∈ E ↔ x ^ p ^ m = x) ∧ Nat.card E = p ^ m ∧
      ∀ E' : Subfield Ω, Nat.card E' = p ^ m → E' = E := by
  have hq0 : p ^ m ≠ 0 := (pow_pos hp.out.pos m).ne'
  have hq1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.out.one_lt
  let E : Subfield Ω :=
    { carrier := {x | x ^ p ^ m = x}
      mul_mem' := fun {a b} (ha : a ^ p ^ m = a) (hb : b ^ p ^ m = b) =>
        show (a * b) ^ p ^ m = a * b by rw [mul_pow, ha, hb]
      one_mem' := show (1 : Ω) ^ p ^ m = 1 from one_pow _
      add_mem' := fun {a b} (ha : a ^ p ^ m = a) (hb : b ^ p ^ m = b) =>
        show (a + b) ^ p ^ m = a + b by rw [add_pow_char_pow, ha, hb]
      zero_mem' := show (0 : Ω) ^ p ^ m = 0 from zero_pow hq0
      neg_mem' := fun {a} (ha : a ^ p ^ m = a) =>
        show (-a) ^ p ^ m = -a by rw [neg_eq_zero_sub, sub_pow_char_pow, ha, zero_pow hq0]
      inv_mem' := fun a (ha : a ^ p ^ m = a) =>
        show a⁻¹ ^ p ^ m = a⁻¹ by rw [inv_pow, ha] }
  have hsep : (X ^ p ^ m - X : Ω[X]).Separable :=
    galois_poly_separable p (p ^ m) (dvd_pow_self p (by omega))
  have hset : (E : Set Ω) = (X ^ p ^ m - X : Ω[X]).rootSet Ω := by
    ext x
    rw [mem_rootSet, map_sub, map_pow, aeval_X, sub_eq_zero]
    exact ⟨fun h => ⟨hsep.ne_zero, h⟩, fun h => h.2⟩
  have hdeg : (X ^ p ^ m - X : Ω[X]).natDegree = p ^ m := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hq1),
      natDegree_X_pow]
  have hcard : Nat.card E = p ^ m := by
    rw [show Nat.card E = Nat.card ((X ^ p ^ m - X : Ω[X]).rootSet Ω) by rw [← hset]; rfl,
      Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hdeg]
  refine ⟨E, fun x => Iff.rfl, hcard, fun E' hE' => ?_⟩
  have : Finite E' := Nat.finite_of_card_ne_zero (by rw [hE']; exact hq0)
  have : Finite E := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq0)
  let : Fintype E' := Fintype.ofFinite E'
  have h1 : Fintype.card E' = p ^ m := by rw [← Nat.card_eq_fintype_card, hE']
  have hsub : (E' : Set Ω) ⊆ E := by
    intro x hx
    have h := congrArg ((↑) : E' → Ω) (FiniteField.pow_card (⟨x, hx⟩ : E'))
    rw [h1] at h
    change x ^ p ^ m = x
    simpa using h
  apply SetLike.coe_injective
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_coe_iff.mp ‹Finite E›)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact le_of_eq (hcard.trans hE'.symm)

 

@[book "def:aclo-transcendental"]
def IsTranscendentalNumberBook (z : ℂ) : Prop :=
  ¬IsAlgebraic ℚ z

 

@[book "prop:aclo-countable"]
theorem aclo_countable :
    {z : ℂ | IsAlgebraic ℚ z}.Countable ∧ ¬{x : ℝ | Transcendental ℚ x}.Countable ∧
      {x : ℝ | Transcendental ℚ x}.Nonempty := by
  have hT : ¬{x : ℝ | Transcendental ℚ x}.Countable := by
    intro hT
    apply Cardinal.not_countable_real
    have hU : (Set.univ : Set ℝ) = {x | IsAlgebraic ℚ x} ∪ {x | Transcendental ℚ x} := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, Transcendental, true_iff]
      exact em _
    rw [hU]
    exact (Algebraic.countable ℚ ℝ).union hT
  refine ⟨Algebraic.countable ℚ ℂ, hT, ?_⟩
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact hT (h ▸ Set.countable_empty)

 

@[book "thm:aclo-liouville"]
theorem aclo_liouville (α : ℝ) (hα : IsAlgebraic ℚ α) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q → (p / q : ℝ) ≠ α →
      c / (q : ℝ) ^ (minpoly ℚ α).natDegree ≤ |α - p / q| := by
  set d := (minpoly ℚ α).natDegree with hd
  have hd1 : 0 < d := minpoly.natDegree_pos hα.isIntegral
  by_cases hirr : Irrational α
  · 
    obtain ⟨b, hb0, hb⟩ := IsLocalization.integerNormalization_spec (M := nonZeroDivisors ℤ)
      (p := minpoly ℚ α)
    set f : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ α)
    have hf0 : f ≠ 0 := by
      rw [Ne, IsFractionRing.integerNormalization_eq_zero_iff]
      exact minpoly.ne_zero hα.isIntegral
    have hfa : aeval α f = 0 :=
      IsLocalization.integerNormalization_aeval_eq_zero (M := nonZeroDivisors ℤ) (minpoly ℚ α)
        (minpoly.aeval ℚ α)
    have hfd : f.natDegree = d := by
      have hcoeff : ∀ i, f.coeff i = 0 ↔ (minpoly ℚ α).coeff i = 0 := by
        intro i
        have h := congrArg (fun P => P.coeff i) hb
        simp only [coeff_map, AddMonoidAlgebra.coeff_smul_apply] at h
        have hb0' : b ≠ 0 := nonZeroDivisors.ne_zero hb0
        constructor
        · intro h0
          rw [h0, map_zero, eq_comm, smul_eq_zero] at h
          exact h.resolve_left hb0'
        · intro h0
          rw [h0, smul_zero] at h
          exact (algebraMap ℤ ℚ).injective_int (h.trans (map_zero _).symm)
      apply le_antisymm
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        exact (hcoeff i).mpr (coeff_eq_zero_of_natDegree_lt hi)
      · apply le_natDegree_of_ne_zero
        rw [Ne, hcoeff]
        intro h0
        exact minpoly.ne_zero hα.isIntegral (leadingCoeff_eq_zero.mp h0)
    have hfa' : eval α (map (algebraMap ℤ ℝ) f) = 0 := by
      rwa [aeval_def, eval₂_eq_eval_map] at hfa
    obtain ⟨A, hA, h⟩ := Liouville.exists_pos_real_of_irrational_root hirr hf0 hfa'
    refine ⟨1 / A, by positivity, fun p q hq _ => ?_⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h' := h p (q - 1)
    rw [show ((q - 1 : ℕ) : ℝ) + 1 = q by rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel],
      hfd] at h'
    rw [div_div, div_le_iff₀ (by positivity)]
    have e : (q : ℝ) ^ d * (|α - p / q| * A) = |α - p / q| * (A * (q : ℝ) ^ d) := by ring
    linarith
  · obtain ⟨r, hr⟩ : α ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp hirr
    have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    refine ⟨1 / r.den, div_pos one_pos hden, fun p q hq hne => ?_⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hr' : α = r.num / r.den := by rw [← hr, Rat.cast_def]
    have hN : (r.num * q - p * r.den : ℤ) ≠ 0 := by
      intro h0
      apply hne
      rw [hr', div_eq_div_iff hq'.ne' hden.ne']
      have := sub_eq_zero.mp h0
      exact_mod_cast this.symm
    have h1 : (1 : ℝ) ≤ |((r.num * q - p * r.den : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hN
    have heq : α - p / q = ((r.num * q - p * r.den : ℤ) : ℝ) / (r.den * q) := by
      rw [hr', div_sub_div _ _ hden.ne' hq'.ne']
      push_cast
      ring
    have hqd : (q : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast Nat.le_self_pow hd1.ne' q
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den * q), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul h1 (mul_le_mul_of_nonneg_left hqd hden.le) (by positivity)
      (by positivity)]

 

@[book "def:aclo-liouville"]
def IsLiouvilleBook (x : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p q : ℤ, 2 ≤ q ∧ 0 < |x - p / q| ∧ |x - p / q| < 1 / (q : ℝ) ^ n

 
theorem isLiouvilleBook_iff (x : ℝ) : IsLiouvilleBook x ↔ Liouville x := by
  constructor
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨p, q, hq, h0, h1⟩ := h 1 le_rfl
      refine ⟨p, q, by omega, fun he => by simp [he] at h0, ?_⟩
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
      calc |x - p / q| < 1 / (q : ℝ) ^ 1 := h1
        _ ≤ 1 / (q : ℝ) ^ 0 := by
          rw [pow_one, pow_zero, div_one]
          exact (div_le_one (by linarith)).mpr (by linarith)
    · obtain ⟨p, q, hq, h0, h1⟩ := h n hn
      exact ⟨p, q, by omega, fun he => by simp [he] at h0, h1⟩
  · intro h n _
    obtain ⟨p, q, hq, hne, h1⟩ := h n
    exact ⟨p, q, by omega, abs_pos.mpr (sub_ne_zero.mpr hne), h1⟩

 

@[book "cor:aclo-liouville-transcendental"]
theorem aclo_liouville_transcendental (x : ℝ) (hx : IsLiouvilleBook x) :
    IsTranscendentalNumberBook (x : ℂ) := by
  have h := ((isLiouvilleBook_iff x).mp hx).transcendental
  intro halg
  apply h
  have hR : IsAlgebraic ℚ x :=
    (isAlgebraic_algebraMap_iff (A := ℂ) (algebraMap ℝ ℂ).injective).mp halg
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hR

 

@[book "def:aclo-independent"]
def AlgIndependentBook (K : Type u) {L : Type v} {ι : Type w} [Field K] [Field L] [Algebra K L]
    (t : ι → L) : Prop :=
  ∀ f : MvPolynomial ι K, MvPolynomial.aeval t f = 0 → f = 0

 
theorem algIndependentBook_iff (K : Type u) {L : Type v} {ι : Type w} [Field K] [Field L]
    [Algebra K L] (t : ι → L) : AlgIndependentBook K t ↔ AlgebraicIndependent K t :=
  algebraicIndependent_iff.symm

 

@[book "lem:aclo-adjoin"]
theorem aclo_adjoin {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (S : Set L)
    (hS : AlgebraicIndependent K ((↑) : S → L)) (t : L) (ht : t ∉ S) :
    AlgebraicIndependent K ((↑) : ↥(insert t S) → L) ↔
      Transcendental (IntermediateField.adjoin K S) t := by
  have h := AlgebraicIndepOn.insert_iff (R := K) (x := id) ht
  rw [Set.image_id] at h
  rw [IntermediateField.transcendental_adjoin_iff]
  exact h.trans (and_iff_right hS)

 

@[book "prop:aclo-exchange"]
theorem aclo_exchange {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] (S : Set L)
    (s : L) (hs : s ∈ S) (t : L) (ht : IsAlgebraic (IntermediateField.adjoin K S) t)
    (ht' : Transcendental (IntermediateField.adjoin K (S \ {s})) t) :
    IsAlgebraic (IntermediateField.adjoin K (insert t (S \ {s}))) s := by
  have hS : insert s (S \ {s}) = S := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]
  have key := Matroid.closure_exchange (M := AlgebraicIndependent.matroid K L) (e := t) (f := s)
    (X := S \ {s}) ⟨?_, ?_⟩
  · have h := key.1
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure] at h
    exact IntermediateField.isAlgebraic_adjoin_iff.mpr h
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, hS]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp ht
  · rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure]
    exact fun h => ht' (IntermediateField.isAlgebraic_adjoin_iff.mpr h)

 

@[book "def:aclo-basis"]
def IsTranscendenceBasisBook (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (B : Set L) : Prop :=
  AlgebraicIndependent K ((↑) : B → L) ∧ Algebra.IsAlgebraic (IntermediateField.adjoin K B) L

 
theorem isTranscendenceBasisBook_iff (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    (B : Set L) : IsTranscendenceBasisBook K B ↔ IsTranscendenceBasis K ((↑) : B → L) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, Subtype.range_coe,
    IsTranscendenceBasisBook, IntermediateField.isAlgebraic_adjoin_iff_top]

 

@[book "thm:aclo-degree-invariant"]
theorem aclo_degree_invariant (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] :
    (∀ S T : Set L, S ⊆ T → AlgebraicIndependent K ((↑) : S → L) →
      Algebra.IsAlgebraic (IntermediateField.adjoin K T) L →
        ∃ B, S ⊆ B ∧ B ⊆ T ∧ IsTranscendenceBasisBook K B) ∧
      (∃ B : Set L, IsTranscendenceBasisBook K B) ∧
      ∀ B : Set L, IsTranscendenceBasisBook K B → Cardinal.mk B = Algebra.trdeg K L := by
  refine ⟨fun S T hST hS hT => ?_, ?_, fun B hB => ?_⟩
  · rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hT
    obtain ⟨B, h1, h2, h3⟩ := exists_isTranscendenceBasis_between (R := K) S T hST hS
    exact ⟨B, h1, h2, (isTranscendenceBasisBook_iff K B).mpr h3⟩
  · obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K L
    exact ⟨B, (isTranscendenceBasisBook_iff K B).mpr hB⟩
  · exact ((isTranscendenceBasisBook_iff K B).mp hB).cardinalMk_eq_trdeg

 

@[book "prop:aclo-closed-isomorphic"]
theorem aclo_closed_isomorphic (k : Type u) (L L' : Type v) [Field k] [Field L] [Field L']
    [Algebra k L] [Algebra k L'] [IsAlgClosed L] [IsAlgClosed L']
    (h : Algebra.trdeg k L = Algebra.trdeg k L') : Nonempty (L ≃+* L') := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  obtain ⟨B', hB'⟩ := exists_isTranscendenceBasis k L'
  have hc : Cardinal.mk B = Cardinal.mk B' := by
    rw [hB.cardinalMk_eq_trdeg, hB'.cardinalMk_eq_trdeg, h]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  exact ⟨IsAlgClosed.equivOfTranscendenceBasis (v := ((↑) : B → L)) (w := ((↑) : B' → L')) e
    hB hB'⟩

 

@[book "def:aclo-pure"]
def IsPurelyTranscendentalBook (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] :
    Prop :=
  ∃ B : Set L, AlgebraicIndependent K ((↑) : B → L) ∧ IntermediateField.adjoin K B = ⊤

open scoped algebraAdjoinAdjoin in
 

@[book "lem:aclo-rational-degree"]
theorem aclo_rational_degree {K : Type u} [Field K] (f g : K[X]) (hg : g ≠ 0)
    (hfg : IsCoprime f g) (u : RatFunc K)
    (hu : u = algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g)
    (hK : ¬∃ c : K, u = RatFunc.C c) :
    Transcendental K u ∧
      Module.finrank K⟮u⟯ (RatFunc K) = max f.natDegree g.natDegree ∧
      minpoly K⟮u⟯ (RatFunc.X : RatFunc K) =
        (f.map (algebraMap K K⟮u⟯) - C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)) *
          C (f.map (algebraMap K K⟮u⟯) -
            C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)).leadingCoeff⁻¹ := by
  classical
  have hgcd : GCDMonoid.gcd f g = 1 := by
    have hunit : IsUnit (GCDMonoid.gcd f g) := gcd_isUnit_iff_isRelPrime.mpr hfg.isRelPrime
    rw [← normalize_gcd, normalize_eq_one.mpr hunit]
  have hc0 : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg)
  have hnum : u.num = C g.leadingCoeff⁻¹ * f := by
    rw [hu, RatFunc.num_div, hgcd, EuclideanDomain.div_one, EuclideanDomain.div_one]
  have hden : u.denom = C g.leadingCoeff⁻¹ * g := by
    rw [hu, RatFunc.denom_div f hg, hgcd, EuclideanDomain.div_one]
  refine ⟨u.transcendental_of_ne_C hK, ?_, ?_⟩
  · rw [u.finrank_eq_max_natDegree, hnum, hden, natDegree_C_mul hc0, natDegree_C_mul hc0]
  · set P : K⟮u⟯[X] :=
      f.map (algebraMap K K⟮u⟯) - C (AdjoinSimple.gen K u) * g.map (algebraMap K K⟮u⟯)
    set k : K⟮u⟯ := algebraMap K K⟮u⟯ g.leadingCoeff⁻¹
    have hk : k ≠ 0 := (_root_.map_ne_zero _).mpr hc0
    have hX : u.minpolyX K⟮u⟯ = C k * P := by
      have : algebraMap (Algebra.adjoin K {u}) K⟮u⟯ ⟨u, Algebra.self_mem_adjoin_singleton K u⟩ =
          AdjoinSimple.gen K u := rfl
      simp only [RatFunc.minpolyX, hnum, hden, Polynomial.map_mul, Polynomial.map_C, P, k, this]
      ring
    rw [← minpoly.eq_of_irreducible (u.irreducible_minpolyX hK) u.minpolyX_aeval_X, hX,
      leadingCoeff_mul, leadingCoeff_C, mul_inv, C_mul]
    have hk1 : C k * C k⁻¹ = (1 : K⟮u⟯[X]) := by rw [← C_mul, mul_inv_cancel₀ hk, C_1]
    linear_combination (P * C P.leadingCoeff⁻¹) * hk1

 

@[book "thm:aclo-luroth"]
theorem aclo_luroth {K : Type u} [Field K] (M : IntermediateField K (RatFunc K)) (hM : M ≠ ⊥) :
    ∃ u ∈ M, M = K⟮u⟯ ∧ Transcendental K u := by
  have h : M = K⟮RatFunc.Luroth.generator M⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hmem := mem_adjoin_simple_self K (RatFunc.Luroth.generator M)
  rw [← h] at hmem
  exact ⟨_, hmem, h, RatFunc.Luroth.transcendental_generator hM⟩

 

@[book "prop:aclo-circle"]
theorem aclo_circle {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (h2 : (2 : L) ≠ 0) (x y : L) (hxy : x ^ 2 + y ^ 2 = 1) (hx : Transcendental K x) :
    (1 + (y / (1 + x)) ^ 2 ≠ 0 ∧
      x = (1 - (y / (1 + x)) ^ 2) / (1 + (y / (1 + x)) ^ 2) ∧
      y = 2 * (y / (1 + x)) / (1 + (y / (1 + x)) ^ 2)) ∧
      IntermediateField.adjoin K {x, y} = K⟮y / (1 + x)⟯ ∧ Transcendental K (y / (1 + x)) := by
  have h1x : 1 + x ≠ 0 := by
    intro h
    apply hx
    rw [show x = algebraMap K L (-1) by rw [map_neg, map_one]; linear_combination h]
    exact isAlgebraic_algebraMap _
  set t := y / (1 + x) with ht
  have hty : y = t * (1 + x) := by rw [ht, div_mul_cancel₀ _ h1x]
  have ht2 : t ^ 2 * (1 + x) = 1 - x :=
    mul_right_cancel₀ h1x (by linear_combination hxy - (y + t * (1 + x)) * hty)
  have hden : (1 + t ^ 2) * (1 + x) = 2 := by linear_combination ht2
  have hden0 : 1 + t ^ 2 ≠ 0 := fun h => h2 (by rw [← hden, h, zero_mul])
  have hxt : x = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [eq_div_iff hden0]
    linear_combination ht2
  have hyt : y = 2 * t / (1 + t ^ 2) := by
    rw [eq_div_iff hden0]
    linear_combination (1 + t ^ 2) * hty + t * hden
  have htm := mem_adjoin_simple_self K t
  have hxmem : x ∈ K⟮t⟯ := by
    rw [hxt]
    exact div_mem (sub_mem (one_mem _) (pow_mem htm 2)) (add_mem (one_mem _) (pow_mem htm 2))
  have hymem : y ∈ K⟮t⟯ := by
    rw [hyt]
    have h2m : (2 : L) ∈ K⟮t⟯ := by
      rw [show (2 : L) = 1 + 1 by norm_num]
      exact add_mem (one_mem _) (one_mem _)
    exact div_mem (mul_mem h2m htm) (add_mem (one_mem _) (pow_mem htm 2))
  refine ⟨⟨hden0, hxt, hyt⟩, ?_, ?_⟩
  · apply le_antisymm
    · rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hxmem, hymem⟩
    · rw [adjoin_simple_le_iff]
      have hxm : x ∈ IntermediateField.adjoin K {x, y} :=
        subset_adjoin K _ (Set.mem_insert x {y})
      have hym : y ∈ IntermediateField.adjoin K {x, y} :=
        subset_adjoin K _ (Set.mem_insert_of_mem x rfl)
      exact div_mem hym (add_mem (one_mem _) hxm)
  · intro halg
    apply hx
    have : Algebra.IsAlgebraic K K⟮t⟯ := isAlgebraic_adjoin_simple halg.isIntegral
    have h := Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hxmem⟩ : K⟮t⟯)
    exact (IntermediateField.isAlgebraic_iff (x := (⟨x, hxmem⟩ : K⟮t⟯))).mp h

end Math3.A5
```
-/

/-!
## A5 Galois Theory, Chapter 12: infinite Galois theory

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A5/Ch12InfiniteGalois.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on Galois groups of infinite extensions. It covers:

* the profinite integers, inverse limits and profinite groups;
* the finite Galois pieces of a Galois extension and the Galois group as an inverse limit;
* the extension of embeddings to automorphisms;
* the Krull topology and its open and closed subgroups;
* the fundamental theorem of infinite Galois theory.

Not stated here: the algebraic closure of a finite field built as a union, its Galois group, the
profinite integers as a product of the $\ell$-adic integers, the Galois groups of the cyclotomic
towers, the field of the square roots of the primes and its subgroups of index 2. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Math3.Core

 

universe u v w w'

open IntermediateField
open scoped Pointwise Topology

namespace Math3.A5

 

@[book "def:igal-zhat"]
def ZHatBook : Subring ((n : ℕ+) → ZMod n) where
  carrier := {a | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}
  mul_mem' {a b} ha hb := by
    intro m n h
    change ZMod.castHom h (ZMod m) (a n * b n) = a m * b m
    rw [map_mul, ha m n h, hb m n h]
  one_mem' := by
    intro m n h
    exact map_one _
  add_mem' {a b} ha hb := by
    intro m n h
    change ZMod.castHom h (ZMod m) (a n + b n) = a m + b m
    rw [map_add, ha m n h, hb m n h]
  zero_mem' := by
    intro m n h
    exact map_zero _
  neg_mem' {a} ha := by
    intro m n h
    change ZMod.castHom h (ZMod m) (-a n) = -a m
    rw [map_neg, ha m n h]

 

@[book "def:igal-inverse-limit"]
def inverseLimitBook {I : Type w} [Preorder I] (G : I → Type w') [∀ i, Group (G i)]
    (π : ∀ i j : I, i ≤ j → G j →* G i) : Subgroup ((i : I) → G i) where
  carrier := {g | ∀ (i j : I) (h : i ≤ j), π i j h (g j) = g i}
  mul_mem' {a b} ha hb := by
    intro i j h
    change π i j h (a j * b j) = a i * b i
    rw [map_mul, ha i j h, hb i j h]
  one_mem' := by
    intro i j h
    exact map_one _
  inv_mem' {a} ha := by
    intro i j h
    change π i j h (a j)⁻¹ = (a i)⁻¹
    rw [map_inv, ha i j h]

 

@[book "def:igal-profinite-group"]
def IsProfiniteGroupBook (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (I : Type u) (_ : Preorder I) (_ : IsDirected I (· ≤ ·)) (H : I → Type u)
    (_ : ∀ i, Group (H i)) (_ : ∀ i, Finite (H i)) (_ : ∀ i, TopologicalSpace (H i))
    (_ : ∀ i, DiscreteTopology (H i)) (π : ∀ i j : I, i ≤ j → H j →* H i),
    (∀ (i : I) (h : i ≤ i), π i i h = MonoidHom.id (H i)) ∧
    (∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k),
      (π i j hij).comp (π j k hjk) = π i k (hij.trans hjk)) ∧
    Nonempty (G ≃ₜ* inverseLimitBook H π)

 

@[book "prop:igal-finite-pieces"]
theorem igal_finite_pieces (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ α : L, ∃ E : FiniteGaloisIntermediateField K L, α ∈ E.toIntermediateField) ∧
      (∀ E E' : IntermediateField K L, FiniteDimensional K E → IsGalois K E →
        FiniteDimensional K E' → IsGalois K E' →
          FiniteDimensional K ↥(E ⊔ E') ∧ IsGalois K ↥(E ⊔ E')) ∧
      ∀ (σ : Gal(L/K)) (E : IntermediateField K L), IsGalois K E →
        E.map (σ : L →ₐ[K] L) = E := by
  refine ⟨fun α => ⟨FiniteGaloisIntermediateField.adjoin K {α},
    FiniteGaloisIntermediateField.subset_adjoin K {α} (Set.mem_singleton α)⟩,
    fun E E' _ _ _ _ => ⟨inferInstance, inferInstance⟩, fun σ E _ => ?_⟩
  exact IntermediateField.normal_iff_forall_map_eq'.mp inferInstance σ

 

noncomputable def galRestrictBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (E E' : FiniteGaloisIntermediateField K L) (h : E ≤ E') : Gal(E'/K) →* Gal(E/K) :=
  letI : Algebra E E' := RingHom.toAlgebra (Subsemiring.inclusion h)
  haveI : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq (congrFun rfl)
  AlgEquiv.restrictNormalHom E

 

@[book "thm:igal-galois-limit"]
theorem igal_galois_limit (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    ∃ e : Gal(L/K) ≃* inverseLimitBook (fun E : FiniteGaloisIntermediateField K L => Gal(E/K))
      galRestrictBook, ∀ (σ : Gal(L/K)) (E : FiniteGaloisIntermediateField K L),
        (e σ).1 E = AlgEquiv.restrictNormalHom E σ :=
  ⟨(InfiniteGalois.mulEquivToLimit K L).trans
    { toFun := fun x => ⟨fun E => x.val (Opposite.op E),
        fun _ _ h => x.prop (CategoryTheory.homOfLE h).op⟩
      invFun := fun y => ⟨fun E => y.1 E.unop,
        fun {_ _} f => y.2 _ _ (CategoryTheory.leOfHom f.unop)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }, fun _ _ => rfl⟩

 

@[book "prop:igal-extend"]
theorem igal_extend {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) (ρ : F →ₐ[K] L) : ∃ σ : Gal(L/K), ∀ x : F, σ x = ρ x := by
  refine ⟨AlgEquiv.ofBijective (ρ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _),
    fun x => ?_⟩
  have h := ρ.liftNormal_commutes L x
  rw [IntermediateField.algebraMap_apply, Algebra.algebraMap_self_apply] at h
  exact h

 

@[book "def:igal-krull"]
def IsKrullOpenBook {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (U : Set Gal(L/K)) : Prop :=
  ∀ σ ∈ U, ∃ E : FiniteGaloisIntermediateField K L, σ • (E.fixingSubgroup : Set Gal(L/K)) ⊆ U

 
theorem krull_nhds_basis {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) :
    (𝓝 σ).HasBasis (fun _ : FiniteGaloisIntermediateField K L => True)
      (fun E => σ • (E.fixingSubgroup : Set Gal(L/K))) := by
  have h1 : (𝓝 (1 : Gal(L/K))).HasBasis (fun _ : FiniteGaloisIntermediateField K L => True)
      (fun E => (E.fixingSubgroup : Set Gal(L/K))) :=
    ⟨fun t => by simp [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois]⟩
  rw [← map_mul_left_nhds_one σ]
  exact h1.map (σ * ·)

 

theorem isKrullOpenBook_iff {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ U : Set Gal(L/K), IsKrullOpenBook U ↔ IsOpen U) ∧
      ∀ A : Set Gal(L/K), closure A = {σ | ∀ E : FiniteGaloisIntermediateField K L,
        (σ • (E.fixingSubgroup : Set Gal(L/K)) ∩ A).Nonempty} := by
  refine ⟨fun U => ?_, fun A => ?_⟩
  · unfold IsKrullOpenBook
    rw [isOpen_iff_mem_nhds]
    refine forall₂_congr fun σ _ => ?_
    rw [(krull_nhds_basis σ).mem_iff]
    simp only [true_and]
  · ext σ
    rw [mem_closure_iff_nhds_basis' (krull_nhds_basis σ)]
    exact ⟨fun h E => h E trivial, fun h E _ => h E⟩

 

@[book "prop:igal-closed-open"]
theorem igal_closed_open {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (H : Subgroup Gal(L/K)) :
    ((H.topologicalClosure : Set Gal(L/K)) = closure H ∧ H ≤ H.topologicalClosure ∧
      H.topologicalClosure.topologicalClosure = H.topologicalClosure ∧
      ∀ H' : Subgroup Gal(L/K), H ≤ H' → H.topologicalClosure ≤ H'.topologicalClosure) ∧
      (∀ F : IntermediateField K L, IsClosed (F.fixingSubgroup : Set Gal(L/K))) ∧
      (IsOpen (H : Set Gal(L/K)) ↔ ∃ E : FiniteGaloisIntermediateField K L, E.fixingSubgroup ≤ H) ∧
      (IsOpen (H : Set Gal(L/K)) → IsClosed (H : Set Gal(L/K)) ∧ H.FiniteIndex) ∧
      (IsClosed (H : Set Gal(L/K)) → H.FiniteIndex → IsOpen (H : Set Gal(L/K))) := by
  have hopen : IsOpen (H : Set Gal(L/K)) ↔
      ∃ E : FiniteGaloisIntermediateField K L, E.fixingSubgroup ≤ H := by
    constructor
    · intro h
      exact (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
        (h.mem_nhds H.one_mem)
    · rintro ⟨E, hE⟩
      exact Subgroup.isOpen_of_mem_nhds H
        ((InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mpr ⟨E, hE⟩)
  refine ⟨⟨Subgroup.topologicalClosure_coe, H.le_topologicalClosure,
    le_antisymm (H.topologicalClosure.topologicalClosure_minimal le_rfl
      H.isClosed_topologicalClosure) H.topologicalClosure.le_topologicalClosure,
    fun H' h => Subgroup.topologicalClosure_mono h⟩,
    fun F => InfiniteGalois.fixingSubgroup_isClosed F, hopen, fun h => ⟨H.isClosed_of_isOpen h, ?_⟩,
    fun h _ => H.isOpen_of_isClosed_of_finiteIndex h⟩
  obtain ⟨E, hE⟩ := hopen.mp h
  have hfin : E.fixingSubgroup.FiniteIndex := by
    constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  exact Subgroup.finiteIndex_of_le hE

 

@[book "thm:igal-fundamental"]
theorem igal_fundamental {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] :
    (∀ H : Subgroup Gal(L/K), (fixedField H).fixingSubgroup = H.topologicalClosure) ∧
      (∀ F : IntermediateField K L, fixedField F.fixingSubgroup = F) ∧
      (∀ H : Subgroup Gal(L/K), IsClosed (H : Set Gal(L/K)) → (fixedField H).fixingSubgroup = H) ∧
      (∀ F F' : IntermediateField K L, F ≤ F' ↔ F'.fixingSubgroup ≤ F.fixingSubgroup) ∧
      (∀ F : IntermediateField K L,
        FiniteDimensional K F ↔ IsOpen (F.fixingSubgroup : Set Gal(L/K))) ∧
      (∀ F : IntermediateField K L, FiniteDimensional K F →
        F.fixingSubgroup.index = Module.finrank K F) ∧
      (∀ F : IntermediateField K L, IsGalois K F ↔ F.fixingSubgroup.Normal) ∧
      ∀ (F : IntermediateField K L) [F.fixingSubgroup.Normal],
        Nonempty (Gal(L/K) ⧸ F.fixingSubgroup ≃* Gal(F/K)) := by
  refine ⟨fun H => ?_, fun F => InfiniteGalois.fixedField_fixingSubgroup F,
    fun H hH => InfiniteGalois.fixingSubgroup_fixedField ⟨H, hH⟩, fun F F' => ?_,
    fun F => (InfiniteGalois.isOpen_iff_finite F).symm,
    fun F _ => (IntermediateField.finrank_eq_fixingSubgroup_index L F).symm,
    fun F => (InfiniteGalois.normal_iff_isGalois F).symm, fun F hF => ?_⟩
  · let C : ClosedSubgroup Gal(L/K) := ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
    have hC : (fixedField C.1).fixingSubgroup = C.1 := InfiniteGalois.fixingSubgroup_fixedField C
    have hH : H ≤ (fixedField H).fixingSubgroup :=
      (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mp le_rfl
    apply le_antisymm
    · calc (fixedField H).fixingSubgroup ≤ (fixedField C.1).fixingSubgroup := by
            apply IntermediateField.fixingSubgroup_antitone
            apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup H _).mpr
            rw [hC]
            exact H.le_topologicalClosure
        _ = H.topologicalClosure := hC
    · exact H.topologicalClosure_minimal hH (InfiniteGalois.fixingSubgroup_isClosed _)
  · constructor
    · exact fun h => IntermediateField.fixingSubgroup_antitone h
    · intro h
      rw [← InfiniteGalois.fixedField_fixingSubgroup F']
      exact (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr h
  · have : IsGalois K F := (InfiniteGalois.normal_iff_isGalois F).mp hF
    exact ⟨(QuotientGroup.quotientMulEquivOfEq
      (IntermediateField.restrictNormalHom_ker F).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective L))⟩

end Math3.A5
```
-/
