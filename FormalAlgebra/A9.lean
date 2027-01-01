import Math3.A9

/-!
# Lie algebras — formal edition

A Lie algebra records an infinitesimal form of symmetry through a bracket. The examples lead from concrete matrix brackets to structural questions about representations.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A9 Chapter 1: Lie algebras

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch01LieAlgebras.lean) · 20 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 1 of A9 Lie Algebras. A Lie algebra over `k` is Mathlib's pair of
classes `LieRing L` and `LieAlgebra k L`, and the bracket is `⁅x, y⁆`. Subalgebras, ideals,
homomorphisms, derivations and modules are Mathlib's `LieSubalgebra`, `LieIdeal`, `LieHom`,
`LieDerivation` and `LieModule`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

 

namespace Math3.A9

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

 

 

@[book "def:lalg-lie-algebra"]
abbrev LalgLieAlgebra (k : Type u) [Field k] (L : Type v) [LieRing L] : Type (max u v) :=
  LieAlgebra k L

 
theorem lalg_lie_algebra_axioms (x y z : L) :
    ⁅x, x⁆ = 0 ∧ ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 :=
  ⟨lie_self x, lie_jacobi x y z⟩

 

@[book "def:lalg-abelian"]
abbrev LalgAbelian (L : Type v) [LieRing L] : Prop := IsLieAbelian L

 

@[book "def:lalg-structure-constants"]
noncomputable def lalgStructureConstants {ι : Type w} (x : Module.Basis ι k L) (i j l : ι) : k :=
  x.repr ⁅x i, x j⁆ l

 
theorem lalg_structure_constants_sum {ι : Type w} [Fintype ι] (x : Module.Basis ι k L) (i j : ι) :
    ⁅x i, x j⁆ = ∑ l, lalgStructureConstants x i j l • x l :=
  (x.sum_repr ⁅x i, x j⁆).symm

 

@[book "prop:lalg-associative"]
theorem lalg_associative {A : Type v} [Ring A] [Algebra k A] :
    (∀ a b : A, ⁅a, b⁆ = a * b - b * a) ∧ (IsLieAbelian A ↔ ∀ a b : A, a * b = b * a) := by
  refine ⟨fun a b => Ring.lie_def a b, ?_⟩
  rw [← isMulCommutative_iff_isLieAbelian, isMulCommutative_iff]

 

 
abbrev LalgGl (k : Type u) [Field k] (V : Type w) [AddCommGroup V] [Module k V] : Type w :=
  Module.End k V

 
abbrev lalgSl (n : Type w) [DecidableEq n] [Fintype n] (k : Type u) [Field k] :
    LieSubalgebra k (Matrix n n k) :=
  LieAlgebra.SpecialLinear.sl n k

 

@[book "def:lalg-classical"]
abbrev lalgClassical {V : Type w} [AddCommGroup V] [Module k V] (β : LinearMap.BilinForm k V) :
    LieSubalgebra k (Module.End k V) :=
  skewAdjointLieSubalgebra β

 
theorem lalg_classical_mem {V : Type w} [AddCommGroup V] [Module k V]
    (β : LinearMap.BilinForm k V) (x : Module.End k V) :
    x ∈ lalgClassical β ↔ ∀ v w, β (x v) w + β v (x w) = 0 := by
  change (∀ v w, β (x v) w = (-β) v (x w)) ↔ _
  simp only [LinearMap.neg_apply, eq_neg_iff_add_eq_zero]

 

theorem lalg_classical_dimensions (n : ℕ) :
    Module.finrank k (Matrix (Fin n) (Fin n) k) = n ^ 2 := by
  simp [Module.finrank_matrix, sq]

 

theorem lalg_so3_cross {R : Type u} [CommRing R] (v w : Fin 3 → R) :
    crossProduct (crossProduct v w) = ⁅crossProduct v, crossProduct w⁆ := by
  refine LinearMap.ext fun u => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    eq_sub_iff_add_eq, ← leibniz_cross]

 

 

@[book "def:lalg-subalgebra"]
abbrev LalgSubalgebra (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    Type v :=
  LieSubalgebra k L

 

@[book "def:lalg-ideal"]
abbrev LalgIdeal (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Type v :=
  LieIdeal k L

 

@[book "def:lalg-quotient"]
abbrev LalgQuotient (I : LieIdeal k L) : Type v := L ⧸ I

 
theorem lalg_quotient_bracket (I : LieIdeal k L) (x y : L) :
    (LieSubmodule.Quotient.mk ⁅x, y⁆ : LalgQuotient I) =
      ⁅(LieSubmodule.Quotient.mk x : L ⧸ I), LieSubmodule.Quotient.mk y⁆ :=
  LieSubmodule.Quotient.mk_bracket I x y

 

@[book "def:lalg-center"]
abbrev lalgCenter (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  LieAlgebra.center k L

 
theorem lalg_mem_center (z : L) : z ∈ lalgCenter k L ↔ ∀ x : L, ⁅x, z⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule k L L z

 

@[book "def:lalg-derived-algebra"]
abbrev lalgDerivedAlgebra (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆

 

@[book "def:lalg-simple"]
abbrev LalgSimple (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Prop :=
  LieAlgebra.IsSimple k L

 

 

@[book "def:lalg-homomorphism"]
abbrev LalgHom (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (L' : Type w) [LieRing L'] [LieAlgebra k L'] : Type (max v w) :=
  L →ₗ⁅k⁆ L'

 

theorem lalg_isomorphism {L' : Type w} [LieRing L'] [LieAlgebra k L'] (φ : L →ₗ⁅k⁆ L') :
    Nonempty ((L ⧸ φ.ker) ≃ₗ⁅k⁆ φ.range) :=
  ⟨φ.quotKerEquivRange⟩

 

 

@[book "def:lalg-derivation"]
abbrev LalgDerivation (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    Type v :=
  LieDerivation k L L

 

@[book "prop:lalg-der-subalgebra"]
theorem lalg_der_subalgebra :
    Function.Injective (LieDerivation.toLinearMapLieHom k L) ∧
      ∀ D₁ D₂ : LieDerivation k L L,
        LieDerivation.toLinearMapLieHom k L ⁅D₁, D₂⁆ =
          ⁅LieDerivation.toLinearMapLieHom k L D₁, LieDerivation.toLinearMapLieHom k L D₂⁆ :=
  ⟨LieDerivation.toLinearMapLieHom_injective k L, fun D₁ D₂ => LieHom.map_lie _ D₁ D₂⟩

 

@[book "def:lalg-inner-derivation"]
def LalgInnerDerivation (D : LieDerivation k L L) : Prop :=
  ∃ x : L, LieDerivation.ad k L x = D

 

 
@[book "def:lalg-representation"]
abbrev LalgRepresentation (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] : Type (max v w) :=
  L →ₗ⁅k⁆ Module.End k V

 

@[book "prop:lalg-adjoint"]
theorem lalg_adjoint : (LieAlgebra.ad k L).ker = lalgCenter k L :=
  LieAlgebra.self_module_ker_eq_center k L

 

@[book "def:lalg-module"]
abbrev LalgModule (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] : Prop :=
  LieModule k L V

 
theorem lalg_module_bracket {V : Type w} [AddCommGroup V] [LieRingModule L V] (x y : L) (v : V) :
    ⁅⁅x, y⁆, v⁆ = ⁅x, ⁅y, v⁆⁆ - ⁅y, ⁅x, v⁆⁆ :=
  lie_lie x y v

 

@[book "def:lalg-irreducible"]
abbrev LalgIrreducible (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] : Prop :=
  LieModule.IsIrreducible k L V

 

@[book "prop:lalg-new-modules"]
theorem lalg_new_modules {V : Type w} {W : Type w} [AddCommGroup V] [Module k V]
    [LieRingModule L V] [LieModule k L V] [AddCommGroup W] [Module k W] [LieRingModule L W]
    [LieModule k L W] (U : LieSubmodule k L V) :
    (LieModule k L U ∧ (∀ (x : L) (u : U), (⁅x, u⁆ : U) = ⁅x, (u : V)⁆) ∧
      LieModule k L (V ⧸ U) ∧ ∀ (x : L) (v : V),
        ⁅x, (LieSubmodule.Quotient.mk v : V ⧸ U)⁆ = LieSubmodule.Quotient.mk ⁅x, v⁆) ∧
    (∃ _ : LieRingModule L (V × W), LieModule k L (V × W) ∧
      ∀ (x : L) (v : V) (w' : W), ⁅x, (v, w')⁆ = (⁅x, v⁆, ⁅x, w'⁆)) ∧
    (LieModule k L (V →ₗ[k] k) ∧
      ∀ (x : L) (φ : V →ₗ[k] k) (v : V), ⁅x, φ⁆ v = -φ ⁅x, v⁆) ∧
    LieModule k L (TensorProduct k V W) ∧
      ∀ (x : L) (v : V) (w' : W), ⁅x, v ⊗ₜ[k] w'⁆ = ⁅x, v⁆ ⊗ₜ w' + v ⊗ₜ ⁅x, w'⁆ := by
  refine ⟨⟨inferInstance, fun _ _ => rfl, inferInstance, fun _ _ => rfl⟩, ?_,
    ⟨inferInstance, fun _ _ _ => rfl⟩, inferInstance,
    fun x v w' => TensorProduct.LieModule.lie_tmul_right x v w'⟩
  let m : LieRingModule L (V × W) :=
    { bracket := fun x p => (⁅x, p.1⁆, ⁅x, p.2⁆)
      add_lie := fun x y p => Prod.ext (add_lie x y p.1) (add_lie x y p.2)
      lie_add := fun x p q => Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
      leibniz_lie := fun x y p => Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2) }
  exact ⟨m, ⟨fun t x p => Prod.ext (smul_lie t x p.1) (smul_lie t x p.2),
    fun t x p => Prod.ext (lie_smul t x p.1) (lie_smul t x p.2)⟩, fun _ _ _ => rfl⟩

end Math3.A9
```
-/

/-!
## A9 Chapter 2: Representations of sl2

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch02Sl2Representations.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 2 of A9 Lie Algebras. A module over `sl₂` is a Lie module `M` over a
Lie algebra `L` with an `sl₂` triple `h`, `e`, `f` in `L`, Mathlib's `IsSl2Triple h e f`. The
action of `x` on `v` is the bracket `⁅x, v⁆`, and the operator of `x` on `M` is
`LieModule.toEnd K L M x`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.Weights.Basic
import Math3.Core

 

namespace Math3.A9

open LieModule Module

universe u v w

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
  {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f : L}

 

@[book "def:sltw-triple"]
abbrev SltwTriple (h e f : L) : Prop := IsSl2Triple h e f

 

@[book "def:sltw-weight"]
abbrev sltwWeightSpace (K : Type u) [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]
    (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (h : L)
    (lam : K) : Submodule K M :=
  End.eigenspace (toEnd K L M h) lam

 
theorem sltw_mem_weightSpace (lam : K) (v : M) :
    v ∈ sltwWeightSpace K M h lam ↔ ⁅h, v⁆ = lam • v := by
  rw [sltwWeightSpace, End.mem_eigenspace_iff, toEnd_apply_apply]

 

@[book "prop:sltw-raise-lower"]
theorem sltw_raise_lower (t : IsSl2Triple h e f) (lam : K) {v : M}
    (hv : v ∈ sltwWeightSpace K M h lam) :
    ⁅e, v⁆ ∈ sltwWeightSpace K M h (lam + 2) ∧ ⁅f, v⁆ ∈ sltwWeightSpace K M h (lam - 2) := by
  rw [sltw_mem_weightSpace] at hv
  constructor
  · rw [sltw_mem_weightSpace, leibniz_lie, t.lie_h_e_smul K, smul_lie, hv, lie_smul]
    module
  · rw [sltw_mem_weightSpace, leibniz_lie, t.lie_lie_smul_f K, neg_lie, smul_lie, hv, lie_smul]
    module

 

@[book "def:sltw-primitive"]
abbrev SltwPrimitive (t : IsSl2Triple h e f) (v : M) (μ : K) : Prop :=
  t.HasPrimitiveVectorWith v μ

 

@[book "prop:sltw-primitive-exists"]
theorem sltw_primitive_exists [CharZero K] [IsAlgClosed K] [Nontrivial M] [FiniteDimensional K M]
    (t : IsSl2Triple h e f) : ∃ (μ : K) (v : M), SltwPrimitive t v μ := by
  obtain ⟨μ, v, -, hv⟩ := t.exists_hasPrimitiveVectorWith (R := K) (M := M)
  exact ⟨μ, v, hv⟩

 

theorem sltw_commutation {t : IsSl2Triple h e f} {v : M} {μ : K}
    (P : t.HasPrimitiveVectorWith v μ) (n : ℕ) :
    ⁅h, (toEnd K L M f ^ n) v⁆ = (μ - 2 * n) • (toEnd K L M f ^ n) v ∧
      ⁅e, (toEnd K L M f ^ (n + 1)) v⁆ = ((n + 1) * (μ - n)) • (toEnd K L M f ^ n) v :=
  ⟨P.lie_h_pow_toEnd_f n, P.lie_e_pow_succ_toEnd_f n⟩

 

theorem sltw_classification [CharZero K] [FiniteDimensional K M] {t : IsSl2Triple h e f} {v : M}
    {μ : K} (P : t.HasPrimitiveVectorWith v μ) :
    ∃ m : ℕ, μ = m ∧ (∀ i ≤ m, (toEnd K L M f ^ i) v ≠ 0) ∧ (toEnd K L M f ^ (m + 1)) v = 0 := by
  obtain ⟨m, hm⟩ := P.exists_nat
  exact ⟨m, hm, fun i hi => P.pow_toEnd_f_ne_zero_of_eq_nat hm hi,
    P.pow_toEnd_f_eq_zero_of_eq_nat hm⟩

 
@[book "def:sltw-weight-diagram"]
noncomputable def sltwWeightDiagram (K : Type u) [Field K] {L : Type v} [LieRing L]
    [LieAlgebra K L] (M : Type w) [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (h : L) (lam : ℤ) : ℕ :=
  finrank K (sltwWeightSpace K M h (lam : K))

end Math3.A9
```
-/

/-!
## A9 Chapter 3: Nilpotent and solvable Lie algebras

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch03NilpotentSolvable.lean) · 16 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 3 of A9 Lie Algebras. The derived series is Mathlib's
`LieAlgebra.derivedSeries`, the lower central series is `LieModule.lowerCentralSeries`, the
radical is `LieAlgebra.radical`, and solvable and nilpotent algebras are the classes
`LieAlgebra.IsSolvable` and `LieRing.IsNilpotent`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Semisimple.Basic
import Math3.Core

 

namespace Math3.A9

open LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

 

 

@[book "def:nsol-derived-series"]
abbrev nsolDerivedSeries (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (i : ℕ) : LieIdeal k L :=
  derivedSeries k L i

 

@[book "def:nsol-solvable"]
abbrev NsolSolvable (L : Type v) [LieRing L] : Prop := IsSolvable L

 
theorem nsol_solvable_iff : NsolSolvable L ↔ ∃ n, nsolDerivedSeries k L n = ⊥ :=
  isSolvable_iff k L

 

@[book "prop:nsol-solvable-closed"]
theorem nsol_solvable_closed {L' : Type w} [LieRing L'] [LieAlgebra k L'] :
    (IsSolvable L → ∀ K : LieSubalgebra k L, IsSolvable K) ∧
      (IsSolvable L → ∀ φ : L →ₗ⁅k⁆ L', IsSolvable φ.range) ∧
      (IsSolvable L → ∀ I : LieIdeal k L, IsSolvable (L ⧸ I)) ∧
      (∀ I : LieIdeal k L, IsSolvable I → IsSolvable (L ⧸ I) → IsSolvable L) ∧
      (∀ I J : LieIdeal k L, IsSolvable I → IsSolvable J → IsSolvable ↥(I + J)) :=
  ⟨fun _ K => Function.Injective.lieAlgebra_isSolvable (f := K.incl) Subtype.val_injective,
    fun _ _ => inferInstance,
    fun _ I => I.surjective_mkQ.lieAlgebra_isSolvable,
    fun I h₁ h₂ => isSolvable_of_isSolvable_ideal_quotient I h₁ h₂,
    fun _ _ _ _ => inferInstance⟩

 

@[book "prop:nsol-radical"]
theorem nsol_radical [FiniteDimensional k L] :
    IsSolvable (radical k L) ∧ ∀ I : LieIdeal k L, IsSolvable I ↔ I ≤ radical k L :=
  ⟨inferInstance, LieIdeal.solvable_iff_le_radical k L⟩

 

@[book "def:nsol-radical"]
abbrev nsolRadical (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  radical k L

 

 

@[book "def:nsol-lower-central"]
abbrev nsolLowerCentral (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (i : ℕ) : LieIdeal k L :=
  lowerCentralSeries k L L i

 

@[book "def:nsol-nilpotent"]
abbrev NsolNilpotent (L : Type v) [LieRing L] : Prop := LieRing.IsNilpotent L

 

@[book "prop:nsol-nilpotent-solvable"]
theorem nsol_nilpotent_solvable :
    (∀ i, nsolDerivedSeries k L i ≤ nsolLowerCentral k L i) ∧ (NsolNilpotent L → IsSolvable L) :=
  ⟨derivedSeries_le_lowerCentralSeries k L, fun _ => inferInstance⟩

 

@[book "prop:nsol-center"]
theorem nsol_center :
    (Nontrivial L → NsolNilpotent L → Nontrivial (center k L)) ∧
      (NsolNilpotent (L ⧸ center k L) → NsolNilpotent L) :=
  ⟨fun _ _ => non_trivial_center_of_isNilpotent, nilpotent_of_nilpotent_quotient le_rfl⟩

 
@[book "def:nsol-ad-nilpotent"]
def NsolAdNilpotent (k : Type u) [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] (x : L) :
    Prop :=
  IsNilpotent (ad k L x)

 

@[book "lem:nsol-ad-of-nilpotent"]
theorem nsol_ad_of_nilpotent {V : Type w} [AddCommGroup V] [Module k V] {x : Module.End k V}
    {n : ℕ} (hx : x ^ n = 0) :
    ad k (Module.End k V) x ^ (2 * n - 1) = 0 ∧ NsolAdNilpotent k x ∧
      ∀ (K : LieSubalgebra k (Module.End k V)) (hK : x ∈ K),
        NsolAdNilpotent k (⟨x, hK⟩ : K) := by
  have h : ad k (Module.End k V) x ^ (2 * n - 1) = 0 := by
    rw [ad_eq_lmul_left_sub_lmul_right, Pi.sub_apply, sub_eq_add_neg]
    have hc : Commute (LinearMap.mulLeft k x) (LinearMap.mulRight k x) :=
      LinearMap.commute_mulLeft_right x x
    refine hc.neg_right.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (m := n) (n := n)
      ?_ ?_ (by omega)
    · rw [LinearMap.pow_mulLeft, hx, LinearMap.mulLeft_zero_eq_zero]
    · rw [neg_pow, LinearMap.pow_mulRight, hx, LinearMap.mulRight_zero_eq_zero, mul_zero]
  have hn : NsolAdNilpotent k x := ⟨_, h⟩
  exact ⟨h, hn, fun K hK => LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad K hn⟩

 

@[book "thm:nsol-engel-common"]
theorem nsol_engel_common {V : Type w} [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] [FiniteDimensional k L] [FiniteDimensional k V] [Nontrivial V]
    (hL : ∀ x : L, IsNilpotent (toEnd k L V x)) : ∃ v : V, v ≠ 0 ∧ ∀ x : L, ⁅x, v⁆ = 0 := by
  have : LieModule.IsNilpotent L V := (LieModule.isNilpotent_iff_forall (R := k)).mpr hL
  have := nontrivial_max_triv_of_isNilpotent k L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : maxTrivSubmodule k L V)
  exact ⟨v, fun h => hv0 (by simp [h]), (mem_maxTrivSubmodule k L V v).mp hv⟩

 

@[book "thm:nsol-engel"]
theorem nsol_engel [FiniteDimensional k L] : NsolNilpotent L ↔ ∀ x : L, NsolAdNilpotent k x :=
  LieAlgebra.isNilpotent_iff_forall (R := k)

 

@[book "thm:nsol-lie"]
theorem nsol_lie [CharZero k] [IsAlgClosed k] [IsSolvable L] {V : Type w} [AddCommGroup V]
    [Module k V] [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V] [Nontrivial V] :
    ∃ (lam : Module.Dual k L) (v : V), v ≠ 0 ∧ ∀ x : L, ⁅x, v⁆ = lam x • v := by
  obtain ⟨lam, hlam⟩ := exists_nontrivial_weightSpace_of_isSolvable k L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace V lam)
  exact ⟨lam, v, fun h => hv0 (by simp [h]), (mem_weightSpace lam v).mp hv⟩

 

 

@[book "def:nsol-semisimple"]
def NsolSemisimple (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Prop :=
  Nontrivial L ∧ HasTrivialRadical k L

 

@[book "prop:nsol-no-abelian"]
theorem nsol_no_abelian [Nontrivial L] :
    NsolSemisimple k L ↔ ∀ I : LieIdeal k L, IsLieAbelian I → I = ⊥ := by
  rw [NsolSemisimple, ← hasTrivialRadical_iff_no_abelian_ideals]
  exact and_iff_right ‹_›

end Math3.A9
```
-/

/-!
## A9 Chapter 4: The Killing form and Cartan's criteria

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch04KillingForm.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 4 of A9 Lie Algebras. The trace form of a module `M` is Mathlib's
`LieModule.traceForm k L M`, and the Killing form is `killingForm k L`. The radical of the Killing
form is the ideal `LieIdeal.killingCompl k L ⊤`, and Mathlib's class `LieAlgebra.IsKilling k L`
says that this ideal is `0`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Algebra.Lie.Killing
import Math3.A9.Ch03NilpotentSolvable

 

namespace Math3.A9

open LieAlgebra LieModule

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

 

 

@[book "def:kill-trace-form"]
noncomputable abbrev killTraceForm (k : Type u) [Field k] (L : Type v) [LieRing L]
    [LieAlgebra k L] (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule L M]
    [LieModule k L M] : LinearMap.BilinForm k L :=
  traceForm k L M

 

@[book "def:kill-killing-form"]
noncomputable abbrev killKillingForm (k : Type u) [Field k] (L : Type v) [LieRing L]
    [LieAlgebra k L] : LinearMap.BilinForm k L :=
  killingForm k L

 
@[book "def:kill-invariant"]
def KillInvariant (β : LinearMap.BilinForm k L) : Prop :=
  ∀ x y z : L, β ⁅x, y⁆ z = β x ⁅y, z⁆

 

@[book "prop:kill-invariant"]
theorem kill_invariant (M : Type w) [AddCommGroup M] [Module k M] [LieRingModule L M]
    [LieModule k L M] :
    LinearMap.IsSymm (killTraceForm k L M) ∧ KillInvariant (killTraceForm k L M) :=
  ⟨traceForm_isSymm k L M, traceForm_apply_lie_apply k L M⟩

 

@[book "prop:kill-perp-ideal"]
theorem kill_perp_ideal {β : LinearMap.BilinForm k L} (hβ : KillInvariant β) (I : LieIdeal k L)
    {x : L} (hx : ∀ y ∈ I, β y x = 0) (z : L) : ∀ y ∈ I, β y ⁅z, x⁆ = 0 := by
  intro y hy
  rw [← hβ]
  refine hx _ ?_
  rw [← lie_skew]
  exact neg_mem (I.lie_mem hy)

 

@[book "prop:kill-ideal-restriction"]
theorem kill_ideal_restriction [FiniteDimensional k L] (I : LieIdeal k L) (x y : I) :
    killingForm k I x y = killingForm k L x y := by
  rw [LieIdeal.killingForm_eq]
  rfl

 

 

@[book "cor:kill-solvable-killing"]
theorem kill_solvable_killing [CharZero k] [FiniteDimensional k L]
    (h : ∀ x, ∀ y ∈ derivedSeries k L 1, killingForm k L x y = 0) : IsSolvable L :=
  isSolvable_of_killingForm_apply_lie_eq_zero h

 

@[book "cor:kill-solvable-killing"]
theorem kill_solvable_killing_zero [CharZero k] [FiniteDimensional k L]
    (h : killingForm k L = 0) : IsSolvable L :=
  kill_solvable_killing fun x y _ => DFunLike.congr_fun (DFunLike.congr_fun h x) y

 

@[book "lem:kill-abelian-ideal"]
theorem kill_abelian_ideal [FiniteDimensional k L] (I : LieIdeal k L) [IsLieAbelian I] :
    I ≤ LieIdeal.killingCompl k L ⊤ :=
  I.le_killingCompl_top_of_isLieAbelian

 

@[book "lem:kill-rad-solvable"]
theorem kill_rad_solvable [CharZero k] [FiniteDimensional k L] :
    IsSolvable (LieIdeal.killingCompl k L ⊤) ∧ LieIdeal.killingCompl k L ⊤ ≤ radical k L :=
  ⟨(LieIdeal.solvable_iff_le_radical k L _).mpr (killingCompl_top_le_radical k L),
    killingCompl_top_le_radical k L⟩

 

@[book "thm:kill-cartan-semisimple"]
theorem kill_cartan_semisimple [CharZero k] [FiniteDimensional k L] [Nontrivial L] :
    NsolSemisimple k L ↔ (killingForm k L).Nondegenerate := by
  constructor
  · rintro ⟨-, h⟩
    exact IsKilling.killingForm_nondegenerate k L
  · intro h
    have hk := LieIdeal.coe_killingCompl_top (R := k) (L := L)
    rw [h.ker_eq_bot] at hk
    have : IsKilling k L := ⟨by ext x; simpa using SetLike.ext_iff.mp hk x⟩
    exact ⟨‹_›, inferInstance⟩

 

 

@[book "lem:kill-split"]
theorem kill_split [FiniteDimensional k L] [IsKilling k L] (I : LieIdeal k L) :
    IsCompl I (LieIdeal.killingCompl k L I) :=
  I.isCompl_killingCompl

 

@[book "thm:kill-simple-ideals"]
theorem kill_simple_ideals [CharZero k] [FiniteDimensional k L] (h : NsolSemisimple k L) :
    {I : LieIdeal k L | IsSimple k I}.Finite ∧ sSupIndep {I : LieIdeal k L | IsSimple k I} ∧
      sSup {I : LieIdeal k L | IsSimple k I} = ⊤ ∧
      ∀ I J : LieIdeal k L, IsSimple k I → IsSimple k J → I ≠ J →
        ⁅I, J⁆ = ⊥ ∧ ∀ x ∈ I, ∀ y ∈ J, killingForm k L x y = 0 := by
  have := h.2
  have hS : {I : LieIdeal k L | IsSimple k I} = {I : LieIdeal k L | IsAtom I} := by
    ext I
    refine ⟨fun hI => ?_, IsSemisimple.isSimple_of_isAtom I⟩
    have hI : IsSimple k I := hI
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      exact hI.non_abelian inferInstance
    obtain ⟨J, hJ, hJI⟩ := (eq_bot_or_exists_atom_le I).resolve_left hI0
    suffices hle : I ≤ J by
      rw [Set.mem_ofPred_eq, le_antisymm hle hJI]
      exact hJ
    rcases hI.eq_bot_or_eq_top (J.comap I.incl) with h0 | h1
    · refine absurd ((LieSubmodule.eq_bot_iff J).mpr fun x hx => ?_) hJ.1
      have hm : (⟨x, hJI hx⟩ : I) ∈ J.comap I.incl := LieIdeal.mem_comap.mpr hx
      rw [h0, LieSubmodule.mem_bot] at hm
      exact congrArg Subtype.val hm
    · intro x hx
      have hm : (⟨x, hx⟩ : I) ∈ J.comap I.incl := by
        rw [h1]
        exact LieSubmodule.mem_top _
      exact LieIdeal.mem_comap.mp hm
  have hind : sSupIndep {I : LieIdeal k L | IsSimple k I} := by
    rw [hS]
    exact IsSemisimple.sSupIndep_isAtom
  refine ⟨WellFoundedGT.finite_of_sSupIndep hind, hind, ?_, fun I J hI hJ hne => ?_⟩
  · rw [hS]
    exact IsSemisimple.sSup_atoms_eq_top
  have hdis : I ⊓ J = ⊥ := (hind.pairwiseDisjoint hI hJ hne).eq_bot
  refine ⟨eq_bot_iff.mpr (LieSubmodule.lie_le_inf I J |>.trans hdis.le), fun x hx y hy => ?_⟩
  have h0 : ad k L x ∘ₗ ad k L y = 0 := by
    ext z
    have hz : ⁅x, ⁅y, z⁆⁆ ∈ I ⊓ J :=
      ⟨lie_mem_left k L I x _ hx, lie_mem_right k L J x _ (lie_mem_left k L J y z hy)⟩
    rw [hdis, LieSubmodule.mem_bot] at hz
    exact hz
  rw [killingForm_apply_apply, h0, map_zero]

 

@[book "thm:kill-derivations-inner"]
theorem kill_derivations_inner [FiniteDimensional k L] [IsKilling k L]
    (D : LieDerivation k L L) : ∃! x : L, LieDerivation.ad k L x = D := by
  obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D
  refine ⟨x, hx, fun y hy => ?_⟩
  exact LieDerivation.injective_ad_of_center_eq_bot (center_eq_bot k L) (hy.trans hx.symm)

 

@[book "prop:kill-iso"]
theorem kill_iso [FiniteDimensional k L] {L' : Type w} [LieRing L'] [LieAlgebra k L']
    [FiniteDimensional k L'] (φ : L ≃ₗ⁅k⁆ L') (x y : L) :
    killingForm k L' (φ x) (φ y) = killingForm k L x y :=
  killingForm_of_equiv_apply φ x y

end Math3.A9
```
-/

/-!
## A9 Chapter 5: Semisimple Lie algebras and Weyl's theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch05SemisimpleStructure.lean) · 2 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 5 of A9 Lie Algebras. A semisimple element is an element `x` whose
adjoint map `ad x` is a semisimple operator, which over `ℂ` means a diagonalizable operator. The
Casimir element of a nondegenerate form `β` is built from a basis `b` of `L` and the dual basis
`β.dualBasis hβ b`.

The labelled statements that are not stated here have a reason in the handbook.

```text
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Semisimple
import Math3.Core

 

namespace Math3.A9

open LieAlgebra LieModule

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

 

@[book "def:ssla-semisimple-element"]
abbrev SslaSemisimpleElement (x : L) : Prop :=
  Module.End.IsSemisimple (ad k L x)

 

@[book "def:ssla-casimir"]
noncomputable def sslaCasimir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : LinearMap.BilinForm k L) (hβ : β.Nondegenerate) (b : Module.Basis ι k L)
    (W : Type w) [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W] :
    Module.End k W :=
  ∑ i, toEnd k L W (b i) * toEnd k L W (β.dualBasis hβ b i)

end Math3.A9
```
-/

/-!
## A9 Chapter 6: Root space decomposition

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch06RootSpaces.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 6 of A9 Lie Algebras. The book works over `ℂ` with a maximal toral
subalgebra `H` of a semisimple Lie algebra `L`. Mathlib works over a field `K` of characteristic
`0` with a Cartan subalgebra `H` of a Lie algebra `L` whose Killing form is nondegenerate
(`LieAlgebra.IsKilling K L`), and asks that `H` acts on `L` by triangularizable operators
(`LieModule.IsTriangularizable K H L`), which holds over `ℂ`. In this setting `H` is abelian and
acts on `L` by semisimple operators, so `H` is toral, and the Cartan subalgebras are exactly the
maximal toral subalgebras. The statements of the root space decomposition below are made in
Mathlib's setting.

Mathlib's root space `rootSpace H α` is the generalized weight space of `α`. Since every `ad h`
with `h ∈ H` is semisimple, it is the weight space `L_α` of the book. A root is a weight
`α : Weight K H L` with `α.IsNonZero`, and Mathlib's finite set of roots is `H.root`. The element
`t_α` of the book is `(cartanEquivDual H).symm α`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Weights.RootSystem
import Math3.Core

 

namespace Math3.A9

open LieAlgebra LieModule LieAlgebra.IsKilling

universe u v w

section General

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

 

@[book "def:rtsp-toral"]
def RtspToral (T : LieSubalgebra K L) : Prop :=
  ∀ x ∈ T, Module.End.IsSemisimple (ad K L x)

 

@[book "def:rtsp-weight"]
abbrev RtspIsWeight (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (μ : H → K) : Prop :=
  weightSpace V μ ≠ ⊥

 

@[book "def:rtsp-weight-space"]
abbrev rtspWeightSpace (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (μ : H → K) : LieSubmodule K H V :=
  weightSpace V μ

 

@[book "prop:rtsp-additive"]
theorem rtsp_additive (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] {α μ : H → K} {x : L} {v : V}
    (hx : x ∈ weightSpace L α) (hv : v ∈ weightSpace V μ) :
    ⁅x, v⁆ ∈ weightSpace V (α + μ) := by
  rw [mem_weightSpace] at hx hv ⊢
  intro h
  have hx' : ⁅(h : L), x⁆ = α h • x := hx h
  have hv' : ⁅(h : L), v⁆ = μ h • v := hv h
  change ⁅(h : L), ⁅x, v⁆⁆ = (α + μ) h • ⁅x, v⁆
  rw [leibniz_lie, hx', hv', smul_lie, lie_smul, Pi.add_apply, add_smul]

 

@[book "def:rtsp-cartan"]
abbrev RtspCartan (H : LieSubalgebra K L) : Prop :=
  H.IsCartanSubalgebra

end General

section Killing

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

omit [CharZero K] in
 

@[book "prop:rtsp-orthogonality"]
theorem rtsp_orthogonality :
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β → α + β ≠ 0 →
      killingForm K L x y = 0) ∧
    ∀ {α : H → K} {x : L}, x ∈ rootSpace H α → x ≠ 0 →
      ∃ y ∈ rootSpace H (-α), killingForm K L x y ≠ 0 := by
  refine ⟨fun hx hy h => killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy h,
    fun {α x} hx hx0 => ?_⟩
  contrapose! hx0
  simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H hx hx0

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
 

@[book "thm:rtsp-centralizer"]
theorem rtsp_centralizer : rootSpace H 0 = H.toLieSubmodule :=
  rootSpace_zero_eq K L H

omit [CharZero K] [IsTriangularizable K H L] in
 

@[book "cor:rtsp-form-on-h"]
theorem rtsp_form_on_h :
    (traceForm K H L).Nondegenerate ∧
    (∀ l : Module.Dual K H, ∃! t : H, ∀ h : H, l h = traceForm K H L t h) ∧
    ∃ e : Module.Dual K H ≃ₗ[K] H,
      ∀ (l : Module.Dual K H) (h : H), l h = traceForm K H L (e l) h := by
  have key : ∀ (l : Module.Dual K H) (h : H),
      l h = traceForm K H L ((cartanEquivDual H).symm l) h := fun l h =>
    (LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := traceForm_cartan_nondegenerate K L H) l h).symm
  refine ⟨traceForm_cartan_nondegenerate K L H,
    fun l => ⟨(cartanEquivDual H).symm l, key l, fun t ht => ?_⟩, (cartanEquivDual H).symm, key⟩
  · apply (cartanEquivDual H).injective
    rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun h => ?_
    rw [cartanEquivDual_apply_apply]
    exact (ht h).symm

 

@[book "def:rtsp-root"]
noncomputable abbrev rtspRoots : Finset (Weight K H L) :=
  H.root

 

@[book "def:rtsp-root-space"]
abbrev rtspRootSpace (α : H → K) : LieSubmodule K H L :=
  rootSpace H α

 

@[book "prop:rtsp-decomposition"]
theorem rtsp_decomposition :
    Finite (Weight K H L) ∧
    H.toLieSubmodule ⊔ ⨆ α : Weight K H L, ⨆ (_ : α.IsNonZero), rootSpace H α = ⊤ ∧
    iSupIndep (fun α : Weight K H L => rootSpace H α) ∧
    IsLieAbelian H ∧
    (∀ {α : H → K} {x : L}, x ∈ rootSpace H α → ∀ h : H, ⁅h, x⁆ = α h • x) ∧
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β →
      ⁅x, y⁆ ∈ rootSpace H (α + β)) ∧
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β → α + β ≠ 0 →
      killingForm K L x y = 0) :=
  ⟨inferInstance, cartan_sup_iSup_rootSpace_eq_top (H := H), iSupIndep_genWeightSpace' K H L,
    inferInstance, fun hx h => lie_eq_smul_of_mem_rootSpace hx h,
    fun hx hy => lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy,
    fun hx hy h => killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy h⟩

 

@[book "prop:rtsp-form-sum"]
theorem rtsp_form_sum (h h' : H) :
    killingForm K L h h' = ∑ α ∈ H.root, α h * α h' := by
  refine (congrArg (fun B : LinearMap.BilinForm K H => B h h')
    (restrict_killingForm_eq_sum (H := H))).trans ?_
  simp

 

@[book "lem:rtsp-root-facts"]
theorem rtsp_root_facts :
    Submodule.span K (Set.range (Weight.toLinear K H L)) = ⊤ ∧
    (∀ α : Weight K H L, α.IsNonZero →
      (-α).IsNonZero ∧ ((-α : Weight K H L) : H → K) = -(α : H → K)) ∧
    (∀ {α : Weight K H L} {e f : L}, e ∈ rootSpace H α → f ∈ rootSpace H (-α) →
      ⁅e, f⁆ = killingForm K L e f • ((cartanEquivDual H).symm α : L)) ∧
    ∀ α : Weight K H L, α.IsNonZero → α ((cartanEquivDual H).symm α) ≠ 0 :=
  ⟨span_weight_eq_top, fun _ hα => ⟨hα.neg, rfl⟩,
    fun he hf => lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf,
    fun _ hα => root_apply_cartanEquivDual_symm_ne_zero hα⟩

 

@[book "def:rtsp-coroot"]
noncomputable abbrev rtspCoroot (α : Weight K H L) : H :=
  coroot α

 

@[book "thm:rtsp-sl2-of-root"]
theorem rtsp_sl2_of_root {α : Weight K H L} (hα : α.IsNonZero) :
    ∃ e f : L, e ≠ 0 ∧ IsSl2Triple (coroot α : L) e f ∧ e ∈ rootSpace H α ∧
      f ∈ rootSpace H (-α) := by
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  refine ⟨e, f, ht.e_ne_zero, ?_, he, hf⟩
  rwa [← ht.h_eq_coroot hα he hf]

 

@[book "thm:rtsp-dim-one"]
theorem rtsp_dim_one (α : Weight K H L) (hα : α.IsNonZero) :
    Module.finrank K (rootSpace H α) = 1 ∧
    ∀ (β : Weight K H L) (c : K), β.IsNonZero → (β : H → K) = c • (α : H → K) →
      β = -α ∨ β = α :=
  ⟨finrank_rootSpace_eq_one α hα, fun β c hβ h => eq_neg_or_eq_of_eq_smul α β hβ c h⟩

 
@[book "def:rtsp-string"]
def rtspString (α β : Weight K H L) : Set (Weight K H L) :=
  {γ | γ.IsNonZero ∧ ∃ i : ℤ, (γ : H → K) = (β : H → K) + i • (α : H → K)}

 

@[book "prop:rtsp-string"]
theorem rtsp_string (α β : Weight K H L) (hα : α.IsNonZero) :
    (∀ n : ℤ, rootSpace H (n • (α : H → K) + β) ≠ ⊥ ↔
      -(chainBotCoeff α β : ℤ) ≤ n ∧ n ≤ chainTopCoeff α β) ∧
    β (coroot α) = (chainBotCoeff α β - chainTopCoeff α β : ℤ) :=
  ⟨fun n => by rw [rootSpace_zsmul_add_ne_bot_iff_mem α β hα n, Finset.mem_Icc],
    apply_coroot_eq_cast α β⟩

 

@[book "cor:rtsp-reflection-closed"]
theorem rtsp_reflection_closed (α β : Weight K H L) (hβ : β.IsNonZero) :
    (∃ n : ℤ, β (coroot α) = n) ∧
    ∃ γ : Weight K H L, γ.IsNonZero ∧
      (γ : H → K) = (β : H → K) - β (coroot α) • (α : H → K) :=
  ⟨⟨_, apply_coroot_eq_cast α β⟩, reflectRoot α β, reflectRoot_isNonZero α β hβ, rfl⟩

end Killing

end Math3.A9
```
-/

/-!
## A9 Chapter 7: Root systems

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch07RootSystems.lean) · 17 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 7 of A9 Lie Algebras. The book works with a finite set `Φ` of vectors
in a Euclidean space `E`. Mathlib works with a root pairing `P : RootPairing ι R M N` over a field
`R`: a family of roots `P.root i` in `M` and coroots `P.coroot i` in a space `N` in perfect
pairing with `M`, such that the reflection `x ↦ x - ⟨x, α^∨⟩ α` of each root keeps the roots.
The number `⟨β, α⟩ = 2(β, α)/(α, α)` of the book is `P.pairing j i` for `β = P.root j` and
`α = P.root i`, and `P.pairingIn ℤ j i` is the same number as an integer when `P` is
crystallographic. The roots of a root pairing are never `0`, and a root pairing keeps its roots
under the reflections by its definition.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.LinearAlgebra.RootSystem.Chain
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Math3.Core

 

namespace Math3.A9

open Set

section RootPairing

variable {ι R M N : Type*} [Finite ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

 

@[book "def:rsys-root-system"]
def RsysIsRootSystem (P : RootPairing ι R M N) : Prop :=
  P.IsRootSystem ∧ P.IsReduced ∧ P.IsCrystallographic

 
@[book "def:rsys-rank"]
noncomputable abbrev rsysRank (_P : RootPairing ι R M N) : ℕ :=
  Module.finrank R M

 

@[book "def:rsys-isomorphism"]
abbrev RsysIso {ι₂ M₂ N₂ : Type*} [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
    [Module R N₂] (P : RootPairing ι R M N) (Q : RootPairing ι₂ R M₂ N₂) :=
  RootPairing.Equiv P Q

 

@[book "def:rsys-dual"]
abbrev rsysDual (P : RootPairing ι R M N) : RootPairing ι R N M :=
  P.flip

omit [Finite ι] [CharZero R] in
 

@[book "prop:rsys-dual"]
theorem rsys_dual (P : RootPairing ι R M N) :
    (P.IsRootSystem → P.flip.IsRootSystem) ∧
    (∀ i j : ι, P.flip.pairing j i = P.pairing i j) ∧ P.flip.flip = P :=
  ⟨fun _ => inferInstance, fun _ _ => rfl, P.flip_flip⟩

 

@[book "prop:rsys-pairs"]
theorem rsys_pairs (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] {i j : ι}
    (hij : P.root i ≠ P.root j) (hij' : P.root i ≠ -P.root j) :
    (P.pairingIn ℤ i j, P.pairingIn ℤ j i) ∈
      ({(0, 0), (1, 1), (-1, -1), (1, 2), (2, 1), (-1, -2), (-2, -1), (1, 3), (3, 1), (-1, -3),
        (-3, -1)} : Set (ℤ × ℤ)) :=
  P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed' (i := i) (j := j) hij hij'

 

@[book "cor:rsys-difference"]
theorem rsys_difference (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced]
    {i j : ι} (hij : P.root i ≠ P.root j) (hij' : P.root i ≠ -P.root j) :
    (0 < P.pairingIn ℤ i j → P.root i - P.root j ∈ range P.root) ∧
    (P.pairingIn ℤ i j < 0 → P.root i + P.root j ∈ range P.root) :=
  ⟨fun h => P.root_sub_root_mem_of_pairingIn_pos h (by rintro rfl; exact hij rfl),
    fun h => P.root_add_root_mem_of_pairingIn_neg h hij'⟩

 

@[book "prop:rsys-strings"]
theorem rsys_strings (P : RootPairing ι R M N) [P.IsCrystallographic] [P.IsReduced] {i j : ι}
    (h : LinearIndependent R ![P.root i, P.root j]) :
    (∀ z : ℤ, P.root j + z • P.root i ∈ range P.root ↔
      z ∈ Icc (-P.chainBotCoeff i j : ℤ) (P.chainTopCoeff i j)) ∧
    (P.chainBotCoeff i j - P.chainTopCoeff i j : ℤ) = P.pairingIn ℤ j i ∧
    P.chainBotCoeff i j + P.chainTopCoeff i j ≤ 3 :=
  ⟨fun _ => P.root_add_zsmul_mem_range_iff h, P.chainBotCoeff_sub_chainTopCoeff h,
    P.chainBotCoeff_add_chainTopCoeff_le_three⟩

 

@[book "def:rsys-base"]
abbrev RsysBase (P : RootPairing ι R M N) :=
  P.Base

 

@[book "def:rsys-height"]
noncomputable abbrev rsysHeight {P : RootPairing ι R M N} (b : P.Base) (i : ι) : ℤ :=
  b.height i

 

@[book "def:rsys-positive"]
abbrev RsysIsPos {P : RootPairing ι R M N} (b : P.Base) (i : ι) : Prop :=
  b.IsPos i

 

@[book "lem:rsys-obtuse"]
theorem rsys_obtuse {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base) {i j : ι}
    (hij : i ≠ j) (hi : i ∈ b.support) (hj : j ∈ b.support) :
    P.pairingIn ℤ i j ≤ 0 :=
  b.pairingIn_le_zero_of_ne hij hi hj

 

theorem rsys_base_exists (P : RootPairing ι R M N) [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] : Nonempty P.Base :=
  P.nonempty_base

 

@[book "prop:rsys-add-simple"]
theorem rsys_add_simple {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) {i : ι} (hi : b.IsPos i) :
    (∃ j ∈ b.support, 0 < P.pairingIn ℤ j i) ∧
    (∃ n, ∃ f : Fin n → ι, range f ⊆ b.support ∧ P.root i = ∑ m, P.root (f m) ∧
      ∀ m, ∑ m' ≤ m, P.root (f m') ∈ range P.root) ∧
    ∀ p : ι → Prop, (∀ k ∈ b.support, p k) →
      (∀ k l, p k → l ∈ b.support → p (P.reflectionPerm l k)) → p i :=
  ⟨hi.exists_mem_support_pos_pairingIn, b.exists_eq_sum_and_forall_sum_mem_of_isPos hi,
    fun _ h₁ h₂ => hi.induction_on_reflect h₁ h₂⟩

 
@[book "def:rsys-root-lattice"]
abbrev rsysRootLattice (P : RootPairing ι R M N) : Submodule ℤ M :=
  Submodule.span ℤ (range P.root)

 

@[book "def:rsys-irreducible"]
abbrev RsysIsIrreducible (P : RootPairing ι R M N) : Prop :=
  P.IsIrreducible

end RootPairing

section Lie

open LieAlgebra LieModule LieAlgebra.IsKilling

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

 

@[book "thm:rsys-from-lie"]
theorem rsys_from_lie :
    (rootSystem H).IsRootSystem ∧ (rootSystem H).IsReduced ∧
    (rootSystem H).IsCrystallographic ∧
    Module.finrank K (Module.Dual K H) = Module.finrank K H :=
  ⟨inferInstance, inferInstance, inferInstance, Subspace.dual_finrank_eq⟩

 

@[book "thm:rsys-simple-irreducible"]
theorem rsys_simple_irreducible : (rootSystem H).IsIrreducible ↔ IsSimple K L :=
  isSimple_iff_isIrreducible

end Lie

end Math3.A9
```
-/

/-!
## A9 Chapter 8: The Weyl group

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch08WeylGroup.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 8 of A9 Lie Algebras, for a root pairing `P : RootPairing ι R M N` as in
Chapter 7. Mathlib's Weyl group `P.weylGroup` is the subgroup of the automorphisms `Aut P` of the
root pairing that is generated by the reflections `RootPairing.Equiv.reflection P i`. An element
`w` acts on `M` by `w • x`, and it permutes the indices of the roots by `P.weylGroupToPerm w`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Math3.Core

 

namespace Math3.A9

open Set RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

 

@[book "def:wgrp-weyl-group"]
noncomputable abbrev wgrpWeylGroup (P : RootPairing ι R M N) : Subgroup (Aut P) :=
  P.weylGroup

 

theorem wgrp_finite (P : RootPairing ι R M N) (w : P.weylGroup) :
    (∀ (B : P.InvariantForm) (x y : M), B.form (w • x) (w • y) = B.form x y) ∧
    ∀ i : ι, w • P.root i = P.root (P.weylGroupToPerm w i) :=
  ⟨fun _ x y => InvariantForm.apply_weylGroup_smul P w x y, fun i => P.weylGroup_apply_root w i⟩

 

@[book "def:wgrp-simple-reflection"]
noncomputable abbrev wgrpSimpleReflection {P : RootPairing ι R M N} (b : P.Base)
    (i : b.support) : P.weylGroup :=
  weylGroup.ofIdx P i

 

@[book "lem:wgrp-simple-permutes"]
theorem wgrp_simple_permutes [Finite ι] [CharZero R] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {i j : ι} (hj : j ∈ b.support) :
    P.reflection j (P.root j) = -P.root j ∧
    (b.IsPos i → i ≠ j → b.IsPos (P.reflectionPerm j i)) :=
  ⟨P.reflection_apply_self j, fun hi hij => hi.reflectionPerm hj hij⟩

 

@[book "def:wgrp-length"]
noncomputable def wgrpLength {P : RootPairing ι R M N} (b : P.Base) (w : Aut P) : ℕ :=
  sInf {k | ∃ l : List b.support, l.length = k ∧
    (l.map fun i => RootPairing.Equiv.reflection P i).prod = w}

 

@[book "def:wgrp-longest"]
def WgrpIsLongest [CharZero R] {P : RootPairing ι R M N} (b : P.Base) (w : P.weylGroup) :
    Prop :=
  ∀ i : ι, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w i)

 

@[book "def:wgrp-coxeter-number"]
noncomputable def wgrpCoxeterNumber (P : RootPairing ι R M N) (l : List ι) : ℕ :=
  orderOf (l.map fun i => RootPairing.Equiv.reflection P i).prod

end Math3.A9
```
-/

/-!
## A9 Chapter 9: Dynkin diagrams and the classification

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch09DynkinDiagrams.lean) · 8 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 9 of A9 Lie Algebras, for a root pairing `P : RootPairing ι R M N` as
in Chapter 7 with a base `b : P.Base`. The simple roots are the `P.root i` with `i ∈ b.support`.
Mathlib's Cartan matrix `b.cartanMatrix` has the entries `b.cartanMatrix i j = ⟨α_i, α_j⟩`, the
value of `α_i` at the coroot of `α_j`, as in the book.

Mathlib's Lie algebra `Matrix.ToLieAlgebra R A` of an integer matrix `A` uses the relations
`[h_i, e_j] = A i j e_j`, so the book's algebra `L(C)` is `Matrix.ToLieAlgebra ℂ Cᵀ`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Math3.Core

 

namespace Math3.A9

open RootPairing

section RootPairing

variable {ι R M N : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

 

@[book "def:dynk-cartan-matrix"]
noncomputable abbrev dynkCartanMatrix {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℤ :=
  b.cartanMatrix

 

@[book "thm:dynk-cartan-determines"]
theorem dynk_cartan_determines [Finite ι] {P : RootPairing ι R M N} [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {ι₂ M₂ N₂ : Type*} [Finite ι₂]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
    {P₂ : RootPairing ι₂ R M₂ N₂} [P₂.IsRootSystem] [P₂.IsCrystallographic] [P₂.IsReduced]
    (b₂ : P₂.Base) (e : b.support ≃ b₂.support)
    (he : ∀ i j, b₂.cartanMatrix (e i) (e j) = b.cartanMatrix i j) :
    Nonempty (P.Equiv P₂) :=
  ⟨b.equivOfCartanMatrixEq b₂ e he⟩

 

theorem dynk_det [Finite ι] [DecidableEq ι] {P : RootPairing ι R M N} [P.IsRootSystem]
    [P.IsCrystallographic] (b : P.Base) :
    0 < b.cartanMatrix.det ∧ (CartanMatrix.E 6).det = 3 ∧ (CartanMatrix.E 7).det = 2 ∧
      (CartanMatrix.E 8).det = 1 ∧ CartanMatrix.F₄.det = 1 ∧ CartanMatrix.G₂.det = 1 :=
  ⟨b.cartanMatrix_isFiniteCartan.det_pos, CartanMatrix.E₆_det, CartanMatrix.E₇_det,
    CartanMatrix.E₈_det, CartanMatrix.F₄_det, CartanMatrix.G₂_det⟩

 

@[book "def:dynk-coxeter-graph"]
noncomputable def dynkCoxeterGraph [DecidableEq ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℕ :=
  Matrix.of fun i j => if i = j then 0 else (b.cartanMatrix i j * b.cartanMatrix j i).toNat

 

@[book "def:dynk-diagram"]
noncomputable def dynkDiagram [DecidableEq ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    (b : P.Base) : Matrix b.support b.support ℕ × (b.support → b.support → Prop) :=
  (dynkCoxeterGraph b, fun i j => b.cartanMatrix i j < -1)

 

theorem dynk_connected [Finite ι] {P : RootPairing ι R M N} [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) :
    b.cartanMatrix.IsIndecomposable :=
  b.cartanMatrix_isIndecomposable

 

@[book "def:dynk-highest-root"]
def DynkIsHighestRoot {P : RootPairing ι R M N} (b : P.Base) (i : ι) : Prop :=
  b.IsPos i ∧ ∀ j, b.IsPos j → b.height j ≤ b.height i

end RootPairing

 

@[book "def:dynk-admissible"]
def DynkAdmissible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : Finset E) :
    Prop :=
  LinearIndependent ℝ ((↑) : U → E) ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      inner ℝ u v ∈ ({0, -1 / 2, -Real.sqrt 2 / 2, -Real.sqrt 3 / 2} : Set ℝ)

 

@[book "def:dynk-serre-relations"]
abbrev dynkSerreAlgebra {B : Type*} [DecidableEq B] (C : Matrix B B ℤ) : Type _ :=
  Matrix.ToLieAlgebra ℂ C.transpose

 

@[book "def:dynk-exceptional"]
def dynkExceptional : Fin 5 → Type :=
  ![LieAlgebra.g₂ ℂ, LieAlgebra.f₄ ℂ, LieAlgebra.e₆ ℂ, LieAlgebra.e₇ ℂ, LieAlgebra.e₈ ℂ]

end Math3.A9
```
-/

/-!
## A9 Chapter 10: Universal enveloping algebras and the PBW theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch10EnvelopingAlgebras.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 10 of A9 Lie Algebras, for a Lie algebra `L` over a field `k`. The
universal enveloping algebra is Mathlib's `UniversalEnvelopingAlgebra k L`, with the map
`UniversalEnvelopingAlgebra.ι k : L →ₗ⁅k⁆ U(L)`. The free Lie algebra is Mathlib's
`FreeLieAlgebra k X`, which Mathlib builds as the book does, as the quotient of the free
nonassociative algebra by the relations of a Lie algebra.

An associative algebra `A` is a Lie algebra with the bracket `ab - ba` through Mathlib's
`LieRing.ofAssociativeRing`, which is a local instance here.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.UniversalEnveloping
import Math3.Core

 

namespace Math3.A9

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]

 

@[book "def:pbw-enveloping"]
abbrev pbwEnveloping : Type (max u v) :=
  UniversalEnvelopingAlgebra k L

 

@[book "thm:pbw-universal"]
theorem pbw_universal {A : Type w} [Ring A] [Algebra k A] (f : L →ₗ⁅k⁆ A) :
    ∃! F : UniversalEnvelopingAlgebra k L →ₐ[k] A, F ∘ UniversalEnvelopingAlgebra.ι k = f :=
  ⟨UniversalEnvelopingAlgebra.lift k f, UniversalEnvelopingAlgebra.ι_comp_lift k f,
    fun g hg => (UniversalEnvelopingAlgebra.lift_unique k f g).mp hg⟩

 

@[book "prop:pbw-modules"]
theorem pbw_modules (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V]
    [LieModule k L V] :
    ∃! F : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k V,
      ∀ x : L, F (UniversalEnvelopingAlgebra.ι k x) = LieModule.toEnd k L V x := by
  refine ⟨UniversalEnvelopingAlgebra.lift k (LieModule.toEnd k L V),
    fun x => UniversalEnvelopingAlgebra.lift_ι_apply k _ x, fun g hg => ?_⟩
  exact (UniversalEnvelopingAlgebra.lift_unique k _ g).mp (funext hg)

 

@[book "def:pbw-filtered"]
structure PbwFiltration (A : Type w) [Ring A] [Algebra k A] where
   
  F : ℕ → Submodule k A
  mono : Monotone F
  one_mem : (1 : A) ∈ F 0
  iSup_eq_top : ⨆ p, F p = ⊤
  mul_le : ∀ p q, F p * F q ≤ F (p + q)

 

@[book "def:pbw-basis"]
noncomputable def pbwBasis {I : Type w} [LinearOrder I] (x : Module.Basis I k L) :
    {l : List I // l.Pairwise (· ≤ ·)} → UniversalEnvelopingAlgebra k L :=
  fun l => (l.1.map fun i => UniversalEnvelopingAlgebra.ι k (x i)).prod

 

@[book "def:pbw-free"]
abbrev pbwFree (X : Type w) : Type (max u w) :=
  FreeLieAlgebra k X

 

@[book "prop:pbw-free-universal"]
theorem pbw_free_universal {X : Type w} {M : Type v} [LieRing M] [LieAlgebra k M] (g : X → M) :
    ∃! F : FreeLieAlgebra k X →ₗ⁅k⁆ M, F ∘ FreeLieAlgebra.of k = g :=
  ⟨FreeLieAlgebra.lift k g, FreeLieAlgebra.of_comp_lift g,
    fun F hF => (FreeLieAlgebra.lift_unique g F).mp hF⟩

 

@[book "thm:pbw-free-envelope"]
theorem pbw_free_envelope (X : Type w) :
    ∃ e : UniversalEnvelopingAlgebra k (FreeLieAlgebra k X) ≃ₐ[k] FreeAlgebra k X,
      ∀ x : X, e (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k x)) = FreeAlgebra.ι k x :=
  ⟨FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X, fun x => by simp⟩

 

@[book "def:pbw-relations"]
abbrev pbwPresented (X : Type w) (rels : Set (FreeLieAlgebra k X)) : Type (max u w) :=
  FreeLieAlgebra k X ⧸ LieSubmodule.lieSpan k (FreeLieAlgebra k X) rels

 

@[book "lem:pbw-p-power"]
theorem pbw_p_power (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type w} [Ring A] [Algebra k A]
    (x u : A) : (LieAlgebra.ad k A x ^ p) u = x ^ p * u - u * x ^ p := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP (Module.End k A) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k A)).injective p
  have h := congrFun (LieAlgebra.ad_eq_lmul_left_sub_lmul_right (R := k) A) x
  simp only [Pi.sub_apply] at h
  rw [h, sub_pow_char_of_commute p (LinearMap.commute_mulLeft_right x x),
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight]
  simp

end Math3.A9
```
-/

/-!
## A9 Chapter 11: Highest weight modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch11HighestWeight.lean) · 7 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 11 of A9 Lie Algebras. The weight lattice, the fundamental weights,
the dominant weights and the partition function are stated for a root pairing
`P : RootPairing ι R M N` as in Chapter 7, with a base `b : P.Base`. For the root system of a
semisimple Lie algebra, `M` is the dual `H^*` of the Cartan subalgebra, and
`⟨λ, α_i⟩ = P.coroot' i λ` is the value of `λ` at the coroot of `α_i`.

The Borel subalgebra and the highest weight vectors are stated in Mathlib's setting of
Chapter 6, for a Cartan subalgebra `H` of a Lie algebra `L` with a nondegenerate Killing form,
and a base `b` of Mathlib's root system `LieAlgebra.IsKilling.rootSystem H`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base
import Math3.Core

 

namespace Math3.A9

open LieAlgebra LieModule LieAlgebra.IsKilling

section RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

 
@[book "def:hwm-weight-lattice"]
def hwmWeightLattice (P : RootPairing ι R M N) : AddSubgroup M where
  carrier := {x | ∀ i, ∃ n : ℤ, P.coroot' i x = n}
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := fun {x y} hx hy i => by
    obtain ⟨m, hm⟩ := hx i
    obtain ⟨n, hn⟩ := hy i
    exact ⟨m + n, by rw [map_add, hm, hn, Int.cast_add]⟩
  neg_mem' := fun {x} hx i => by
    obtain ⟨m, hm⟩ := hx i
    exact ⟨-m, by rw [map_neg, hm, Int.cast_neg]⟩

 

@[book "def:hwm-fundamental-weight"]
def HwmIsFundamentalWeights [DecidableEq ι] {P : RootPairing ι R M N} (b : P.Base)
    (ω : b.support → M) : Prop :=
  ∀ i j : b.support, P.coroot' j (ω i) = if i = j then 1 else 0

 

@[book "def:hwm-dominant"]
def HwmIsDominant {P : RootPairing ι R M N} (b : P.Base) (x : M) : Prop :=
  x ∈ hwmWeightLattice P ∧ ∀ i ∈ b.support, ∃ n : ℕ, P.coroot' i x = n

 

@[book "def:hwm-partition-function"]
noncomputable def hwmPartition [CharZero R] {P : RootPairing ι R M N} (b : P.Base) (γ : M) :
    ℕ :=
  Nat.card {a : {i // b.IsPos i} →₀ ℕ // (a.sum fun i n => n • P.root i.1) = γ}

end RootPairing

section Lie

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

 

@[book "def:hwm-borel"]
noncomputable def hwmBorel (b : (rootSystem H).Base) :
    Submodule K L × Submodule K L × Submodule K L :=
  let nplus : Submodule K L := ⨆ (i : H.root) (_ : b.IsPos i),
    (rootSpace H ((i : Weight K H L) : H → K)).toSubmodule
  let nminus : Submodule K L := ⨆ (i : H.root) (_ : b.IsPos i),
    (rootSpace H (-((i : Weight K H L) : H → K))).toSubmodule
  (nplus, nminus, H.toSubmodule ⊔ nplus)

 

@[book "def:hwm-maximal-vector"]
def HwmIsMaximalVector (b : (rootSystem H).Base) {V : Type*} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (wt : Module.Dual K H) (v : V) : Prop :=
  v ≠ 0 ∧ (∀ h : H, ⁅(h : L), v⁆ = wt h • v) ∧ ∀ x ∈ (hwmBorel H b).1, ⁅x, v⁆ = 0

 

@[book "def:hwm-highest-weight-module"]
def HwmIsHighestWeightModule (b : (rootSystem H).Base) (V : Type*) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (wt : Module.Dual K H) : Prop :=
  ∃ v : V, HwmIsMaximalVector H b wt v ∧ LieSubmodule.lieSpan K L {v} = ⊤

end Lie

end Math3.A9
```
-/

/-!
## A9 Chapter 12: The Weyl character formula

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A9/Ch12WeylCharacter.lean) · 4 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 12 of A9 Lie Algebras. The group ring `ℤ[Λ]`, the Weyl vector and the
Weyl denominator are stated for a root pairing `P : RootPairing ι R M N` with a base `b`, as in
Chapter 11. The group ring of an additive group `G` is Mathlib's `AddMonoidAlgebra ℤ G`, in which
`e^μ` is `AddMonoidAlgebra.single μ 1`.

The formal character is stated in Mathlib's setting of Chapter 6, for a Cartan subalgebra `H`,
as an element of the group ring `ℤ[H^*]` of the dual of `H`, which contains `ℤ[Λ]`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.

```text
import Mathlib.Algebra.MonoidAlgebra.Defs
import Math3.A9.Ch11HighestWeight

 

namespace Math3.A9

open LieAlgebra LieModule

section RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

 

@[book "def:wchf-group-ring"]
abbrev wchfGroupRing (P : RootPairing ι R M N) : Type _ :=
  AddMonoidAlgebra ℤ (hwmWeightLattice P)

 
@[book "def:wchf-weyl-vector"]
noncomputable def wchfWeylVector [CharZero R] {P : RootPairing ι R M N} (b : P.Base) : M :=
  (2 : R)⁻¹ • ∑ᶠ (i : ι) (_ : b.IsPos i), P.root i

 

@[book "def:wchf-denominator"]
noncomputable def wchfDenominator [CharZero R] {P : RootPairing ι R M N} (b : P.Base) :
    AddMonoidAlgebra ℤ M :=
  AddMonoidAlgebra.single (wchfWeylVector b) 1 *
    ∏ᶠ (i : ι) (_ : b.IsPos i), (1 - AddMonoidAlgebra.single (-P.root i) 1)

end RootPairing

section Lie

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
  (H : LieSubalgebra K L) [LieRing.IsNilpotent H]

 

@[book "def:wchf-formal-character"]
noncomputable def wchfCharacter (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] : AddMonoidAlgebra ℤ (Module.Dual K H) :=
  ∑ᶠ μ : Module.Dual K H,
    AddMonoidAlgebra.single μ (Module.finrank K (genWeightSpace V (μ : H → K)) : ℤ)

end Lie

end Math3.A9
```
-/
