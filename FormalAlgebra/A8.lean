import Math3.A8

/-!
# Representation theory — formal edition

A representation turns an abstract group element into a linear transformation. Invariant subspaces and characters help separate the parts of a representation and compare them.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A8 Representations of Finite Groups, Chapter 1: representations and modules

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch01RepresentationsModules.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on representations and their modules. It covers:

* representations, permutation and regular representations;
* intertwining maps, subrepresentations, kernels and images, irreducible representations;
* representations as modules over the group algebra, abelian groups and the center;
* the dual, the tensor product, and Hom as a tensor product;
* invariant vectors and intertwining maps as invariants;
* linear characters, the abelianization, and the sign and standard representations.

Not stated here: the irreducibility of the representation of $S_3$ on the plane of the triangle.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Math3.Core

 

open Representation Module

namespace Math3.A8

 

@[book "def:rgal-representation"]
abbrev RepresentationBook (k G V : Type*) [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] : Type _ :=
  Representation k G V

 

@[book "def:rgal-permutation"]
noncomputable abbrev permutationRepBook (k G X : Type*) [CommSemiring k] [Monoid G]
    [MulAction G X] : Representation k G (MonoidAlgebra k X) :=
  Representation.ofMulAction k G X

 

@[book "def:rgal-regular"]
noncomputable abbrev regularRepBook (k G : Type*) [CommSemiring k] [Monoid G] :
    Representation k G (MonoidAlgebra k G) :=
  Representation.ofMulAction k G G

 

@[book "def:rgal-intertwining"]
abbrev IntertwiningBook {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) : Type _ :=
  Representation.IntertwiningMap ρ σ

 

@[book "def:rgal-subrepresentation"]
abbrev SubrepresentationBook {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] (ρ : Representation k G V) : Type _ :=
  Subrepresentation ρ

 

@[book "prop:rgal-kernel-image"]
theorem rgal_kernel_image {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) :
    (∀ v, v ∈ f.ker ↔ f v = 0) ∧ (∀ w, w ∈ f.range ↔ ∃ v, f v = w) ∧
      ∀ hf : Function.Bijective f, ∀ (g : G) (w : W),
        (Equiv.ofBijective f hf).symm (σ g w) = ρ g ((Equiv.ofBijective f hf).symm w) := by
  refine ⟨fun v => Iff.rfl, fun w => Iff.rfl, fun hf g w => ?_⟩
  apply hf.1
  rw [Equiv.ofBijective_apply_symm_apply (⇑f) hf, f.isIntertwining,
    Equiv.ofBijective_apply_symm_apply (⇑f) hf]

 

@[book "def:rgal-irreducible"]
abbrev IsIrreducibleBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  Representation.IsIrreducible ρ

open scoped MonoidAlgebra in
 

@[book "thm:rgal-modules"]
theorem rgal_modules {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (∀ (g : G) (v : V),
      ρ.asModuleEquiv.symm (ρ g v) = MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v) ∧
    Nonempty (IntertwiningMap ρ σ ≃ₗ[k] (ρ.asModule →ₗ[k[G]] σ.asModule)) ∧
    Nonempty (Subrepresentation ρ ≃o Submodule k[G] ρ.asModule) ∧
    (ρ.IsIrreducible ↔ IsSimpleModule k[G] ρ.asModule) ∧
    Nonempty ((Representation.ofMulAction k G G).asModule ≃ₗ[k[G]] k[G]) :=
  ⟨fun g v => ρ.asModuleEquiv_symm_map_rho g v,
    ⟨IntertwiningMap.equivLinearMapAsModule ρ σ⟩,
    ⟨Subrepresentation.subrepresentationSubmoduleOrderIso⟩,
    ρ.irreducible_iff_isSimpleModule_asModule,
    ⟨Representation.ofMulActionSelfAsModuleEquiv⟩⟩

 

@[book "thm:rgal-abelian-degree-one"]
theorem rgal_abelian_degree_one {G V : Type*} [CommGroup G] [Finite G] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible] : Module.finrank ℂ V = 1 := by
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  exact IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

 

@[book "cor:rgal-center-scalar"]
theorem rgal_center_scalar {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] {z : G} (hz : z ∈ Subgroup.center G) :
    ∃ c : ℂ, ρ z = c • LinearMap.id := by
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  let f : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ z
      isIntertwining' := fun g => by
        change ρ z * ρ g = ρ g * ρ z
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz g] }
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun φ : IntertwiningMap ρ ρ => φ v) hc
  simp only [IntertwiningMap.algebraMap_apply] at h
  have h2 : (ρ z) v = (c • (1 : IntertwiningMap ρ ρ)) v := h.symm
  rw [LinearMap.smul_apply, LinearMap.id_apply, h2]
  rfl

 

@[book "def:rgal-dual"]
abbrev dualBook {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) : Representation k G (Module.Dual k V) :=
  Representation.dual ρ

 

@[book "def:rgal-tensor"]
noncomputable abbrev tensorBook {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) : Representation k G (TensorProduct k V W) :=
  Representation.tprod ρ σ

 

@[book "prop:rgal-dual-tensor-hom"]
theorem rgal_dual_tensor_hom {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) :
    (∀ (α : Module.Dual k V) (w : W) (v : V), dualTensorHom k V W (α ⊗ₜ w) v = α v • w) ∧
    Function.Bijective (dualTensorHom k V W) ∧
    ∀ g : G, dualTensorHom k V W ∘ₗ (ρ.dual.tprod σ) g = (linHom ρ σ) g ∘ₗ dualTensorHom k V W :=
  ⟨fun _ _ _ => rfl, dualTensorHom_bijective, fun g => by
    rw [tprod_apply]; exact dualTensorHom_comm ρ σ g⟩

 

@[book "def:rgal-invariants"]
noncomputable abbrev invariantsBook {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : Submodule k V :=
  Representation.invariants ρ

 

@[book "thm:rgal-hom-invariants"]
theorem rgal_hom_invariants {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    (∀ f : V →ₗ[k] W,
      f ∈ (linHom ρ σ).invariants ↔ ∀ (g : G) (v : V), f (ρ g v) = σ g (f v)) ∧
    Nonempty ((linHom ρ σ).invariants ≃ₗ[k] IntertwiningMap ρ σ) ∧
    (FiniteDimensional k V →
      Nonempty (IntertwiningMap ρ σ ≃ₗ[k] (ρ.dual.tprod σ).invariants)) := by
  refine ⟨fun f => ?_, ⟨invariantsEquivIntertwiningMap ρ σ⟩, fun _ => ?_⟩
  · rw [mem_invariants]
    constructor
    · intro h g v
      have := congrArg (fun φ : V →ₗ[k] W => φ (ρ g v)) (h g)
      simpa [linHom_apply] using this.symm
    · intro h g
      ext v
      simp [linHom_apply, h]
  · let e := dualTensorHomEquiv k V W
    have hmap : (ρ.dual.tprod σ).invariants.map (e : _ →ₗ[k] _) = (linHom ρ σ).invariants := by
      ext f
      rw [Submodule.mem_map_equiv, mem_invariants, mem_invariants]
      refine forall_congr' fun g => ?_
      have hc : ∀ x, e ((ρ.dual.tprod σ) g x) = (linHom ρ σ) g (e x) := fun x => by
        rw [tprod_apply]
        exact congrArg (fun φ : _ →ₗ[k] _ => φ x) (dualTensorHom_comm ρ σ g)
      constructor
      · intro h
        have h' := hc (e.symm f)
        rw [h, e.apply_symm_apply] at h'
        exact h'.symm
      · intro h
        apply e.injective
        rw [hc, e.apply_symm_apply, h]
    exact ⟨(invariantsEquivIntertwiningMap ρ σ).symm.trans
      ((LinearEquiv.ofEq _ _ hmap).symm.trans (e.submoduleMap _).symm)⟩

 

@[book "def:rgal-linear-character"]
abbrev LinearCharacterBook (k G : Type*) [Monoid k] [Monoid G] : Type _ :=
  G →* kˣ

 

@[book "prop:rgal-linear-abelianization"]
theorem rgal_linear_abelianization (k G : Type*) [Field k] [Group G] :
    (∀ χ : G →* kˣ, commutator G ≤ χ.ker) ∧
    Function.Bijective
      (fun χ : Group.Abelianization G →* kˣ => χ.comp Group.Abelianization.of) :=
  ⟨fun χ => Group.Abelianization.commutator_le_ker χ, Group.Abelianization.lift.symm.bijective⟩

 
def signUnitsBook (k : Type*) [Field k] (n : ℕ) : Equiv.Perm (Fin n) →* kˣ :=
  (Units.map (Int.castRingHom k).toMonoidHom).comp Equiv.Perm.sign

 
def standardSubspaceBook (k : Type*) [Field k] (n : ℕ) : Submodule k (Fin n → k) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' {v w} hv hw := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    rw [hv, hw, add_zero]
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    rw [hv, mul_zero]

 

@[book "prop:rgal-sign-standard"]
theorem rgal_sign_standard {k : Type*} [Field k] (n : ℕ) (hn : 2 ≤ n) (h2 : (2 : k) ≠ 0) :
    (∀ χ : Equiv.Perm (Fin n) →* kˣ, χ = 1 ∨ χ = signUnitsBook k n) ∧
    (1 : Equiv.Perm (Fin n) →* kˣ) ≠ signUnitsBook k n ∧
    ((n : k) ≠ 0 →
      IsCompl (Submodule.span k {fun _ => (1 : k)}) (standardSubspaceBook k n) ∧
      (∀ σ : Equiv.Perm (Fin n), (fun _ => (1 : k)) ∘ σ = fun _ => (1 : k)) ∧
      ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → k),
        v ∈ standardSubspaceBook k n → v ∘ σ ∈ standardSubspaceBook k n) := by
  have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  set τ := Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ with hτdef
  have hsgn : ∀ s : Equiv.Perm (Fin n), s.IsSwap → signUnitsBook k n s = -1 := by
    intro s hs
    ext
    simp [signUnitsBook, hs.sign_eq]
  refine ⟨fun χ => ?_, fun h => ?_, fun hn0 => ⟨?_, fun σ => rfl, fun σ v hv => ?_⟩⟩
  · have hconj : ∀ s : Equiv.Perm (Fin n), s.IsSwap → χ s = χ τ := by
      rintro s ⟨x, y, hxy, rfl⟩
      obtain ⟨c, hc⟩ := Equiv.Perm.isConj_swap hxy h0
      have h := congrArg χ hc.eq
      rw [map_mul, map_mul, mul_comm (χ _) (χ (Equiv.swap x y))] at h
      exact mul_right_cancel h
    have hsq : (χ τ : k) * (χ τ : k) = 1 := by
      rw [← Units.val_mul, ← map_mul, hτdef, Equiv.swap_mul_self, map_one, Units.val_one]
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · left
      refine MonoidHom.eq_of_eqOn_denseM Equiv.Perm.mclosure_isSwap fun s hs => ?_
      rw [hconj s hs, MonoidHom.one_apply]
      exact Units.ext h
    · right
      refine MonoidHom.eq_of_eqOn_denseM Equiv.Perm.mclosure_isSwap fun s hs => ?_
      rw [hconj s hs, hsgn s hs]
      exact Units.ext (by rw [h, Units.val_neg, Units.val_one])
  · have := congrArg (fun f : Equiv.Perm (Fin n) →* kˣ => (f τ : k)) h
    simp only [MonoidHom.one_apply, Units.val_one] at this
    rw [hsgn τ ⟨_, _, h0, rfl⟩, Units.val_neg, Units.val_one] at this
    exact h2 (by linear_combination this)
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have hs : ∑ _i : Fin n, a = 0 := by simpa [standardSubspaceBook] using hx'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      have ha : a = 0 := (mul_eq_zero.mp hs).resolve_left hn0
      rw [ha, zero_smul]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [Submodule.mem_sup]
      refine ⟨((∑ i, v i) / n) • fun _ => (1 : k), Submodule.smul_mem _ _
        (Submodule.subset_span rfl), v - ((∑ i, v i) / n) • fun _ => (1 : k), ?_, by abel⟩
      change ∑ i, ((v - ((∑ j, v j) / n) • (fun _ => (1 : k)) : Fin n → k) i) = 0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
  · change ∑ i, v (σ i) = 0
    rw [Equiv.sum_comp σ v]
    exact hv

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 2: Maschke's theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch02Maschke.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on complete reducibility. It covers:

* completely reducible representations and Maschke's theorem;
* the semisimplicity of the group algebra;
* the averaging element and the dimension of the invariants;
* invariant inner products, unitary representations and orthogonal complements;
* the diagonalizability of each `ρ g`, and the Fourier transform on a finite group.

Not stated here: the converse of Maschke's theorem, multiplicities as dimensions of spaces of
intertwining maps, and the decomposition of the regular representation. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Math3.Core

 

universe u

open Representation Module Polynomial
open scoped MonoidAlgebra InnerProductSpace

namespace Math3.A8

 

@[book "def:msk-completely-reducible"]
def IsCompletelyReducibleBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Subrepresentation ρ),
    (∀ i, (W i).toRepresentation.IsIrreducible) ∧
      DirectSum.IsInternal fun i => (W i).toSubmodule

 

@[book "thm:msk-maschke"]
theorem msk_maschke {k G V : Type*} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (W : Subrepresentation ρ) :
    ∃ W' : Subrepresentation ρ, IsCompl W W' :=
  exists_isCompl W

 

@[book "cor:msk-semisimple"]
theorem msk_semisimple (k G : Type*) [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)] :
    IsSemisimpleRing k[G] ∧
      ∀ (M : Type u) [AddCommGroup M] [Module k[G] M],
        IsSemisimpleModule k[G] M ∧ Module.Projective k[G] M :=
  ⟨inferInstance, fun _ _ _ => ⟨inferInstance, Module.projective_of_isSemisimpleRing _ _⟩⟩

 

@[book "def:msk-averaging"]
noncomputable abbrev averagingBook (k G : Type*) [CommSemiring k] [Group G] [Fintype G]
    [Invertible (Fintype.card G : k)] : k[G] :=
  GroupAlgebra.average k G

 

@[book "prop:msk-invariants-dim"]
theorem msk_invariants_dim {k G V : Type*} [Field k] [CharZero k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k G V) :
    (finrank k (invariants ρ) : k) =
      (Fintype.card G : k)⁻¹ * ∑ g : G, LinearMap.trace k V (ρ g) := by
  have : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [← card_inv_mul_sum_char_eq_finrank, Nat.card_eq_fintype_card]
  rfl

 

noncomputable def averagedInnerBook {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) (u v : V) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ⟪ρ g u, ρ g v⟫_ℂ

 

@[book "thm:msk-invariant-inner-product"]
theorem msk_invariant_inner_product {G V : Type*} [Group G] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (ρ : Representation ℂ G V) :
    (∀ u v, starRingEnd ℂ (averagedInnerBook ρ v u) = averagedInnerBook ρ u v) ∧
    (∀ u, u ≠ 0 → 0 < (averagedInnerBook ρ u u).re) ∧
    (∀ u v w, averagedInnerBook ρ u (v + w) = averagedInnerBook ρ u v + averagedInnerBook ρ u w) ∧
    (∀ (c : ℂ) u v, averagedInnerBook ρ u (c • v) = c * averagedInnerBook ρ u v) ∧
    ∀ h u v, averagedInnerBook ρ (ρ h u) (ρ h v) = averagedInnerBook ρ u v := by
  refine ⟨fun u v => ?_, fun u hu => ?_, fun u v w => ?_, fun c u v => ?_, fun h u v => ?_⟩
  · simp [averagedInnerBook, map_sum, inner_conj_symm]
  · have hsum : 0 < ∑ g : G, ‖ρ g u‖ ^ 2 :=
      Finset.sum_pos' (fun g _ => by positivity)
        ⟨1, Finset.mem_univ _, by simpa using pow_pos (norm_pos_iff.mpr hu) 2⟩
    have he : averagedInnerBook ρ u u =
        (((Fintype.card G : ℝ)⁻¹ * ∑ g : G, ‖ρ g u‖ ^ 2 : ℝ) : ℂ) := by
      simp [averagedInnerBook, inner_self_eq_norm_sq_to_K]
    rw [he, Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hsum
  · simp [averagedInnerBook, inner_add_right, Finset.sum_add_distrib, mul_add]
  · simp only [averagedInnerBook, map_smul, inner_smul_right, ← Finset.mul_sum]
    ring
  · unfold averagedInnerBook
    congr 1
    simp only [← mul_apply_eq_comp, ← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

 

@[book "def:msk-unitary"]
def IsUnitaryRepBook {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ (g : G) (u v : V), ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ

 

@[book "cor:msk-unitary-complement"]
theorem msk_unitary_complement {G V : Type*} [Group G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsUnitaryRepBook ρ) (W : Submodule ℂ V) (hW : ∀ (g : G), ∀ w ∈ W, ρ g w ∈ W) :
    (∀ (g : G), ∀ v ∈ Wᗮ, ρ g v ∈ Wᗮ) ∧ IsCompl W Wᗮ := by
  refine ⟨fun g v hv => ?_, Submodule.isCompl_orthogonal W⟩
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro w hw
  have h := hv (ρ g⁻¹ w) (hW g⁻¹ w hw)
  rw [← hρ g, self_inv_apply] at h
  exact h

 

@[book "prop:msk-diagonalizable"]
theorem msk_diagonalizable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) {n : ℕ} (hn : 0 < n)
    (hg : orderOf g = n) :
    (⨆ μ : ℂ, Module.End.eigenspace (ρ g) μ) = ⊤ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (ρ g) μ → μ ^ n = 1 := by
  have hpow : ρ g ^ n = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hss : Module.End.IsSemisimple (ρ g) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := (X ^ n - 1 : ℂ[X]))
      ((X_pow_sub_one_separable_iff (F := ℂ)).mpr (Nat.cast_ne_zero.mpr hn.ne')).squarefree
      (by rw [map_sub, map_pow, aeval_X, map_one, hpow, sub_self])
  refine ⟨hss.iSup_eigenspace_eq_top, fun μ hμ => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := hv.pow_apply n
  rw [hpow, one_apply_eq_self] at h1
  have h2 : (μ ^ n - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hv.2)

 

@[book "def:msk-fourier"]
noncomputable def fourierBook {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    (f : G → ℂ) (ρ : Representation ℂ G V) : Module.End ℂ V :=
  ∑ g : G, f g • ρ g

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 3: Characters and orthogonality

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch03CharactersOrthogonality.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on characters. It covers:

* the character of a representation and its basic properties;
* the characters of sums, duals, tensor products and spaces of linear maps;
* class functions and their inner product;
* the orthogonality relations, the dimension of the intertwining maps and the irreducibility
  test;
* the inner product with the regular character;
* the central character and virtual characters.

Not stated here: symmetric and exterior squares, multiplicities, the fact that the character
determines the representation, the basis of irreducible characters, the count of irreducible
characters, Fourier inversion, class sums, central idempotents, and the irreducibility of virtual
characters. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.FinGroupCharZero
import Math3.A8.Ch02Maschke
import Math3.Core

 

open Representation Module
open scoped ComplexConjugate

namespace Math3.A8

 

@[book "def:chor-character"]
noncomputable abbrev characterBook {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) : G → k :=
  ρ.character

 

def irrBook (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), ρ.IsIrreducible ∧ χ = ρ.character}

 

theorem chor_trace_eigen {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (hf : (⨆ μ : ℂ, Module.End.eigenspace f μ) = ⊤) :
    ∃ s : Finset ℂ, (∀ μ, μ ∈ s ↔ Module.End.HasEigenvalue f μ) ∧
      ∀ (φ : Module.End ℂ V) (c : ℂ → ℂ),
        (∀ μ, ∀ v ∈ Module.End.eigenspace f μ, φ v = c μ • v) →
          LinearMap.trace ℂ V φ =
            ∑ μ ∈ s, c μ * (finrank ℂ (Module.End.eigenspace f μ) : ℂ) := by
  classical
  have hind := Module.End.eigenspaces_iSupIndep f
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hf
  have hN : {μ | Module.End.eigenspace f μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  refine ⟨hN.toFinset, fun μ => ?_, fun φ c hφ => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact Module.End.hasEigenvalue_iff.symm
  have hmaps : ∀ μ, Set.MapsTo φ (Module.End.eigenspace f μ) (Module.End.eigenspace f μ) :=
    fun μ v hv => by
      rw [SetLike.mem_coe, hφ μ v hv]
      exact Submodule.smul_mem _ _ hv
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hN hmaps]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hres : φ.restrict (hmaps μ) = c μ • LinearMap.id := by
    ext v
    exact hφ μ v v.2
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul]

 
theorem chor_char_inv {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    ρ.character g⁻¹ = conj (ρ.character g) := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have h2 : ρ.character g⁻¹ =
      ∑ μ ∈ s, μ⁻¹ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    refine htr (ρ g⁻¹) (fun μ => μ⁻¹) (fun μ v hv => ?_)
    change ρ g⁻¹ v = μ⁻¹ • v
    have hv' : ρ g v = μ • v := Module.End.mem_eigenspace_iff.mp hv
    have h3 : v = μ • ρ g⁻¹ v := by rw [← map_smul, ← hv', inv_self_apply]
    rcases eq_or_ne μ 0 with rfl | hμ
    · have hv0 : v = 0 := by rw [h3, zero_smul]
      rw [hv0, map_zero, smul_zero]
    · calc ρ g⁻¹ v = μ⁻¹ • (μ • ρ g⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
        _ = μ⁻¹ • v := by rw [← h3]
  have hconj : ∀ μ ∈ s, μ⁻¹ = conj μ := fun μ hμ =>
    Complex.inv_eq_conj
      (Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne')
  rw [h2, h1, map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_mul, map_natCast, hconj μ hμ]

 

@[book "prop:chor-basic"]
theorem chor_basic {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g h : G) :
    (ρ.character 1 = finrank ℂ V ∧ ρ.character (h * g * h⁻¹) = ρ.character g) ∧
    ((⨆ μ : ℂ, Module.End.eigenspace (ρ g) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (ρ g) μ → μ ^ orderOf g = 1) ∧
      ∃ s : Finset ℂ, (∀ μ ∈ s, μ ^ orderOf g = 1) ∧
        ρ.character g = ∑ μ ∈ s, (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) * μ) ∧
    ρ.character g⁻¹ = conj (ρ.character g) ∧
    ‖ρ.character g‖ ≤ finrank ℂ V := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have hn : (finrank ℂ V : ℂ) =
      ∑ μ ∈ s, 1 * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    have h := htr LinearMap.id (fun _ => 1) (fun μ v _ => (one_smul ℂ v).symm)
    rwa [LinearMap.trace_id] at h
  have hn' : finrank ℂ V = ∑ μ ∈ s, finrank ℂ (Module.End.eigenspace (ρ g) μ) := by
    simp only [one_mul] at hn
    exact_mod_cast hn
  have hnorm : ∀ μ ∈ s, ‖μ‖ = 1 := fun μ hμ =>
    Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne'
  refine ⟨⟨char_one ρ, char_conj ρ g h⟩, ⟨hsup, hroot, s, fun μ hμ => hroot μ ((hs μ).mp hμ), ?_⟩,
    chor_char_inv ρ g, ?_⟩
  · rw [h1]
    exact Finset.sum_congr rfl fun μ _ => mul_comm _ _
  · rw [h1]
    calc ‖∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ)‖
        ≤ ∑ μ ∈ s, ‖μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ)‖ := norm_sum_le _ _
      _ = ∑ μ ∈ s, (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) :=
          Finset.sum_congr rfl fun μ hμ => by
            rw [norm_mul, hnorm μ hμ, one_mul, Complex.norm_natCast]
      _ = finrank ℂ V := by rw [hn', Nat.cast_sum]

 

@[book "prop:chor-constructions"]
theorem chor_constructions {G V W : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g ∧
    ρ.dual.character g = conj (ρ.character g) ∧
    (ρ.tprod σ).character g = ρ.character g * σ.character g ∧
    (linHom ρ σ).character g = conj (ρ.character g) * σ.character g := by
  refine ⟨LinearMap.trace_prodMap' (ρ g) (σ g), ?_, by rw [char_tensor, Pi.mul_apply], ?_⟩
  · rw [char_dual, chor_char_inv]
  · rw [char_linHom, chor_char_inv]

 

@[book "def:chor-class-function"]
def classFunctionBook (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {φ | ∀ g h : G, φ (h * g * h⁻¹) = φ g}
  add_mem' {a b} ha hb := by
    intro g h
    change a (h * g * h⁻¹) + b (h * g * h⁻¹) = a g + b g
    rw [ha g h, hb g h]
  zero_mem' := by
    intro g h
    rfl
  smul_mem' c a ha := by
    intro g h
    change c * a (h * g * h⁻¹) = c * a g
    rw [ha g h]

 

@[book "def:chor-inner-product"]
noncomputable def classInnerBook {G : Type*} [Fintype G] (φ ψ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, φ g * conj (ψ g)

 

@[book "thm:chor-orthogonality"]
theorem chor_orthogonality {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) [ρ.IsIrreducible]
    [σ.IsIrreducible] :
    classInnerBook ρ.character ρ.character = 1 ∧
      (IsEmpty (Representation.Equiv ρ σ) → classInnerBook ρ.character σ.character = 0) := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  unfold classInnerBook
  simp only [← chor_char_inv]
  refine ⟨?_, fun h => ?_⟩
  · rw [char_orthonormal ρ ρ]
    split_ifs with h'
    · rfl
    · exact absurd ⟨Representation.Equiv.refl ρ⟩ h'
  · rw [char_orthonormal ρ σ]
    split_ifs with h'
    · exact (h.false h'.some.symm).elim
    · rfl

 

@[book "prop:chor-hom-dim"]
theorem chor_hom_dim {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = classInnerBook ρ.character σ.character ∧
      (finrank ℂ (IntertwiningMap ρ σ) : ℂ) = classInnerBook σ.character ρ.character := by
  have : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := card_inv_mul_sum_char_mul_char_eq_finrank ρ σ
  have h2 : classInnerBook σ.character ρ.character = finrank ℂ (IntertwiningMap ρ σ) := by
    unfold classInnerBook
    simp only [← chor_char_inv]
    exact h
  refine ⟨?_, h2.symm⟩
  rw [← h2]
  unfold classInnerBook
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Equiv.inv_apply, chor_char_inv, chor_char_inv, Complex.conj_conj, mul_comm]

 

@[book "thm:chor-irreducibility"]
theorem chor_irreducibility {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    CategoryTheory.Simple V ↔ classInnerBook V.character V.character = 1 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : NeZero (Nat.card G : ℂ) := ⟨hc⟩
  rw [FDRep.simple_iff_char_is_norm_one]
  unfold classInnerBook
  have hV : ∀ g, V.character g⁻¹ = conj (V.character g) := fun g => chor_char_inv V.ρ g
  simp only [← hV]
  rw [inv_mul_eq_one₀ hc]
  exact eq_comm

 

@[book "cor:chor-regular"]
theorem chor_regular {G W : Type*} [Group G] [Fintype G] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ G W) :
    classInnerBook (leftRegular ℂ G).character σ.character = σ.character 1 := by
  rw [← (chor_hom_dim (leftRegular ℂ G) σ).1, (leftRegularMapEquiv σ).finrank_eq, char_one]

 
theorem chor_central_scalar {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    ∃ c : ℂ, ρ.asAlgebraHom z = c • LinearMap.id := by
  let f : IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom z
      isIntertwining' := fun g => by
        have hz := Subalgebra.mem_center_iff.mp z.2 (MonoidAlgebra.of ℂ G g)
        change ρ.asAlgebraHom z * ρ g = ρ g * ρ.asAlgebraHom z
        rw [← asAlgebraHom_of (ρ := ρ) g, ← map_mul, ← map_mul, hz] }
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h := congrArg (fun φ : IntertwiningMap ρ ρ => φ v) hc
  simp only [IntertwiningMap.algebraMap_apply] at h
  have h2 : (ρ.asAlgebraHom z) v = (c • (1 : IntertwiningMap ρ ρ)) v := h.symm
  rw [LinearMap.smul_apply, LinearMap.id_apply, h2]
  rfl

 

@[book "def:chor-central-character"]
noncomputable def centralCharacterBook {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) : ℂ :=
  Classical.choose (chor_central_scalar ρ z)

 

theorem centralCharacterBook_spec {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (z : Subalgebra.center ℂ (MonoidAlgebra ℂ G)) :
    ρ.asAlgebraHom z = centralCharacterBook ρ z • LinearMap.id :=
  Classical.choose_spec (chor_central_scalar ρ z)

 

@[book "def:chor-virtual"]
def virtualCharacterBook (G : Type*) [Group G] : Set (G → ℂ) :=
  {θ | ∃ (m n : ℕ) (ρ : Representation ℂ G (Fin m → ℂ)) (σ : Representation ℂ G (Fin n → ℂ)),
    θ = ρ.character - σ.character}

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 4: Character tables

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch04CharacterTables.lean) · 7 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on character tables. It covers:

* the character table of a group;
* the kernel of a character and the kernel of its representation;
* the lift of a character from a quotient;
* class algebra constants and the count of commuting pairs.

Not stated here: column orthogonality, the bijection of lifted characters, normal subgroups,
simplicity, the center and the derived subgroup read from the table, direct products, the
tables of `D4`, `Q8` and `A5`, and the class constants from the table. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.QuotientGroup.Defs
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

 

open Representation Module

namespace Math3.A8

 

@[book "def:ctab-table"]
noncomputable def characterTableBook (G : Type*) [Group G] : irrBook G → ConjClasses G → ℂ :=
  fun χ C => χ.1 (Classical.choose C.exists_rep)

 

@[book "def:ctab-kernel"]
def characterKernelBook {G : Type*} [Group G] (χ : G → ℂ) : Set G :=
  {g | χ g = χ 1}

 
def IsFaithfulBook {G : Type*} [Group G] (χ : G → ℂ) : Prop :=
  characterKernelBook χ = {1}

 

theorem ctab_eq_one_of_char {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G)
    (hg : ρ.character g = finrank ℂ V) : ρ g = 1 := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have hn : (finrank ℂ V : ℂ) =
      ∑ μ ∈ s, 1 * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    have h := htr LinearMap.id (fun _ => 1) (fun μ v _ => (one_smul ℂ v).symm)
    rwa [LinearMap.trace_id] at h
  have hnorm : ∀ μ ∈ s, ‖μ‖ = 1 := fun μ hμ =>
    Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne'
  have hsum : ∑ μ ∈ s, (1 - μ.re) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) = 0 := by
    have h2 : ∑ μ ∈ s, (1 - μ) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hn, ← h1, hg, sub_self]
    have h3 := congrArg Complex.re h2
    simpa [Complex.re_sum] using h3
  have hle : ∀ μ ∈ s, 0 ≤ (1 - μ.re) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) :=
    fun μ hμ => mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm μ).trans (hnorm μ hμ).le))
      (Nat.cast_nonneg _)
  have hone : ∀ μ ∈ s, μ = 1 := by
    intro μ hμ
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum μ hμ
    have hne : Module.End.eigenspace (ρ g) μ ≠ ⊥ :=
      Module.End.hasEigenvalue_iff.mp ((hs μ).mp hμ)
    have hpos : (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => hne (Submodule.finrank_eq_zero.mp h))
    have hre : μ.re = 1 := by
      have := (mul_eq_zero.mp h0).resolve_right hpos
      linarith
    have him : μ.im = 0 := by
      refine Complex.abs_re_eq_norm.mp ?_
      rw [hre, hnorm μ hμ, abs_one]
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hbot : ∀ μ : ℂ, μ ≠ 1 → Module.End.eigenspace (ρ g) μ = ⊥ := by
    intro μ hμ
    by_contra h
    exact hμ (hone μ ((hs μ).mpr (Module.End.hasEigenvalue_iff.mpr h)))
  have htop : Module.End.eigenspace (ρ g) 1 = ⊤ := by
    refine eq_top_iff.mpr (hsup.symm.le.trans (iSup_le fun μ => ?_))
    by_cases hμ : μ = 1
    · rw [hμ]
    · rw [hbot μ hμ]
      exact bot_le
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ Module.End.eigenspace (ρ g) 1 := by
    rw [htop]
    exact Submodule.mem_top
  exact (Module.End.mem_eigenspace_iff.mp hv).trans (one_smul ℂ v)

 

@[book "prop:ctab-kernel"]
theorem ctab_kernel {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    characterKernelBook ρ.character = (MonoidHom.ker ρ : Set G) ∧ (MonoidHom.ker ρ).Normal ∧
      ∀ g h : G, g ∈ characterKernelBook ρ.character →
        h * g * h⁻¹ ∈ characterKernelBook ρ.character := by
  refine ⟨Set.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩, inferInstance, fun g h hg => ?_⟩
  · have hg' : ρ.character g = ρ.character 1 := hg
    rw [char_one] at hg'
    exact MonoidHom.mem_ker.mpr (ctab_eq_one_of_char ρ g hg')
  · have h1 : ρ g = 1 := MonoidHom.mem_ker.mp hg
    change LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (ρ 1)
    rw [h1, map_one ρ]
  · have hg' : ρ.character g = ρ.character 1 := hg
    change ρ.character (h * g * h⁻¹) = ρ.character 1
    rw [char_conj]
    exact hg'

 

@[book "def:ctab-lift"]
def liftCharacterBook {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (ψ : G ⧸ N → ℂ) :
    G → ℂ :=
  fun g => ψ (QuotientGroup.mk g)

 

@[book "def:ctab-class-constants"]
noncomputable def classConstantBook {G : Type*} [Group G] (Ci Cj : ConjClasses G) (g : G) : ℕ :=
  Nat.card {p : G × G // ConjClasses.mk p.1 = Ci ∧ ConjClasses.mk p.2 = Cj ∧ p.1 * p.2 = g}

 

@[book "prop:ctab-commuting-pairs"]
theorem ctab_commuting_pairs (G : Type*) [Group G] [Finite G] :
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 5: Induction and reciprocity

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch05InductionReciprocity.lean) · 10 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on restriction and induction. It covers:

* the restriction of a representation and the induced class function;
* Frobenius reciprocity and the induction of a product;
* permutation characters, the rank of an action and doubly transitive actions;
* the norm of a permutation character;
* induced representations as spaces of functions.

Not stated here: the character of an induced representation, induction in steps, the induction
of the trivial character, the constituents of induced characters, doubly transitive actions and
irreducibility, degrees and abelian subgroups, and the theorems of Artin and Brauer. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RepresentationTheory.FiniteIndex
import Mathlib.Tactic.Group
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

 

open Representation Module
open scoped ComplexConjugate

namespace Math3.A8

 

@[book "def:indr-restriction"]
abbrev restrictBook {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) : Representation k H V :=
  ρ.comp H.subtype

 
theorem restrictBook_character {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) (h : H) :
    (restrictBook ρ H).character h = ρ.character h :=
  rfl

open scoped Classical in
 

@[book "def:indr-induced-character"]
noncomputable def inducedClassBook {G : Type*} [Group G] [Fintype G] (H : Subgroup G)
    (ψ : H → ℂ) : G → ℂ :=
  fun g => (Nat.card H : ℂ)⁻¹ * ∑ x : G, if hx : x⁻¹ * g * x ∈ H then ψ ⟨_, hx⟩ else 0

open scoped Classical in
 
theorem indr_sum_dite {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (F : G → ℂ) :
    ∑ y : G, (if hy : y ∈ H then ψ ⟨y, hy⟩ else 0) * F y = ∑ h : H, ψ h * F h := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ H)]
  have h0 : ∑ y : {x // ¬ x ∈ H}, (if hy : (y : G) ∈ H then ψ ⟨y, hy⟩ else 0) * F y = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [dite_eq_right_of_eq_false (eq_false y.2), zero_mul]
  rw [h0, add_zero]
  exact Fintype.sum_equiv (Equiv.refl _) _ _ fun y => by
    rw [dite_eq_left_of_eq_true (eq_true y.2), Equiv.refl_apply]

open scoped Classical in
 

@[book "thm:indr-frobenius-reciprocity"]
theorem indr_frobenius {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (φ : G → ℂ) (hφ : φ ∈ classFunctionBook G) :
    classInnerBook (inducedClassBook H ψ) φ = classInnerBook ψ (fun h => φ h) := by
  have hφ' : ∀ g h : G, φ (h * g * h⁻¹) = φ g := hφ
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let D : G → G → ℂ := fun x g => if hx : x⁻¹ * g * x ∈ H then ψ ⟨_, hx⟩ else 0
  have step : ∀ x : G, ∑ g : G, D x g * conj (φ g) = ∑ h : H, ψ h * conj (φ h) := by
    intro x
    let e : G ≃ G := ⟨fun g => x⁻¹ * g * x, fun y => x * y * x⁻¹, fun g => by group,
      fun y => by group⟩
    refine (Fintype.sum_equiv e _ _ fun g => ?_).trans (indr_sum_dite H ψ fun y => conj (φ y))
    congr 1
    change conj (φ g) = conj (φ (x⁻¹ * g * x))
    rw [← hφ' g x⁻¹, inv_inv]
  unfold classInnerBook inducedClassBook
  change (Nat.card G : ℂ)⁻¹ * ∑ g, ((Nat.card H : ℂ)⁻¹ * ∑ x, D x g) * conj (φ g) = _
  have e1 : ∑ g, ((Nat.card H : ℂ)⁻¹ * ∑ x, D x g) * conj (φ g) =
      (Nat.card H : ℂ)⁻¹ * ∑ x, ∑ g, D x g * conj (φ g) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [e1, Finset.sum_congr rfl fun x _ => step x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_eq_nat_card, mul_left_comm, inv_mul_cancel_left₀ hG]

open scoped Classical in
 

@[book "prop:indr-push-pull"]
theorem indr_push_pull {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ)
    (φ : G → ℂ) (hφ : φ ∈ classFunctionBook G) :
    inducedClassBook H (fun h => ψ h * φ h) = (fun g => inducedClassBook H ψ g * φ g) ∧
      inducedClassBook H (fun h => φ h) =
        (fun g => φ g * inducedClassBook H (fun _ => 1) g) := by
  have hφ' : ∀ g h : G, φ (h * g * h⁻¹) = φ g := hφ
  have key : ∀ ψ : H → ℂ,
      inducedClassBook H (fun h => ψ h * φ h) = fun g => inducedClassBook H ψ g * φ g := by
    intro ψ
    funext g
    unfold inducedClassBook
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have h1 : φ (x⁻¹ * g * x) = φ g := by
        have h2 := hφ' g x⁻¹
        rwa [inv_inv] at h2
      change ψ ⟨_, hx⟩ * φ (x⁻¹ * g * x) = ψ ⟨_, hx⟩ * φ g
      rw [h1]
    · rw [zero_mul]
  refine ⟨key ψ, ?_⟩
  funext g
  have h := congrFun (key fun _ => 1) g
  simp only [one_mul] at h
  rw [h, mul_comm]

 

@[book "def:indr-permutation-character"]
noncomputable def permCharacterBook (G X : Type*) [Group G] [MulAction G X] (g : G) : ℂ :=
  Nat.card (MulAction.fixedBy X g)

 

@[book "def:indr-rank"]
noncomputable def rankBook (G X : Type*) [Group G] [MulAction G X] : ℕ :=
  Nat.card (Quotient (MulAction.orbitRel G (X × X)))

 

@[book "def:indr-doubly-transitive"]
def IsDoublyTransitiveBook (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y x' y' : X, x ≠ y → x' ≠ y' → ∃ g : G, g • x = x' ∧ g • y = y'

 

@[book "prop:indr-rank"]
theorem indr_rank {G X : Type*} [Group G] [Fintype G] [MulAction G X] [Finite X] :
    classInnerBook (permCharacterBook G X) (permCharacterBook G X) = rankBook G X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hfix : ∀ g : G, Nat.card (MulAction.fixedBy (X × X) g) =
      Nat.card (MulAction.fixedBy X g) * Nat.card (MulAction.fixedBy X g) := fun g => by
    rw [← Nat.card_prod]
    refine Nat.card_congr
      { toFun := fun p => (⟨p.1.1, congrArg Prod.fst p.2⟩, ⟨p.1.2, congrArg Prod.snd p.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2 q.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun q => rfl }
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × X)
  simp only [Fintype.card_eq_nat_card, hfix] at hb
  unfold classInnerBook permCharacterBook rankBook
  simp only [map_natCast]
  rw [inv_mul_eq_iff_eq_mul₀ hG, mul_comm]
  exact_mod_cast hb

 

@[book "prop:indr-function-model"]
theorem indr_function_model {G : Type} [Group G] [Finite G] (H : Subgroup G) (A : Rep ℂ H) :
    (∀ f : G → A, f ∈ coindV H.subtype A.ρ ↔ ∀ (h : H) (x : G), f (h * x) = A.ρ h (f x)) ∧
      (∀ (g : G) (f : coindV H.subtype A.ρ) (x : G),
        (coind H.subtype A.ρ g f : G → A) x = (f : G → A) (x * g)) ∧
      Nonempty (Rep.ind H.subtype A ≅ Rep.coind H.subtype A) := by
  classical
  exact ⟨fun f => Iff.rfl, fun g f x => rfl, ⟨Rep.indCoindIso A⟩⟩

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 6: Mackey theory

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch06MackeyTheory.lean) · 7 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on Mackey theory and Clifford theory. It covers:

* double cosets and conjugate representations;
* the inertia group of a character of a normal subgroup;
* the Borel subgroup of `GL₂`, the Steinberg character, the principal series and cuspidal
  representations.

Not stated here: the size of a double coset, the Mackey formula, intertwining numbers, Mackey's
irreducibility criterion and its form for normal subgroups, Clifford's theorem and the Clifford
correspondence, restriction to a subgroup of index two, the little group method, the affine
group, the two double cosets of `GL₂`, the values of the Steinberg character, the principal series
and the irreducible characters of `GL₂`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Group
import Math3.A8.Ch05InductionReciprocity
import Math3.Core

 

open Representation Module

namespace Math3.A8

 

@[book "def:mck-double-coset"]
abbrev doubleCosetBook {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  DoubleCoset.doubleCoset g H K

 

@[book "def:mck-conjugate"]
noncomputable def conjugateRepBook {k G W : Type*} [CommSemiring k] [Group G] [AddCommMonoid W]
    [Module k W] {H : Subgroup G} (σ : Representation k H W) (s : G) :
    Representation k (H.map ((MulAut.conj s : G ≃* G) : G →* G)) W :=
  σ.comp ((MulAut.conj s).subgroupMap H).symm.toMonoidHom

 

noncomputable def conjugateClassBook {G : Type*} [Group G] {H : Subgroup G} (ψ : H → ℂ) (s : G) :
    H.map ((MulAut.conj s : G ≃* G) : G →* G) → ℂ :=
  fun x => ψ (((MulAut.conj s).subgroupMap H).symm x)

 

@[book "def:mck-inertia"]
def inertiaBook {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal) (θ : N → ℂ) :
    Subgroup G where
  carrier := {g | ∀ (n : G) (hn : n ∈ N), θ ⟨g * n * g⁻¹, hN.conj_mem n hn g⟩ = θ ⟨n, hn⟩}
  mul_mem' {a b} ha hb := by
    intro n hn
    have h1 := ha (b * n * b⁻¹) (hN.conj_mem n hn b)
    have h2 := hb n hn
    rw [← h2, ← h1]
    exact congrArg θ (Subtype.ext (by group))
  one_mem' := by
    intro n hn
    exact congrArg θ (Subtype.ext (by group))
  inv_mem' {a} ha := by
    intro n hn
    have h1 := ha (a⁻¹ * n * a⁻¹⁻¹) (hN.conj_mem n hn a⁻¹)
    rw [← h1]
    exact congrArg θ (Subtype.ext (by group))

 
abbrev GL2Book (F : Type*) [Field F] : Type _ :=
  Matrix.GeneralLinearGroup (Fin 2) F

 
def borelBook (F : Type*) [Field F] : Subgroup (GL2Book F) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    have ha' : (a : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := ha
    have hb' : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hb
    change ((a * b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha', hb']
    ring
  one_mem' := by
    change ((1 : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    have ha' : (a : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := ha
    change ((a⁻¹ : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [ha']

 
theorem borel_diag_ne_zero {F : Type*} [Field F] (b : borelBook F) :
    ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 ∧
      ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
  have hb : ((b : GL2Book F) : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := b.2
  have h1 := congrArg Matrix.det (b : GL2Book F).mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at h1
  have h2 := left_ne_zero_of_mul_eq_one h1
  rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at h2
  exact ⟨left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩

 

@[book "def:mck-steinberg"]
noncomputable def steinbergBook (F : Type*) [Field F] (g : GL2Book F) : ℂ :=
  permCharacterBook (GL2Book F) (GL2Book F ⧸ borelBook F) g - 1

 

@[book "def:mck-principal-series"]
noncomputable def principalSeriesBook (F : Type*) [Field F] [Fintype (GL2Book F)]
    (α β : Fˣ →* ℂˣ) : GL2Book F → ℂ :=
  inducedClassBook (borelBook F) fun b =>
    (α (Units.mk0 _ (borel_diag_ne_zero b).1) : ℂ) *
      (β (Units.mk0 _ (borel_diag_ne_zero b).2) : ℂ)

 

@[book "def:mck-cuspidal"]
def IsCuspidalBook {F V : Type*} [Field F] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL2Book F) V) : Prop :=
  ρ.IsIrreducible ∧
    ∀ v : V, (∀ u : GL2Book F, (u : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (u : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 → (u : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 →
        ρ u v = v) → v = 0

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 7: Burnside's theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch07BurnsidePaqb.lean) · 8 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on algebraic integers and Burnside's theorem. It covers:

* algebraic integers, the module test and the ring of algebraic integers;
* rational algebraic integers and the integrality of character values;
* groups of order `p ^ 2`;
* Frobenius groups.

Not stated here: the integrality of central characters, the divisibility of the order by the
degrees, groups of order `p ^ 3`, sums over primitive roots, the lemmas on Galois averages and on
averages of roots of unity, Burnside's class lemma, prime power classes, Burnside's `p^a q^b`
theorem and Frobenius's theorem on the kernel. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Math3.Core

 

open Polynomial

namespace Math3.A8

 

@[book "def:bpq-algebraic-integer"]
def IsAlgIntegerBook (α : ℂ) : Prop :=
  ∃ f : ℤ[X], f.Monic ∧ 1 ≤ f.natDegree ∧ aeval α f = 0

 
theorem isAlgIntegerBook_iff (α : ℂ) : IsAlgIntegerBook α ↔ IsIntegral ℤ α := by
  constructor
  · rintro ⟨f, hf, -, hα⟩
    exact ⟨f, hf, by rwa [← aeval_def]⟩
  · rintro ⟨f, hf, hα⟩
    refine ⟨f, hf, ?_, by rwa [aeval_def]⟩
    by_contra h
    have h0 : f.natDegree = 0 := by omega
    rw [hf.natDegree_eq_zero] at h0
    rw [h0, eval₂_one] at hα
    exact one_ne_zero hα

 

@[book "prop:bpq-module-criterion"]
theorem bpq_module_criterion (α : ℂ) :
    (IsAlgIntegerBook α ↔ (Algebra.adjoin ℤ {α}).toSubmodule.FG) ∧
      (IsAlgIntegerBook α ↔
        ∃ M : Submodule ℤ ℂ, M.FG ∧ (1 : ℂ) ∈ M ∧ ∀ m ∈ M, α * m ∈ M) := by
  rw [isAlgIntegerBook_iff]
  have h12 : IsIntegral ℤ α ↔ (Algebra.adjoin ℤ {α}).toSubmodule.FG :=
    ⟨fun h => h.fg_adjoin_singleton,
      fun h => IsIntegral.of_mem_of_fg _ h α (Algebra.self_mem_adjoin_singleton ℤ α)⟩
  refine ⟨h12, ⟨fun h => ⟨(Algebra.adjoin ℤ {α}).toSubmodule, h12.mp h,
    (Algebra.adjoin ℤ {α}).one_mem, fun m hm =>
      (Algebra.adjoin ℤ {α}).mul_mem (Algebra.self_mem_adjoin_singleton ℤ α) hm⟩, ?_⟩⟩
  rintro ⟨M, hfg, h1, hM⟩
  have hbot : M ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot ℤ).mp (h ▸ h1))
  exact isIntegral_of_smul_mem_submodule M hbot hfg α fun m hm => hM m hm

 

@[book "thm:bpq-ring"]
theorem bpq_ring :
    (∀ α β : ℂ, IsAlgIntegerBook α → IsAlgIntegerBook β →
      IsAlgIntegerBook (α + β) ∧ IsAlgIntegerBook (α * β) ∧ IsAlgIntegerBook (-α)) ∧
      ∃ S : Subring ℂ, ∀ x, x ∈ S ↔ IsAlgIntegerBook x := by
  simp only [isAlgIntegerBook_iff]
  exact ⟨fun α β ha hb => ⟨ha.add hb, ha.mul hb, ha.neg⟩,
    ⟨(integralClosure ℤ ℂ).toSubring, fun x => by
      rw [Subalgebra.mem_toSubring, mem_integralClosure_iff]⟩⟩

 

@[book "prop:bpq-rational"]
theorem bpq_rational (α : ℂ) (hα : IsAlgIntegerBook α) :
    (∃ p : ℤ[X], minpoly ℚ α = p.map (Int.castRingHom ℚ)) ∧
      ∀ q : ℚ, α = q → ∃ n : ℤ, α = n := by
  rw [isAlgIntegerBook_iff] at hα
  refine ⟨⟨minpoly ℤ α, ?_⟩, fun q hq => ?_⟩
  · rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα, algebraMap_int_eq]
  · have h1 : IsIntegral ℤ (algebraMap ℚ ℂ q) := by
      rw [eq_ratCast (algebraMap ℚ ℂ) q, ← hq]
      exact hα
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp h1)
    refine ⟨n, ?_⟩
    rw [hq, ← hn, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]

 

@[book "prop:bpq-character-values"]
theorem bpq_character_values {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G) :
    IsAlgIntegerBook (ρ.character g) ∧
      ∀ q : ℚ, ρ.character g = q → ∃ n : ℤ, ρ.character g = n := by
  have h := (isAlgIntegerBook_iff _).mpr (ρ.isIntegral_character g)
  exact ⟨h, (bpq_rational _ h).2⟩

 

@[book "cor:bpq-order-p2"]
theorem bpq_order_p2 {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a :=
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm

 

@[book "def:bpq-frobenius-group"]
def IsFrobeniusGroupBook (G : Type*) [Group G] (H : Subgroup G) : Prop :=
  Finite G ∧ H ≠ ⊥ ∧ H ≠ ⊤ ∧
    ∀ g : G, g ∉ H → H ⊓ H.map ((MulAut.conj g : G ≃* G) : G →* G) = ⊥

 

def frobeniusKernelBook {G : Type*} [Group G] (H : Subgroup G) : Set G :=
  {x | ∀ g : G, g⁻¹ * x * g ∉ H} ∪ {1}

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 8: the symmetric group

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch08SymmetricGroup.lean) · 7 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on the characters of the symmetric group. It covers:

* the order of a centralizer in `S_n`;
* Young diagrams, Young subgroups, tabloids and the Young permutation modules;
* the dominance order.

Not stated here: the number of the irreducible characters of `S_n`, dominance and conjugation, the
lemma on rows and columns, the double cosets of Young subgroups, the common constituent of
`ξ^λ` and `εξ^{λ'}`, the list of the irreducible characters, the trivial, sign and standard
characters, the triangular form of the permutation characters, their inner products, the
integrality of the characters and the characters of `A_n`. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.GroupTheory.Perm.Centralizer
import Math3.A8.Ch01RepresentationsModules
import Math3.A8.Ch05InductionReciprocity
import Math3.Core

 

open Nat

namespace Math3.A8

 

def zBook {m : ℕ} (lam : m.Partition) : ℕ :=
  ∏ i ∈ lam.parts.toFinset, i ^ lam.parts.count i * (lam.parts.count i)!

 

theorem zBook_partition {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    zBook σ.partition = (Fintype.card α - σ.cycleType.sum)! * σ.cycleType.prod *
      ∏ i ∈ σ.cycleType.toFinset, (σ.cycleType.count i)! := by
  unfold zBook
  rw [Finset.prod_mul_distrib, ← Finset.prod_multiset_count, Equiv.Perm.parts_partition,
    Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one, Equiv.Perm.sum_cycleType]
  have h1 : (1 : ℕ) ∉ σ.cycleType.toFinset := fun h => by
    have := Equiv.Perm.two_le_of_mem_cycleType (Multiset.mem_toFinset.mp h)
    omega
  have hsub : (σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).toFinset ⊆
      insert 1 σ.cycleType.toFinset := by
    intro i hi
    rw [Multiset.mem_toFinset, Multiset.mem_add] at hi
    rw [Finset.mem_insert, Multiset.mem_toFinset]
    rcases hi with hi | hi
    · exact Or.inr hi
    · exact Or.inl (Multiset.eq_of_mem_replicate hi)
  rw [Finset.prod_subset hsub (fun i _ hi => by
      rw [Multiset.count_eq_zero.mpr (fun h => hi (Multiset.mem_toFinset.mpr h)),
        Nat.factorial_zero]),
    Finset.prod_insert h1]
  have hc1 : (σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).count 1 =
      Fintype.card α - σ.support.card := by
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h => h1 (Multiset.mem_toFinset.mpr h)),
      Multiset.count_replicate_self, zero_add]
  have hci : ∀ i ∈ σ.cycleType.toFinset,
      ((σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1).count i)! =
        (σ.cycleType.count i)! := by
    intro i hi
    have hn : i ∉ Multiset.replicate (Fintype.card α - σ.support.card) 1 := by
      intro h
      rw [Multiset.eq_of_mem_replicate h] at hi
      exact h1 hi
    rw [Multiset.count_add, Multiset.count_eq_zero.mpr hn, add_zero]
  rw [hc1, Finset.prod_congr rfl hci]
  ring

 

@[book "prop:symr-centralizer-order"]
theorem symr_centralizer_order {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card (Subgroup.centralizer {σ}) = zBook σ.partition ∧
      Nat.card {τ : Equiv.Perm (Fin n) | IsConj σ τ} = n ! / zBook σ.partition := by
  rw [zBook_partition σ]
  refine ⟨Equiv.Perm.nat_card_centralizer (g := σ), ?_⟩
  rw [Equiv.Perm.card_isConj_eq (g := σ), Fintype.card_fin]

 

def partBook {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  (lam.parts.sort).reverse.getD (i - 1) 0

 

@[book "def:symr-young-diagram"]
def youngDiagramBook {n : ℕ} (lam : n.Partition) : Set (ℕ × ℕ) :=
  {b | 1 ≤ b.1 ∧ b.1 ≤ Multiset.card lam.parts ∧ 1 ≤ b.2 ∧ b.2 ≤ partBook lam b.1}

 
def partialSumBook {n : ℕ} (lam : n.Partition) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 i, partBook lam j

 

def rowOfBook {n : ℕ} (lam : n.Partition) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 (Multiset.card lam.parts)).filter fun j => partialSumBook lam j ≤ x).card + 1

 

@[book "def:symr-young-subgroup"]
def youngSubgroupBook {n : ℕ} (lam : n.Partition) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, rowOfBook lam (σ x) = rowOfBook lam x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm

 

abbrev fillingBook {n : ℕ} (lam : n.Partition) : Type :=
  youngDiagramBook lam ≃ Fin n

 
def rowEquivBook {n : ℕ} (lam : n.Partition) : Setoid (fillingBook lam) where
  r t s := ∀ x : Fin n, (t.symm x).1.1 = (s.symm x).1.1
  iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h1 h2 x => (h1 x).trans (h2 x)⟩

 

@[book "def:symr-tabloid"]
def tabloidBook {n : ℕ} (lam : n.Partition) : Type :=
  Quotient (rowEquivBook lam)

 
instance tabloidMulAction {n : ℕ} (lam : n.Partition) :
    MulAction (Equiv.Perm (Fin n)) (tabloidBook lam) where
  smul σ := Quotient.map' (fun t => t.trans σ) fun _ _ h x => h (σ.symm x)
  one_smul q := Quotient.inductionOn' q fun t => congrArg Quotient.mk'' (Equiv.trans_refl t)
  mul_smul σ τ q := Quotient.inductionOn' q fun t =>
    congrArg Quotient.mk'' (Equiv.trans_assoc t τ σ).symm

 

@[book "def:symr-permutation-module"]
noncomputable abbrev youngModuleBook {n : ℕ} (lam : n.Partition) :
    Representation ℂ (Equiv.Perm (Fin n)) (MonoidAlgebra ℂ (tabloidBook lam)) :=
  permutationRepBook ℂ (Equiv.Perm (Fin n)) (tabloidBook lam)

 
noncomputable def youngCharacterBook {n : ℕ} (lam : n.Partition) :
    Equiv.Perm (Fin n) → ℂ :=
  permCharacterBook (Equiv.Perm (Fin n)) (tabloidBook lam)

 

@[book "def:symr-dominance"]
def DominatesBook {n : ℕ} (mu lam : n.Partition) : Prop :=
  ∀ i, 1 ≤ i → partialSumBook lam i ≤ partialSumBook mu i

 
def StrictlyDominatesBook {n : ℕ} (mu lam : n.Partition) : Prop :=
  DominatesBook mu lam ∧ mu ≠ lam

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 9: Young tableaux

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch09YoungTableaux.lean) · 9 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on Young tableaux and the Specht modules. It covers:

* Young tableaux, standard tableaux, row groups and column groups;
* polytabloids and the Specht modules;
* Kostka numbers, hook lengths and border strips.

Not stated here: the action on polytabloids, the submodule theorem, the irreducibility of the
Specht modules, rational representations, dominance for tabloids, the Garnir relations, the
standard basis, the degree of `χ^λ`, the branching rule, the sum of the squares, Young's rule, the
hook length formula, the Murnaghan-Nakayama rule and the characters at an `n`-cycle. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Relation
import Math3.A8.Ch08SymmetricGroup
import Math3.Core

 

namespace Math3.A8

 

@[book "def:ytab-tableau"]
abbrev tableauBook {n : ℕ} (lam : n.Partition) : Type :=
  fillingBook lam

 

@[book "def:ytab-standard"]
def IsStandardBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) : Prop :=
  (∀ b c : youngDiagramBook lam, b.1.1 = c.1.1 → b.1.2 < c.1.2 → t b < t c) ∧
    ∀ b c : youngDiagramBook lam, b.1.2 = c.1.2 → b.1.1 < c.1.1 → t b < t c

 

def keepFibersBook {n : ℕ} (f : Fin n → ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, f (σ x) = f x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm

 

@[book "def:ytab-row-column-groups"]
def rowGroupBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    Subgroup (Equiv.Perm (Fin n)) :=
  keepFibersBook fun x => (t.symm x).1.1

 
def columnGroupBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    Subgroup (Equiv.Perm (Fin n)) :=
  keepFibersBook fun x => (t.symm x).1.2

open scoped Classical in
 

@[book "def:ytab-polytabloid"]
noncomputable def polytabloidBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    MonoidAlgebra ℂ (tabloidBook lam) :=
  ∑ q : columnGroupBook t, ((Equiv.Perm.sign (q : Equiv.Perm (Fin n)) : ℤ) : ℂ) •
    MonoidAlgebra.single (Quotient.mk'' (t.trans (q : Equiv.Perm (Fin n))) : tabloidBook lam) 1

 

@[book "def:ytab-specht"]
noncomputable def spechtBook {n : ℕ} (lam : n.Partition) :
    Submodule ℂ (MonoidAlgebra ℂ (tabloidBook lam)) :=
  Submodule.span ℂ (Set.range (polytabloidBook (lam := lam)))

 

@[book "def:ytab-kostka"]
noncomputable def kostkaBook {n : ℕ} (lam mu : n.Partition) : ℕ :=
  Nat.card {T : youngDiagramBook lam → ℕ //
    (∀ b, 1 ≤ T b) ∧ (∀ i, 1 ≤ i → Nat.card {b // T b = i} = partBook mu i) ∧
      (∀ b c : youngDiagramBook lam, b.1.1 = c.1.1 → b.1.2 < c.1.2 → T b ≤ T c) ∧
        ∀ b c : youngDiagramBook lam, b.1.2 = c.1.2 → b.1.1 < c.1.1 → T b < T c}

 
def conjPartBook {n : ℕ} (lam : n.Partition) (j : ℕ) : ℕ :=
  Multiset.card (lam.parts.filter fun a => j ≤ a)

 

def hookBook {n : ℕ} (lam : n.Partition) (i j : ℕ) : Set (ℕ × ℕ) :=
  {b | b ∈ youngDiagramBook lam ∧ ((b.1 = i ∧ j ≤ b.2) ∨ (b.2 = j ∧ i ≤ b.1))}

 

@[book "def:ytab-hook"]
def hookLengthBook {n : ℕ} (lam : n.Partition) (i j : ℕ) : ℕ :=
  (partBook lam i - j) + (conjPartBook lam j - i) + 1

 
def AdjacentBoxBook (b c : ℕ × ℕ) : Prop :=
  (b.1 = c.1 ∧ (b.2 + 1 = c.2 ∨ c.2 + 1 = b.2)) ∨ (b.2 = c.2 ∧ (b.1 + 1 = c.1 ∨ c.1 + 1 = b.1))

 

@[book "def:ytab-border-strip"]
def IsBorderStripBook {n m : ℕ} (lam : n.Partition) (nu : m.Partition) (γ : Set (ℕ × ℕ)) :
    Prop :=
  youngDiagramBook nu ⊆ youngDiagramBook lam ∧ γ = youngDiagramBook lam \ youngDiagramBook nu ∧
    γ.Nonempty ∧
      (∀ b ∈ γ, ∀ c ∈ γ, Relation.ReflTransGen (fun x y => x ∈ γ ∧ y ∈ γ ∧ AdjacentBoxBook x y)
        b c) ∧
        ¬∃ i j, (i, j) ∈ γ ∧ (i + 1, j) ∈ γ ∧ (i, j + 1) ∈ γ ∧ (i + 1, j + 1) ∈ γ

 
noncomputable def borderSizeBook (γ : Set (ℕ × ℕ)) : ℕ :=
  Nat.card γ

 
noncomputable def borderHeightBook (γ : Set (ℕ × ℕ)) : ℕ :=
  Nat.card (Prod.fst '' γ) - 1

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 10: the Frobenius-Schur indicator

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch10FrobeniusSchur.lean) · 5 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on real, complex and quaternionic representations. It covers:

* the real, complex and quaternionic types of an irreducible representation;
* the Frobenius-Schur indicator;
* real elements and real classes;
* the Schur index.

Not stated here: real characters and self-duality, the invariant forms, real forms and
quaternionic structures, the indicator theorem, the count of square roots, the involutions of
`S_n`, the count of real classes, groups of odd order and the real group algebra. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

 

namespace Math3.A8

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

 

@[book "def:fsi-type"]
def HasRealTypeBook (ρ : Representation ℂ G V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
    ∀ g i j, (LinearMap.toMatrix b b (ρ g) i j).im = 0

 
def HasComplexTypeBook (ρ : Representation ℂ G V) : Prop :=
  ∃ g, (ρ.character g).im ≠ 0

 
def HasQuaternionicTypeBook (ρ : Representation ℂ G V) : Prop :=
  (∀ g, (ρ.character g).im = 0) ∧ ¬ HasRealTypeBook ρ

 

@[book "def:fsi-indicator"]
noncomputable def indicatorBook [Fintype G] (χ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g, χ (g ^ 2)

 

@[book "def:fsi-real-class"]
def IsRealElementBook (g : G) : Prop :=
  IsConj g g⁻¹

 
def IsRealClassBook (c : ConjClasses G) : Prop :=
  ∀ g : G, ConjClasses.mk g = c → ConjClasses.mk g⁻¹ = c

 

@[book "def:fsi-schur-index"]
noncomputable def schurIndexBook (F : Subfield ℂ) (χ : G → ℂ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∃ (d : ℕ) (ρ : Representation F G (Fin d → F)),
    ∀ g, ((ρ.character g : F) : ℂ) = m * χ g}

end Math3.A8
```
-/

/-!
## A8 Representations of Finite Groups, Chapter 11: modular representations

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A8/Ch11ModularRepresentations.lean) · 5 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This file states the chapter on representations in characteristic `p`. It covers:

* `p`-regular elements and classes;
* Brauer characters and the reduction of a representation modulo `p`;
* the blocks of a group algebra.

Not stated here: the modules of `C_p` in characteristic `p`, groups of order a power of `p`,
Brauer's count of simple modules, the Brauer character of a reduction, the theorem of Brauer and
Nesbitt, the basis of Brauer characters, the decomposition matrix, the small decomposition
matrices, the coprime case, the Cartan matrix, Brauer reciprocity and the blocks of defect zero.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Math3.Core

 

namespace Math3.A8

 

@[book "def:modr-p-regular"]
def IsPRegularBook {G : Type*} [Group G] (p : ℕ) (g : G) : Prop :=
  ¬ p ∣ orderOf g

 
def IsPRegularClassBook {G : Type*} [Group G] (p : ℕ) (c : ConjClasses G) : Prop :=
  ∀ g : G, ConjClasses.mk g = c → IsPRegularBook p g

 

@[book "def:modr-brauer-character"]
noncomputable def brauerCharacterBook {G k V : Type*} [Group G] [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (p : ℕ) (ι : k → ℂ) (ρ : Representation k G V)
    (g : {g : G // IsPRegularBook p g}) : ℂ :=
  ((LinearMap.charpoly (ρ g)).roots.map ι).sum

 

@[book "def:modr-reduction"]
def reductionBook {G R F : Type*} [Group G] [CommRing R] [CommRing F] {d : ℕ} (θ : R →+* F)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) R) : G →* Matrix.GeneralLinearGroup (Fin d) F :=
  (Matrix.GeneralLinearGroup.map θ).comp ρ

 

def IsBlockIdempotentBook {k G : Type*} [Field k] [Group G] (f : MonoidAlgebra k G) : Prop :=
  f * f = f ∧ f ≠ 0 ∧ (∀ x, f * x = x * f) ∧
    ∀ e₁ e₂ : MonoidAlgebra k G, (∀ x, e₁ * x = x * e₁) → (∀ x, e₂ * x = x * e₂) →
      e₁ * e₁ = e₁ → e₂ * e₂ = e₂ → e₁ * e₂ = 0 → f = e₁ + e₂ → e₁ = 0 ∨ e₂ = 0

 

@[book "def:modr-block"]
noncomputable def blockBook {k G : Type*} [Field k] [Group G] (f : MonoidAlgebra k G)
    (_hf : IsBlockIdempotentBook f) : Submodule (MonoidAlgebra k G) (MonoidAlgebra k G) :=
  Submodule.span (MonoidAlgebra k G) {f}

end Math3.A8
```
-/
