import Math3.A2

/-!
# Advanced linear algebra — formal edition

An abstract vector space can be studied through its maps and its subspaces. Follow the passage from duality to canonical forms, then compare the extra structure provided by an inner product.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A2 Chapter 1: vector spaces over a field

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch01VectorSpaces.lean) · 22 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 1 of the volume A2.

* The field `ℤ/nℤ`, the inverse modulo `n` by the extended Euclidean algorithm, the
  characteristic of a field and the prime field.
* Independent families and bases, chains and Zorn's lemma, the existence of bases and the
  invariance of dimension, and two spaces with no countable basis.
* The space of linear maps, the free property of a basis and the dimension of `Hom(V, W)`.
* Restriction of scalars, the degree of an extension, the tower law and the size of a finite
  field.

The algorithm for the reduced row echelon form and the count of the subspaces of `F^n` over a
finite field are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Zorn
import Math3.Core

 

namespace Math3.A2

open Module Cardinal

 

 

@[book "thm:fld-fp-field"]
theorem zmod_isField_iff {n : ℕ} (hn : 2 ≤ n) : IsField (ZMod n) ↔ n.Prime := by
  constructor
  · intro h
    have : IsDomain (ZMod n) := h.isDomain
    rcases CharP.char_is_prime_or_zero (ZMod n) n with hp | h0
    · exact hp
    · omega
  · intro hp
    have := Fact.mk hp
    exact Field.toIsField (ZMod n)

 

@[book "alg:fld-inverse-mod-p"]
def fldInvLoop (r₀ r₁ : ℕ) (s₀ s₁ : ℤ) : ℕ × ℤ :=
  if r₁ = 0 then (r₀, s₀) else fldInvLoop r₁ (r₀ % r₁) s₁ (s₀ - (r₀ / r₁ : ℕ) * s₁)
termination_by r₁
decreasing_by exact Nat.mod_lt r₀ (by omega)

 

@[book "alg:fld-inverse-mod-p"]
def fldInvMod (n a : ℕ) : Option ℕ :=
  if (fldInvLoop n a 0 1).1 = 1 then some ((fldInvLoop n a 0 1).2 % n).toNat else none

 
theorem fldInvLoop_spec (n a r₁ : ℕ) :
    ∀ (r₀ : ℕ) (s₀ s₁ : ℤ), (n : ℤ) ∣ s₀ * a - r₀ → (n : ℤ) ∣ s₁ * a - r₁ →
      (fldInvLoop r₀ r₁ s₀ s₁).1 = Nat.gcd r₀ r₁ ∧
      (n : ℤ) ∣ (fldInvLoop r₀ r₁ s₀ s₁).2 * a - (fldInvLoop r₀ r₁ s₀ s₁).1 := by
  induction r₁ using Nat.strong_induction_on with
  | _ r₁ ih =>
    intro r₀ s₀ s₁ h₀ h₁
    rw [fldInvLoop]
    split_ifs with h
    · subst h
      exact ⟨(Nat.gcd_zero_right r₀).symm, h₀⟩
    · have hlt := Nat.mod_lt r₀ (Nat.pos_of_ne_zero h)
      have h3 : ((r₀ % r₁ : ℕ) : ℤ) + (r₀ / r₁ : ℕ) * r₁ = r₀ := by
        exact_mod_cast Nat.mod_add_div' r₀ r₁
      have h₂ : (n : ℤ) ∣ (s₀ - (r₀ / r₁ : ℕ) * s₁) * a - (r₀ % r₁ : ℕ) := by
        have e : (s₀ - (r₀ / r₁ : ℕ) * s₁) * a - (r₀ % r₁ : ℕ) =
            (s₀ * a - r₀) - (r₀ / r₁ : ℕ) * (s₁ * a - r₁) := by
          linear_combination (-1 : ℤ) * h3
        rw [e]
        exact dvd_sub h₀ (dvd_mul_of_dvd_right h₁ _)
      obtain ⟨g1, g2⟩ := ih (r₀ % r₁) hlt r₁ s₁ _ h₁ h₂
      refine ⟨?_, g2⟩
      rw [g1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

 

theorem fldInvMod_spec {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (∀ b, fldInvMod n a = some b → b < n ∧ (a : ZMod n) * b = 1) ∧
      (fldInvMod n a = none ↔ ¬IsUnit (a : ZMod n)) := by
  obtain ⟨g1, g2⟩ := fldInvLoop_spec n a a n 0 1 (by simp) (by simp)
  constructor
  · intro b hb
    rw [fldInvMod] at hb
    split_ifs at hb with h
    obtain rfl := Option.some.inj hb
    generalize fldInvLoop n a 0 1 = L at h g2 ⊢
    rw [h, Nat.cast_one] at g2
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs0 : 0 ≤ L.2 % n := Int.emod_nonneg _ hn0.ne'
    have hsn : L.2 % n < n := Int.emod_lt_of_pos _ hn0
    have hcast : (((L.2 % n).toNat : ℕ) : ZMod n) = (L.2 : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hs0, ZMod.intCast_mod]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 g2
    push_cast at hz
    refine ⟨by omega, ?_⟩
    rw [hcast, mul_comm]
    exact sub_eq_zero.1 hz
  · have hunit : IsUnit (a : ZMod n) ↔ Nat.gcd n a = 1 := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    rw [hunit, ← g1, fldInvMod]
    split_ifs with h <;> simp [h]

 

@[book "def:fld-characteristic"]
noncomputable abbrev fldChar (F : Type*) [Field F] : ℕ :=
  ringChar F

 

theorem fld_characteristic (F : Type*) [Field F] :
    (0 < ringChar F → IsLeast {m : ℕ | 0 < m ∧ (m : F) = 0} (ringChar F)) ∧
      (ringChar F = 0 ↔ ∀ m : ℕ, 0 < m → (m : F) ≠ 0) := by
  refine ⟨fun h => ⟨⟨h, ringChar.Nat.cast_ringChar⟩, fun m hm => ?_⟩, ⟨fun h m hm hm0 => ?_, ?_⟩⟩
  · exact Nat.le_of_dvd hm.1 ((ringChar.spec F m).1 hm.2)
  · rw [ringChar.spec, h, zero_dvd_iff] at hm0
    omega
  · intro h
    by_contra h0
    exact h _ (Nat.pos_of_ne_zero h0) ringChar.Nat.cast_ringChar

 

@[book "prop:fld-char-prime"]
theorem fld_char_prime (F : Type*) [Field F] :
    (ringChar F = 0 ∨ (ringChar F).Prime) ∧ ∀ a : F, ringChar F • a = 0 := by
  refine ⟨?_, fun a => by rw [nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]⟩
  rcases CharP.char_is_prime_or_zero F (ringChar F) with h | h
  · exact Or.inr h
  · exact Or.inl h

 

@[book "def:fld-prime-field"]
abbrev fldPrimeField (F : Type*) [Field F] : Subfield F :=
  ⊥

 

theorem fld_prime_field (F : Type*) [Field F] (x : F) :
    x ∈ (⊥ : Subfield F) ↔ ∃ m k : ℤ, (k : F) ≠ 0 ∧ x = m / k := by
  constructor
  · intro hx
    rw [← Subfield.closure_empty, Subfield.mem_closure_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [Subring.closure_empty, Subring.mem_bot] at hy hz
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    by_cases hk : (k : F) = 0
    · exact ⟨0, 1, by simp, by simp [hk]⟩
    · exact ⟨m, k, hk, rfl⟩
  · rintro ⟨m, k, -, rfl⟩
    exact div_mem (intCast_mem _ m) (intCast_mem _ k)

 

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

 

@[book "def:fld-family-independent"]
def FldIndependent (F : Type*) {ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : ι → V) : Prop :=
  ∀ c : ι →₀ F, (c.sum fun i a => a • v i) = 0 → c = 0

 
theorem fldIndependent_iff {ι : Type*} (v : ι → V) :
    FldIndependent F v ↔ LinearIndependent F v := by
  simp only [FldIndependent, linearIndependent_iff, Finsupp.linearCombination_apply]

 
@[book "def:fld-basis-family"]
def FldIsBasis (F : Type*) {ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : ι → V) : Prop :=
  LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤

 
theorem fldIsBasis_iff {ι : Type*} (v : ι → V) :
    FldIsBasis F v ↔ ∃ b : Basis ι F V, ⇑b = v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Basis.mk h1 h2.ge, Basis.coe_mk _ _⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndependent, b.span_eq⟩

 

@[book "prop:fld-sequences-no-countable-basis"]
theorem fld_sequences_no_countable_basis [Countable F] {ι : Type*} (b : Basis ι F (ℕ → F)) :
    ¬Countable ι := by
  classical
  intro hι
  have hc : Countable (ℕ → F) := b.repr.toEquiv.injective.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → F)
  obtain ⟨m, hm⟩ := hg fun n => if g n n = 0 then 1 else 0
  have := congrFun hm m
  by_cases h : g m m = 0 <;> simp [h] at this

 

 

@[book "def:fld-chain"]
def FldChain {P : Type*} [PartialOrder P] (C : Set P) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

 
theorem fld_chain {P : Type*} [PartialOrder P] (C : Set P) :
    IsChain (· ≤ ·) C ↔ FldChain C := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy.le
    · exact h hx hy hxy
  · exact fun h x hx y hy _ => h x hx y hy

 

@[book "thm:fld-zorn"]
theorem fld_zorn {P : Type*} [PartialOrder P]
    (h : ∀ C : Set P, IsChain (· ≤ ·) C → ∃ u, ∀ x ∈ C, x ≤ u) : ∃ m : P, IsMax m :=
  zorn_le fun C hC => let ⟨u, hu⟩ := h C hC; ⟨u, fun x hx => hu x hx⟩

 

@[book "thm:fld-basis-exists"]
theorem fld_basis_exists (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    (∀ S : Set V, LinearIndepOn F id S →
      ∃ B, S ⊆ B ∧ LinearIndepOn F id B ∧ Submodule.span F B = ⊤) ∧
    (∀ T : Set V, Submodule.span F T = ⊤ →
      ∃ B ⊆ T, LinearIndepOn F id B ∧ Submodule.span F B = ⊤) ∧
    Nonempty (Basis (Basis.ofVectorSpaceIndex F V) F V) := by
  refine ⟨fun S hS => ?_, fun T hT => ?_, ⟨Basis.ofVectorSpace F V⟩⟩
  · obtain ⟨B, -, hSB, hsp, hB⟩ := exists_linearIndepOn_id_extension hS (Set.subset_univ S)
    exact ⟨B, hSB, hB, eq_top_iff.2 fun x _ => hsp (Set.mem_univ x)⟩
  · obtain ⟨B, hBT, hsp, hB⟩ := exists_linearIndependent F T
    exact ⟨B, hBT, hB, hsp.trans hT⟩

 
@[book "thm:fld-dimension-invariant"]
theorem fld_dimension_invariant {ι ι' : Type*} (b : Basis ι F V) (b' : Basis ι' F V) :
    Nonempty (ι ≃ ι') :=
  lift_mk_eq'.1 (mk_eq_mk_of_basis b b')

 
@[book "prop:fld-r-over-q"]
theorem fld_r_over_q {ι : Type*} (b : Basis ι ℚ ℝ) : Uncountable ι := by
  by_contra h
  rw [not_uncountable_iff] at h
  have : Countable ℝ := b.repr.toEquiv.injective.countable
  exact not_countable this

 

 

@[book "def:fld-hom-space"]
abbrev FldHom (F V W : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] : Type _ :=
  V →ₗ[F] W

 
theorem fld_hom_space (S T : V →ₗ[F] W) (c : F) (v : V) :
    (S + T) v = S v + T v ∧ (c • T) v = c • T v :=
  ⟨rfl, rfl⟩

 

@[book "thm:fld-free-on-basis"]
theorem fld_free_on_basis {ι : Type*} (b : Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i :=
  ⟨b.constr F w, fun i => b.constr_basis F w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩

 

@[book "prop:fld-dim-hom"]
theorem fld_dim_hom [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V →ₗ[F] W) = finrank F V * finrank F W :=
  Module.finrank_linearMap F F V W

 

 

@[book "def:fld-restriction-of-scalars"]
abbrev FldRestrict (F K V : Type*) [Field F] [Field K] [Algebra F K] [AddCommGroup V]
    [Module K V] : Type _ :=
  RestrictScalars F K V

 

theorem fld_restriction_of_scalars (F K V : Type*) [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] (c : F) (v : RestrictScalars F K V) :
    c • v = (RestrictScalars.addEquiv F K V).symm
      (algebraMap F K c • RestrictScalars.addEquiv F K V v) :=
  rfl

 
@[book "def:fld-extension-degree"]
noncomputable def fldDegree (F K : Type*) [Field F] [Field K] [Algebra F K] : Cardinal :=
  Module.rank F K

 
theorem fldDegree_lt_aleph0 (F K : Type*) [Field F] [Field K] [Algebra F K] :
    fldDegree F K < ℵ₀ ↔ FiniteDimensional F K :=
  Module.rank_lt_aleph0_iff

 

@[book "thm:fld-tower"]
theorem fld_tower {K : Type*} [Field K] [Algebra F K] [Module K W] [IsScalarTower F K W]
    {ι κ : Type*} (a : Basis ι F K) (v : Basis κ K W) :
    (∀ i j, a.smulTower v (i, j) = a i • v j) ∧ finrank F W = finrank F K * finrank K W :=
  ⟨fun i j => a.smulTower_apply v (i, j), (Module.finrank_mul_finrank F K W).symm⟩

 

@[book "prop:fld-finite-field-size"]
theorem fld_finite_field_size (F : Type*) [Field F] [Fintype F] :
    (ringChar F).Prime ∧ ∃ n : ℕ, 0 < n ∧ Fintype.card F = ringChar F ^ n := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  exact ⟨hp, n, n.pos, hn⟩

end Math3.A2
```
-/

/-!
## A2 Chapter 2: quotient spaces

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch02Quotients.lean) · 18 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 2 of the volume A2.

* Cosets of a subspace, equal cosets, and the operations on cosets.
* The quotient space and the quotient map, a basis and the dimension of a quotient.
* Maps out of a quotient and the three isomorphism theorems, and the subspaces of a quotient.
* Codimension, and the polynomials modulo a polynomial `p`.
* Exact sequences, the splitting of a short exact sequence, and the dimensions in it.

The normal form modulo a subspace, which needs the reduced row echelon form, is not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.AdjoinRoot
import Math3.Core

 

namespace Math3.A2

open Module Submodule LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 
@[book "def:quo-coset"]
def quoCoset (W : Submodule F V) (v : V) : Set V :=
  {u | ∃ w ∈ W, u = v + w}

theorem mem_quoCoset {W : Submodule F V} {v x : V} : x ∈ quoCoset W v ↔ x - v ∈ W := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨x - v, h, (add_sub_cancel v x).symm⟩

theorem quoCoset_eq_iff {W : Submodule F V} {u v : V} :
    quoCoset W u = quoCoset W v ↔ u - v ∈ W := by
  constructor
  · intro h
    have hu : u ∈ quoCoset W u := mem_quoCoset.2 (by simp)
    rw [h] at hu
    exact mem_quoCoset.1 hu
  · intro h
    ext x
    rw [mem_quoCoset, mem_quoCoset]
    constructor
    · intro hx
      have e : x - v = (x - u) + (u - v) := by abel
      rw [e]
      exact add_mem hx h
    · intro hx
      have e : x - u = (x - v) - (u - v) := by abel
      rw [e]
      exact sub_mem hx h

 

@[book "prop:quo-coset-equal"]
theorem quo_coset_equal (W : Submodule F V) (u v : V) :
    (quoCoset W u = quoCoset W v ↔ u ∈ quoCoset W v) ∧ (u ∈ quoCoset W v ↔ u - v ∈ W) ∧
      (quoCoset W u = quoCoset W v ∨ Disjoint (quoCoset W u) (quoCoset W v)) ∧
      u ∈ quoCoset W u := by
  refine ⟨by rw [quoCoset_eq_iff, mem_quoCoset], mem_quoCoset, ?_, mem_quoCoset.2 (by simp)⟩
  by_cases h : u - v ∈ W
  · exact Or.inl (quoCoset_eq_iff.2 h)
  · refine Or.inr (Set.disjoint_left.2 fun x hu hv => h ?_)
    have e : u - v = (x - v) - (x - u) := by abel
    rw [e]
    exact sub_mem (mem_quoCoset.1 hv) (mem_quoCoset.1 hu)

 

@[book "prop:quo-well-defined"]
theorem quo_well_defined (W : Submodule F V) {u u' v v' : V}
    (hu : quoCoset W u = quoCoset W u') (hv : quoCoset W v = quoCoset W v') (c : F) :
    quoCoset W (u + v) = quoCoset W (u' + v') ∧ quoCoset W (c • u) = quoCoset W (c • u') := by
  rw [quoCoset_eq_iff] at hu hv ⊢
  rw [quoCoset_eq_iff, ← smul_sub]
  refine ⟨?_, W.smul_mem c hu⟩
  have e : u + v - (u' + v') = (u - u') + (v - v') := by abel
  rw [e]
  exact add_mem hu hv

 

 

@[book "def:quo-quotient-space"]
abbrev QuoSpace (W : Submodule F V) : Type _ :=
  V ⧸ W

 

theorem quo_quotient_space (W : Submodule F V) (u v : V) (c : F) :
    ((Submodule.Quotient.mk u : V ⧸ W) = Submodule.Quotient.mk v ↔ quoCoset W u = quoCoset W v) ∧
      (Submodule.Quotient.mk u + Submodule.Quotient.mk v : V ⧸ W) = Submodule.Quotient.mk (u + v) ∧
      (c • Submodule.Quotient.mk u : V ⧸ W) = Submodule.Quotient.mk (c • u) := by
  refine ⟨by rw [Submodule.Quotient.eq, quoCoset_eq_iff], rfl, rfl⟩

 

@[book "def:quo-quotient-map"]
abbrev quoMap (W : Submodule F V) : V →ₗ[F] V ⧸ W :=
  W.mkQ

 
theorem quo_quotient_map (W : Submodule F V) :
    (∀ v, W.mkQ v = Submodule.Quotient.mk v) ∧ Function.Surjective W.mkQ ∧ ker W.mkQ = W :=
  ⟨fun _ => rfl, W.mkQ_surjective, W.ker_mkQ⟩

 

@[book "thm:quo-dimension"]
theorem quo_dimension_basis {W C : Submodule F V} (h : IsCompl W C) {κ : Type*}
    (b : Basis κ F C) : ∃ b' : Basis κ F (V ⧸ W), ∀ k, b' k = W.mkQ (b k) :=
  ⟨b.map (quotientEquivOfIsCompl W C h).symm, fun k => by
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
    exact (quotientEquivOfIsCompl_apply_mk_right h (b k)).symm⟩

 
@[book "thm:quo-dimension"]
theorem quo_dimension [FiniteDimensional F V] (W : Submodule F V) :
    finrank F (V ⧸ W) = finrank F V - finrank F W := by
  have := W.finrank_quotient_add_finrank
  omega

 

 

@[book "thm:quo-universal"]
theorem quo_universal {U : Type*} [AddCommGroup U] [Module F U] (W : Submodule F V)
    (T : V →ₗ[F] U) (h : W ≤ ker T) : ∃! T' : (V ⧸ W) →ₗ[F] U, T' ∘ₗ W.mkQ = T :=
  ⟨W.liftQ T h, W.liftQ_mkQ T h,
    fun _ hT => linearMap_qext _ (hT.trans (W.liftQ_mkQ T h).symm)⟩

 

@[book "thm:quo-first-isomorphism"]
theorem quo_first_isomorphism {U : Type*} [AddCommGroup U] [Module F U] (T : V →ₗ[F] U) :
    ∃ e : (V ⧸ ker T) ≃ₗ[F] range T, ∀ v, (e (Submodule.Quotient.mk v) : U) = T v :=
  ⟨T.quotKerEquivRange, T.quotKerEquivRange_apply_mk⟩

 

@[book "thm:quo-second-isomorphism"]
theorem quo_second_isomorphism (U W : Submodule F V) :
    ∃ e : (U ⧸ (U ⊓ W).comap U.subtype) ≃ₗ[F] ((U ⊔ W : Submodule F V) ⧸ W.comap (U ⊔ W).subtype),
      ∀ u : U, e (Submodule.Quotient.mk u) = Submodule.Quotient.mk ⟨u, mem_sup_left u.2⟩ :=
  ⟨quotientInfEquivSupQuotient U W, fun u => quotientInfEquivSupQuotient_apply_mk U W u⟩

 

@[book "thm:quo-third-isomorphism"]
theorem quo_third_isomorphism {U W : Submodule F V} (h : U ≤ W) :
    ∃ e : ((V ⧸ U) ⧸ W.map U.mkQ) ≃ₗ[F] V ⧸ W,
      ∀ v, e (Submodule.Quotient.mk (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v :=
  ⟨quotientQuotientEquivQuotient U W h, fun _ => rfl⟩

 

@[book "thm:quo-correspondence"]
theorem quo_correspondence (U : Submodule F V) :
    (∀ W, U ≤ W → (W.map U.mkQ).comap U.mkQ = W) ∧
      (∀ S : Submodule F (V ⧸ U), U ≤ S.comap U.mkQ ∧ (S.comap U.mkQ).map U.mkQ = S) ∧
      Monotone (fun W : Submodule F V => W.map U.mkQ) ∧
      Monotone (fun S : Submodule F (V ⧸ U) => S.comap U.mkQ) := by
  refine ⟨fun W h => by rw [comap_map_mkQ, sup_eq_right.2 h], fun S => ⟨?_, ?_⟩,
    fun _ _ h => map_mono h, fun _ _ h => comap_mono h⟩
  · intro x hx
    rw [mem_comap, mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hx]
    exact S.zero_mem
  · exact map_comap_eq_of_surjective U.mkQ_surjective S

 

 
@[book "def:quo-codimension"]
noncomputable def quoCodim (W : Submodule F V) : Cardinal :=
  Module.rank F (V ⧸ W)

 
theorem quoCodim_eq [FiniteDimensional F V] (W : Submodule F V) :
    quoCodim W = (finrank F V - finrank F W : ℕ) := by
  rw [quoCodim, ← Module.finrank_eq_rank, quo_dimension]

open Polynomial in
 

@[book "prop:quo-polys-mod-p"]
theorem quo_polys_mod_p {p : F[X]} (hp : p ≠ 0) :
    (∃ b : Basis (Fin p.natDegree) F (AdjoinRoot p), ∀ i, b i = AdjoinRoot.root p ^ (i : ℕ)) ∧
      finrank F (AdjoinRoot p) = p.natDegree := by
  refine ⟨⟨(AdjoinRoot.powerBasis hp).basis.reindex (finCongr (AdjoinRoot.powerBasis_dim hp)),
    fun i => ?_⟩, (AdjoinRoot.powerBasis hp).finrank.trans (AdjoinRoot.powerBasis_dim hp)⟩
  simp [Basis.reindex_apply, PowerBasis.coe_basis]

 

 

@[book "def:quo-exact-sequence"]
def QuoShortExact {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (f : U →ₗ[F] V) (g : V →ₗ[F] W) : Prop :=
  Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g

 
theorem quoShortExact_iff {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W]
    [Module F W] (f : U →ₗ[F] V) (g : V →ₗ[F] W) :
    QuoShortExact f g ↔ ker f = ⊥ ∧ range f = ker g ∧ range g = ⊤ :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨ker_eq_bot.2 h1, (exact_iff.1 h2).symm, range_eq_top.2 h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨ker_eq_bot.1 h1, exact_iff.2 h2.symm, range_eq_top.1 h3⟩⟩

 

@[book "prop:quo-split"]
theorem quo_split {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    {f : U →ₗ[F] V} {g : V →ₗ[F] W} (h : QuoShortExact f g) :
    ∃ s : W →ₗ[F] V, g ∘ₗ s = LinearMap.id ∧ IsCompl (range f) (range s) ∧
      Nonempty (V ≃ₗ[F] U × W) := by
  obtain ⟨hf, hfg, hg⟩ := h
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective (range_eq_top.2 hg)
  have hs' : ∀ w, g (s w) = w := fun w => LinearMap.congr_fun hs w
  have hc : IsCompl (range f) (range s) := by
    rw [← exact_iff.1 hfg]
    constructor
    · rw [disjoint_def]
      intro x hx hx'
      obtain ⟨w, rfl⟩ := mem_range.1 hx'
      rw [mem_ker, hs'] at hx
      rw [hx, map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      rw [← sub_add_cancel v (s (g v))]
      exact add_mem_sup (by rw [mem_ker, map_sub, hs', sub_self]) (mem_range_self s (g v))
  have hsi : Function.Injective s := Function.LeftInverse.injective hs'
  exact ⟨s, hs, hc, ⟨(prodEquivOfIsCompl _ _ hc).symm ≪≫ₗ
    LinearEquiv.prodCongr (LinearEquiv.ofInjective f hf).symm (LinearEquiv.ofInjective s hsi).symm⟩⟩

 

@[book "cor:quo-alternating-sum"]
theorem quo_alternating_sum {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W]
    [Module F W] [FiniteDimensional F V] {f : U →ₗ[F] V} {g : V →ₗ[F] W}
    (h : QuoShortExact f g) : finrank F V = finrank F U + finrank F W := by
  obtain ⟨hf, hfg, hg⟩ := h
  have := LinearMap.finrank_range_add_finrank_ker g
  rw [range_eq_top.2 hg, finrank_top, exact_iff.1 hfg, finrank_range_of_inj hf] at this
  omega

end Math3.A2
```
-/

/-!
## A2 Chapter 3: duality

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch03Duality.lean) · 22 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 3 of the volume A2.

* Linear functionals and the dual space, the dual basis and the expansions in it.
* The evaluation map into the double dual: it is one to one, it is onto in finite dimension, and
  it is not onto in infinite dimension.
* Annihilators, their dimension, and the match of the subspaces of `V` and of `V*`.
* The dual map, its matrix, its rules, its kernel and its rank, and row rank equals column rank.
* Hyperplanes as kernels of functionals, the Lagrange basis and Lagrange interpolation.

The dual basis of a basis of `F^n` by row reduction, the uniqueness of the trace and the
algorithm for the Lagrange basis are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Rank
import Math3.Core

 

universe u

namespace Math3.A2

open Module Submodule LinearMap
open scoped Matrix

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

 

 

@[book "def:dual-functional"]
abbrev DualFunctional (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  V →ₗ[F] F

 
theorem dual_functional (φ : Dual F V) (a b : F) (u v : V) :
    φ (a • u + b • v) = a * φ u + b * φ v := by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

 

@[book "def:dual-space"]
abbrev DualSpace (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  Dual F V

 
theorem dual_space : DualSpace F V = DualFunctional F V :=
  rfl

 

@[book "def:dual-basis"]
noncomputable abbrev dualBasisOf {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι F V) :
    Basis ι F (Dual F V) :=
  b.dualBasis

 
theorem dual_basis_delta {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι F V) (i j : ι) :
    b.dualBasis i (b j) = if j = i then 1 else 0 :=
  b.dualBasis_apply_self i j

 

@[book "thm:dual-basis"]
theorem dual_basis_expansions {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι F V)
    (φ : Dual F V) (v : V) :
    φ = ∑ i, φ (b i) • b.dualBasis i ∧ v = ∑ i, b.dualBasis i v • b i ∧
      finrank F (Dual F V) = finrank F V := by
  refine ⟨?_, ?_, (finrank_eq_card_basis b.dualBasis).trans (finrank_eq_card_basis b).symm⟩
  · have := b.dualBasis.sum_repr φ
    simp only [Basis.dualBasis_repr] at this
    exact this.symm
  · have := b.sum_repr v
    simp only [← Basis.dualBasis_apply] at this
    exact this.symm

 

 

@[book "def:dual-evaluation-map"]
abbrev dualEval (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    V →ₗ[F] Dual F (Dual F V) :=
  Dual.eval F V

 
theorem dual_evaluation_map (v : V) (φ : Dual F V) : Dual.eval F V v φ = φ v :=
  rfl

 

@[book "prop:dual-evaluation-injective"]
theorem dual_evaluation_injective :
    Function.Injective (Dual.eval F V) ∧ ∀ v : V, v ≠ 0 → ∃ φ : Dual F V, φ v ≠ 0 := by
  refine ⟨Module.eval_apply_injective F, fun v hv => ?_⟩
  by_contra h
  exact hv ((Module.forall_dual_apply_eq_zero_iff F v).1 fun φ => by_contra fun hφ => h ⟨φ, hφ⟩)

 
@[book "thm:dual-double-dual"]
theorem dual_double_dual [FiniteDimensional F V] : Function.Bijective (Dual.eval F V) :=
  Module.bijective_dual_eval F V

 

@[book "prop:dual-double-dual-infinite"]
theorem dual_double_dual_infinite {K U : Type u} [Field K] [AddCommGroup U] [Module K U]
    (h : ¬FiniteDimensional K U) : ¬Function.Surjective (Dual.eval K U) := by
  intro hs
  have h0 : Cardinal.aleph0 ≤ Module.rank K U :=
    not_lt.1 fun h' => h (Module.rank_lt_aleph0_iff.1 h')
  let e := LinearEquiv.ofBijective (Dual.eval K U) ⟨Module.eval_apply_injective K, hs⟩
  have h1 := rank_lt_rank_dual h0
  have h2 := rank_lt_rank_dual (h0.trans h1.le)
  rw [← e.rank_eq] at h2
  exact (h1.trans h2).false

 

 

@[book "def:dual-annihilator"]
abbrev dualAnn (U : Submodule F V) : Submodule F (Dual F V) :=
  U.dualAnnihilator

 
theorem dual_annihilator (U : Submodule F V) (φ : Dual F V) :
    φ ∈ U.dualAnnihilator ↔ ∀ w ∈ U, φ w = 0 :=
  U.mem_dualAnnihilator φ

 

@[book "thm:dual-annihilator-dimension"]
theorem dual_quotient_annihilator (U : Submodule F V) :
    ∃ e : Dual F (V ⧸ U) ≃ₗ[F] U.dualAnnihilator,
      ∀ ψ v, (e ψ : Dual F V) v = ψ (Submodule.Quotient.mk v) :=
  ⟨U.dualQuotEquivDualAnnihilator, U.dualQuotEquivDualAnnihilator_apply⟩

 
@[book "thm:dual-annihilator-dimension"]
theorem dual_annihilator_dimension [FiniteDimensional F V] (U : Submodule F V) :
    finrank F U + finrank F U.dualAnnihilator = finrank F V :=
  Subspace.finrank_add_finrank_dualAnnihilator_eq U

 

@[book "prop:dual-annihilator-match"]
theorem dual_annihilator_match [FiniteDimensional F V] :
    (∀ U : Submodule F V, U.dualAnnihilator.dualCoannihilator = U) ∧
    (∀ S : Submodule F (Dual F V), S.dualCoannihilator.dualAnnihilator = S) ∧
    (∀ U₁ U₂ : Submodule F V, U₁ ≤ U₂ → U₂.dualAnnihilator ≤ U₁.dualAnnihilator) ∧
    (∀ U : Submodule F V, finrank F U.dualAnnihilator = finrank F V - finrank F U) ∧
    (∀ U₁ U₂ : Submodule F V,
      (U₁ ⊔ U₂).dualAnnihilator = U₁.dualAnnihilator ⊓ U₂.dualAnnihilator) ∧
    ∀ U₁ U₂ : Submodule F V,
      (U₁ ⊓ U₂).dualAnnihilator = U₁.dualAnnihilator ⊔ U₂.dualAnnihilator := by
  refine ⟨fun U => Subspace.dualAnnihilator_dualCoannihilator_eq,
    fun S => Subspace.dualCoannihilator_dualAnnihilator_eq, fun _ _ h => dualAnnihilator_anti h,
    fun U => ?_, dualAnnihilator_sup_eq, Subspace.dualAnnihilator_inf_eq⟩
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  omega

 

 

@[book "def:dual-map"]
abbrev dualMapOf (T : V →ₗ[F] W) : Dual F W →ₗ[F] Dual F V :=
  T.dualMap

 
theorem dual_map (T : V →ₗ[F] W) (ψ : Dual F W) (v : V) : T.dualMap ψ v = ψ (T v) :=
  rfl

 

@[book "thm:dual-map-matrix"]
theorem dual_map_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι F V) (c : Basis κ F W) (T : V →ₗ[F] W) :
    toMatrix c.dualBasis b.dualBasis T.dualMap = (toMatrix b c T)ᵀ := by
  rw [dualMap_def, toMatrix_transpose]

 

@[book "prop:dual-map-rules"]
theorem dual_map_rules {U : Type*} [AddCommGroup U] [Module F U] (T : U →ₗ[F] V)
    (S : V →ₗ[F] W) (e : V ≃ₗ[F] W) :
    (S ∘ₗ T).dualMap = T.dualMap ∘ₗ S.dualMap ∧ (LinearMap.id : V →ₗ[F] V).dualMap = .id ∧
      (e.dualMap : Dual F W →ₗ[F] Dual F V) = (e : V →ₗ[F] W).dualMap ∧
      e.symm.dualMap = e.dualMap.symm :=
  ⟨rfl, dualMap_id, rfl, rfl⟩

 
@[book "prop:dual-map-kernel"]
theorem dual_map_kernel (T : V →ₗ[F] W) : ker T.dualMap = (range T).dualAnnihilator :=
  ker_dualMap_eq_dualAnnihilator_range T

 

@[book "thm:dual-map-rank"]
theorem dual_map_rank [FiniteDimensional F V] [FiniteDimensional F W] (T : V →ₗ[F] W) :
    range T.dualMap = (ker T).dualAnnihilator ∧
      finrank F (range T.dualMap) = finrank F (range T) :=
  ⟨range_dualMap_eq_dualAnnihilator_ker T, finrank_range_dualMap_eq_finrank_range T⟩

 

@[book "cor:dual-row-rank"]
theorem dual_row_rank {m n : Type*} [Finite m] [Finite n] (A : Matrix m n F) :
    finrank F (span F (Set.range A)) = finrank F (span F (Set.range Aᵀ)) := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact A.rank_eq_finrank_span_row.symm.trans A.rank_eq_finrank_span_cols

 

 

@[book "prop:dual-hyperplane"]
theorem dual_hyperplane (H : Submodule F V) :
    (∃ φ : Dual F V, φ ≠ 0 ∧ ker φ = H) ↔ finrank F (V ⧸ H) = 1 := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have htop : range φ = ⊤ := by
      rcases Ideal.eq_bot_or_top (range φ) with h | h
      · exact absurd (range_eq_bot.1 h) hφ
      · exact h
    rw [φ.quotKerEquivRange.finrank_eq, htop, finrank_top, finrank_self]
  · intro h
    have : FiniteDimensional F (V ⧸ H) := Module.finite_of_finrank_eq_succ h
    let e : (V ⧸ H) ≃ₗ[F] F := LinearEquiv.ofFinrankEq _ _ (by rw [h, finrank_self])
    refine ⟨e.toLinearMap ∘ₗ H.mkQ, fun h0 => ?_, ?_⟩
    · have : Nontrivial (V ⧸ H) := Module.nontrivial_of_finrank_eq_succ h
      obtain ⟨x, hx⟩ := exists_ne (0 : V ⧸ H)
      obtain ⟨v, rfl⟩ := H.mkQ_surjective x
      exact hx (e.map_eq_zero_iff.1 (LinearMap.congr_fun h0 v))
    · rw [LinearEquiv.ker_comp, ker_mkQ]

open Polynomial Finset in
 

@[book "def:dual-lagrange-basis"]
noncomputable abbrev dualLagrange {n : ℕ} (t : Fin (n + 1) → F) (i : Fin (n + 1)) : F[X] :=
  Lagrange.basis univ t i

open Polynomial Finset in
 
theorem dual_lagrange_basis {n : ℕ} {t : Fin (n + 1) → F} (ht : Function.Injective t)
    (i j : Fin (n + 1)) : (Lagrange.basis univ t i).eval (t j) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Lagrange.eval_basis_self ht.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne h (mem_univ j)

open Polynomial Finset in
 

@[book "prop:dual-lagrange"]
theorem dual_lagrange {n : ℕ} {t : Fin (n + 1) → F} (ht : Function.Injective t) {p : F[X]}
    (hp : p.degree ≤ n) : p = Lagrange.interpolate univ t (fun i => p.eval (t i)) := by
  refine Lagrange.eq_interpolate ht.injOn (hp.trans_lt ?_)
  rw [card_univ, Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_self n

end Math3.A2
```
-/

/-!
## A2 Chapter 4: invariant subspaces

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch04Invariant.lean) · 16 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 4 of the volume A2.

* Direct sums of a family of subspaces, the tests for a direct sum, and the external direct sum.
* Complements and projections, and the match of projections with pairs of complements.
* Invariant subspaces, invariant lines, restrictions, sums and intersections.
* The quotient operator, the determinant of a block triangular matrix and the factors of the
  characteristic polynomial.
* Commuting operators keep the kernel, the image and the eigenspaces of each other.

The block form of the matrix of an operator, the flags and the triangularization, the
orthogonal projections, the families of projections, the invariant subspace of a vector, the
common eigenvector and the simultaneous triangularization and diagonalization are not stated
here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Projection
import Math3.Core

 

namespace Math3.A2

open Module Submodule LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "def:inv-direct-sum-family"]
def InvDirect {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) : Prop :=
  Function.Injective (DFinsupp.lsum ℕ fun i => (Vs i).subtype)

 
theorem inv_direct_sum_family {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) :
    iSupIndep Vs ↔ InvDirect Vs :=
  iSupIndep_iff_dfinsupp_lsum_injective Vs

 

theorem inv_direct_sum_many {ι : Type*} (Vs : ι → Submodule F V) (U W : Submodule F V)
    [FiniteDimensional F U] [FiniteDimensional F W] :
    (iSupIndep Vs ↔ ∀ (s : Finset ι) (v : ι → V),
      (∀ i ∈ s, v i ∈ Vs i) → ∑ i ∈ s, v i = 0 → ∀ i ∈ s, v i = 0) ∧
    (Disjoint U W ↔ finrank F ↥(U ⊔ W) = finrank F U + finrank F W) := by
  refine ⟨iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero Vs, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [disjoint_iff]
  constructor
  · intro hd
    rw [hd, finrank_bot] at h
    omega
  · intro hd
    have h0 : finrank F ↥(U ⊓ W) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 h0

 

@[book "def:inv-external-direct-sum"]
abbrev InvExternal {ι : Type*} (Vs : ι → Type*) : Type _ :=
  Π i, Vs i

 
theorem inv_external_direct_sum {ι : Type*} {Vs : ι → Type*} [∀ i, AddCommGroup (Vs i)]
    [∀ i, Module F (Vs i)] (v w : Π i, Vs i) (a : F) (i : ι) :
    (v + w) i = v i + w i ∧ (a • v) i = a • v i :=
  ⟨rfl, rfl⟩

 

@[book "prop:inv-internal-external"]
theorem inv_internal_external {ι : Type*} [DecidableEq ι] (Vs : ι → Submodule F V) :
    range (DFinsupp.lsum ℕ fun i => (Vs i).subtype) = ⨆ i, Vs i ∧
      (Function.Injective (DFinsupp.lsum ℕ fun i => (Vs i).subtype) ↔ iSupIndep Vs) :=
  ⟨(iSup_eq_range_dfinsupp_lsum Vs).symm, (iSupIndep_iff_dfinsupp_lsum_injective Vs).symm⟩

 

 

@[book "def:inv-complement"]
def InvComplement (U W : Submodule F V) : Prop :=
  U ⊓ W = ⊥ ∧ U ⊔ W = ⊤

 
theorem inv_complement (U W : Submodule F V) : IsCompl U W ↔ InvComplement U W := by
  unfold InvComplement
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]

 

@[book "thm:inv-complement-exists"]
theorem inv_complement_exists [FiniteDimensional F V] (U : Submodule F V) :
    (∃ W : Submodule F V, IsCompl U W) ∧
      ∀ W : Submodule F V, IsCompl U W → finrank F W = finrank F V - finrank F U := by
  refine ⟨U.exists_isCompl, fun W h => ?_⟩
  have := Submodule.finrank_add_eq_of_isCompl h
  omega

 

@[book "def:inv-projection"]
def InvProjection (P : V →ₗ[F] V) : Prop :=
  P ∘ₗ P = P

 
theorem inv_projection (P : V →ₗ[F] V) : IsIdempotentElem P ↔ InvProjection P :=
  Iff.rfl

 

@[book "thm:inv-projection-correspondence"]
theorem inv_projection_correspondence (U W : Submodule F V) (h : IsCompl U W)
    (P : V →ₗ[F] V) (hP : IsIdempotentElem P) :
    (IsIdempotentElem (U.projection W h) ∧ range (U.projection W h) = U ∧
      ker (U.projection W h) = W) ∧
    (∃ h' : IsCompl (range P) (ker P), P = (range P).projection (ker P) h') ∧
    (IsIdempotentElem (1 - P) ∧ range (1 - P) = ker P ∧ ker (1 - P) = range P) := by
  refine ⟨⟨isIdempotentElem_projection h, ?_, ker_projection h⟩,
    isIdempotentElem_iff_eq_projection_range_ker.1 hP, hP.one_sub, ?_, ?_⟩
  · ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ ?_, fun hx => ⟨x, ?_⟩⟩
    · exact (U.projectionOnto W h y).2
    · exact projection_apply_of_mem_left h hx
  · ext x
    refine ⟨fun ⟨y, hy⟩ => ?_, fun hx => ⟨x, ?_⟩⟩
    · rw [mem_ker, ← hy, ← mul_apply_eq_comp, mul_sub, mul_one, hP.eq, sub_self,
        LinearMap.zero_apply]
    · rw [mem_ker] at hx
      simp [hx]
  · ext x
    rw [mem_ker, hP.mem_range_iff, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
      eq_comm]

 

 

@[book "def:inv-invariant-subspace"]
def InvInvariant (T : End F V) (U : Submodule F V) : Prop :=
  ∀ u ∈ U, T u ∈ U

 
theorem inv_invariant_subspace (T : End F V) (U : Submodule F V) :
    U ∈ T.invtSubmodule ↔ InvInvariant T U :=
  Module.End.mem_invtSubmodule_iff_forall_mem_of_mem T

 

@[book "prop:inv-eigen-line"]
theorem inv_eigen_line (T : End F V) {v : V} (hv : v ≠ 0) :
    span F {v} ∈ T.invtSubmodule ↔ ∃ μ : F, T.HasEigenvector μ v := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := mem_span_singleton.1 (h v (mem_span_singleton_self v))
    exact ⟨μ, Module.End.mem_eigenspace_iff.2 hμ.symm, hv⟩
  · rintro ⟨μ, hμ⟩ u hu
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, Module.End.mem_eigenspace_iff.1 hμ.1, smul_comm]
    exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self v))

 

@[book "def:inv-restriction"]
abbrev invRestrict (T : End F V) {U : Submodule F V} (h : ∀ u ∈ U, T u ∈ U) : End F U :=
  T.restrict h

 
theorem inv_restriction (T : End F V) {U : Submodule F V} (h : ∀ u ∈ U, T u ∈ U) (u : U) :
    (T.restrict h u : V) = T u :=
  rfl

 

@[book "prop:inv-sum-intersection"]
theorem inv_sum_intersection (T : End F V) {U W : Submodule F V} (hU : U ∈ T.invtSubmodule)
    (hW : W ∈ T.invtSubmodule) (c : F) :
    U ⊔ W ∈ T.invtSubmodule ∧ U ⊓ W ∈ T.invtSubmodule ∧ U ∈ (T - c • 1).invtSubmodule ∧
      U ∈ (T ^ 2).invtSubmodule := by
  refine ⟨T.invtSubmodule.supClosed hU hW, T.invtSubmodule.infClosed hU hW, ?_, ?_⟩ <;>
    rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hU
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro u hu
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact sub_mem (hU u hu) (smul_mem _ _ hu)
  · rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
    intro u hu
    rw [pow_two, mul_apply_eq_comp]
    exact hU _ (hU u hu)

 

 

@[book "def:inv-quotient-operator"]
abbrev invQuotOp (T : End F V) {U : Submodule F V} (h : U ≤ U.comap T) : End F (V ⧸ U) :=
  U.mapQ U T h

 
theorem inv_quotient_operator (T : End F V) {U : Submodule F V} (h : U ≤ U.comap T) (v : V) :
    U.mapQ U T h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (T v) :=
  rfl

 

@[book "lem:inv-block-det"]
theorem inv_block_det {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    (A : Matrix m m F) (B : Matrix m k F) (D : Matrix k k F) :
    (Matrix.fromBlocks A B 0 D).det = A.det * D.det :=
  Matrix.det_fromBlocks_zero₂₁ A B D

 

@[book "cor:inv-charpoly-factors"]
theorem inv_charpoly_factors {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    [DecidableEq k] (A : Matrix m m F) (B : Matrix m k F) (D : Matrix k k F) :
    (Matrix.fromBlocks A B 0 D).charpoly = A.charpoly * D.charpoly :=
  Matrix.charpoly_fromBlocks_zero₂₁ A B D

 

 
@[book "prop:inv-commuting-eigenspaces"]
theorem inv_commuting_eigenspaces {S T : End F V} (h : S * T = T * S) (μ : F) :
    ker S ∈ T.invtSubmodule ∧ range S ∈ T.invtSubmodule ∧
      S.eigenspace μ ∈ T.invtSubmodule := by
  simp only [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨T w, ?_⟩, fun v hv => ?_⟩
  · rw [mem_ker] at hv ⊢
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, hv, map_zero]
  · rw [← hw, ← mul_apply_eq_comp, h, mul_apply_eq_comp]
  · rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, hv, map_smul]

end Math3.A2
```
-/

/-!
## A2 Chapter 5: polynomials of operators

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch05Polynomials.lean) · 19 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 5 of the volume A2.

* Division with remainder, the greatest common divisor, Bezout's identity, Euclid's lemma and
  the unique factorization of polynomials over a field.
* The polynomial of an operator, its rules, the kernels of polynomials in `T` and the action of
  `p(T)` on an eigenvector.
* The polynomials that kill an operator, the minimal polynomial and its roots, and nilpotent
  operators.
* The Cayley-Hamilton theorem for matrices and operators.
* The kernel of a product of two coprime polynomials in `T`.
* Repeated roots and the greatest common divisor of a polynomial and its derivative.
* Semisimple operators.

The algorithms of the chapter, the spectral mapping theorem, the minimal polynomial from the
vectors of a basis, the primary decomposition, the test for diagonalizability and its
corollary, and the Jordan-Chevalley decomposition are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

 

namespace Math3.A2

open Polynomial Module UniqueFactorizationMonoid

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "prop:minp-division"]
theorem minp_division (a b : F[X]) (hb : b ≠ 0) :
    (a = a / b * b + a % b ∧ (a % b).degree < b.degree) ∧
      ∀ q r : F[X], a = q * b + r → r.degree < b.degree → q = a / b ∧ r = a % b := by
  have hdm : a = a / b * b + a % b := by
    rw [mul_comm]
    exact (EuclideanDomain.div_add_mod a b).symm
  refine ⟨⟨hdm, degree_mod_lt a hb⟩, fun q r h hr => ?_⟩
  have hq : q = a / b := by
    by_contra hne
    have hsub : (q - a / b) * b = a % b - r := by linear_combination hdm - h
    have hne' : q - a / b ≠ 0 := sub_ne_zero.2 hne
    have h1 : b.degree ≤ ((q - a / b) * b).degree := by
      rw [degree_mul, add_comm]
      exact le_add_of_nonneg_right (zero_le_degree_iff.2 hne')
    have h2 : (a % b - r).degree < b.degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt a hb) hr)
    rw [hsub] at h1
    exact absurd h1 (not_le.2 h2)
  refine ⟨hq, ?_⟩
  subst hq
  linear_combination hdm - h

 

@[book "def:minp-gcd"]
def MinpGcd (a b g : F[X]) : Prop :=
  g.Monic ∧ g ∣ a ∧ g ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ g

 

@[book "prop:minp-bezout"]
theorem minp_bezout [DecidableEq F] (a b : F[X]) (hab : a ≠ 0 ∨ b ≠ 0) :
    MinpGcd a b (gcd a b) ∧ ∃ s t : F[X], s * a + t * b = gcd a b := by
  have hg : gcd a b ≠ 0 := by
    intro h
    rw [gcd_eq_zero_iff] at h
    rcases hab with ha | hb
    · exact ha h.1
    · exact hb h.2
  refine ⟨⟨?_, gcd_dvd_left a b, gcd_dvd_right a b, fun d hda hdb => dvd_gcd hda hdb⟩, ?_⟩
  · rw [← normalize_gcd]
    exact monic_normalize hg
  · obtain ⟨x, y, h⟩ := _root_.exists_gcd_eq_mul_add_mul a b
    exact ⟨x, y, by rw [h]; ring⟩

 

@[book "def:minp-irreducible"]
abbrev MinpIrreducible (p : F[X]) : Prop :=
  Irreducible p

 
@[book "lem:minp-euclid"]
theorem minp_euclid {p a b : F[X]} (hp : MinpIrreducible p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b :=
  hp.prime.dvd_or_dvd h

 

@[book "prop:minp-unique-factorization"]
theorem minp_unique_factorization (a : F[X]) (ha : a.Monic) :
    (∃ s : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) ∧ s.prod = a) ∧
      ∀ s t : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) →
        (∀ p ∈ t, p.Monic ∧ MinpIrreducible p) → s.prod = a → t.prod = a → s = t := by
  classical
  have hnorm : ∀ s : Multiset F[X], (∀ p ∈ s, p.Monic ∧ MinpIrreducible p) →
      normalizedFactors s.prod = s := by
    intro s hs
    rw [normalizedFactors_prod_eq s fun p hp => (hs p hp).2]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl fun p hp => (hs p hp).1.normalize_eq_self
  refine ⟨⟨normalizedFactors a, fun p hp => ?_, ?_⟩, ?_⟩
  · have hirr := irreducible_of_normalized_factor p hp
    refine ⟨?_, hirr⟩
    rw [← normalize_normalized_factor p hp]
    exact monic_normalize hirr.ne_zero
  · have hmon : (normalizedFactors a).prod.Monic := by
      rw [← Multiset.map_id (normalizedFactors a)]
      refine monic_multiset_prod_of_monic _ _ fun p hp => ?_
      rw [← normalize_normalized_factor p hp]
      exact monic_normalize (irreducible_of_normalized_factor p hp).ne_zero
    exact eq_of_monic_of_associated hmon ha
      (prod_normalizedFactors ha.ne_zero)
  · intro s t hs ht hsa hta
    rw [← hnorm s hs, ← hnorm t ht, hsa, hta]

 

 

@[book "def:minp-evaluation"]
noncomputable abbrev minpEval (T : Module.End F V) (p : F[X]) : Module.End F V :=
  aeval T p

 

@[book "prop:minp-evaluation"]
theorem minp_evaluation (T : Module.End F V) (p q : F[X]) (c : F) :
    minpEval T (p + q) = minpEval T p + minpEval T q ∧
      minpEval T (c • p) = c • minpEval T p ∧
        minpEval T (p * q) = minpEval T p * minpEval T q ∧
          minpEval T p * minpEval T q = minpEval T q * minpEval T p :=
  ⟨map_add _ p q, map_smul _ c p, map_mul _ p q, ((Commute.all p q).map (aeval T)).eq⟩

 
theorem minp_commute_aeval {S T : Module.End F V} (h : Commute S T) (p : F[X]) :
    Commute S (aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left a S).symm.mul_right (h.pow_right n)

 

@[book "cor:minp-kernel-invariant"]
theorem minp_kernel_invariant {S T : Module.End F V} (h : Commute S T) (p : F[X]) :
    (∀ v ∈ LinearMap.ker (aeval T p), S v ∈ LinearMap.ker (aeval T p)) ∧
      ∀ v ∈ LinearMap.range (aeval T p), S v ∈ LinearMap.range (aeval T p) := by
  have hc : ∀ v, S (aeval T p v) = aeval T p (S v) := fun v =>
    LinearMap.congr_fun (minp_commute_aeval h p).eq v
  refine ⟨fun v hv => ?_, fun v ⟨w, hw⟩ => ⟨S w, ?_⟩⟩
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [← hc, hv, map_zero]
  · rw [← hw, hc]

 
@[book "prop:minp-eigen-poly"]
theorem minp_eigen_poly {T : Module.End F V} {v : V} {μ : F} (hv : T v = μ • v) (p : F[X]) :
    aeval T p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · rw [h0, map_zero, smul_zero]
  · exact Module.End.aeval_apply_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 hv, h0⟩)

 

 

@[book "lem:minp-killing"]
theorem minp_killing {T : Module.End F V} {m : F[X]} (hm : m.Monic) (hmT : aeval T m = 0)
    (hmin : ∀ q : F[X], q ≠ 0 → aeval T q = 0 → m.degree ≤ q.degree) :
    m = minpoly F T ∧ ∀ p : F[X], aeval T p = 0 ↔ m ∣ p := by
  have hmp : m = minpoly F T :=
    minpoly.unique (A := F) (x := T) hm hmT fun q hq hqT => hmin q hq.ne_zero hqT
  refine ⟨hmp, fun p => ?_⟩
  rw [hmp]
  exact minpoly.dvd_iff.symm

 

@[book "def:minp-minimal-polynomial"]
noncomputable abbrev minpOf (T : Module.End F V) : F[X] :=
  minpoly F T

 

@[book "thm:minp-minimal-polynomial"]
theorem minp_minimal_polynomial [FiniteDimensional F V] (T : Module.End F V) :
    ((minpOf T).Monic ∧ aeval T (minpOf T) = 0 ∧
        ∀ p : F[X], aeval T p = 0 ↔ minpOf T ∣ p) ∧
      ∀ μ : F, T.HasEigenvalue μ ↔ (minpOf T).eval μ = 0 :=
  ⟨⟨minpoly.monic (Algebra.IsIntegral.isIntegral T), minpoly.aeval F T,
      fun _ => minpoly.dvd_iff.symm⟩, fun _ => Module.End.hasEigenvalue_iff_isRoot⟩

 

@[book "def:minp-nilpotent"]
def MinpNilpotent (N : Module.End F V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ N ^ k = 0

 
theorem minp_nilpotent (N : Module.End F V) : IsNilpotent N ↔ MinpNilpotent N := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, Nat.le_add_left 1 k, by rw [pow_succ, hk, zero_mul]⟩
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

 

 

@[book "thm:minp-cayley-hamilton"]
theorem minp_cayley_hamilton {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    [FiniteDimensional F V] (T : Module.End F V) :
    (aeval A A.charpoly = 0 ∧ minpoly F A ∣ A.charpoly ∧
        (minpoly F A).natDegree ≤ Fintype.card n) ∧
      aeval T T.charpoly = 0 ∧ minpoly F T ∣ T.charpoly ∧
        (minpoly F T).natDegree ≤ finrank F V := by
  refine ⟨⟨A.aeval_self_charpoly, A.minpoly_dvd_charpoly, ?_⟩,
    T.aeval_self_charpoly, T.minpoly_dvd_charpoly, ?_⟩
  · rw [← A.charpoly_natDegree_eq_dim]
    exact natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero
  · rw [← T.charpoly_natDegree]
    exact natDegree_le_of_dvd T.minpoly_dvd_charpoly T.charpoly_monic.ne_zero

 

 

@[book "lem:minp-coprime-kernels"]
theorem minp_coprime_kernels (T : Module.End F V) {p q s t : F[X]} (hst : s * p + t * q = 1) :
    (Disjoint (LinearMap.ker (aeval T p)) (LinearMap.ker (aeval T q)) ∧
        LinearMap.ker (aeval T p) ⊔ LinearMap.ker (aeval T q) =
          LinearMap.ker (aeval T (p * q))) ∧
      ∀ v ∈ LinearMap.ker (aeval T (p * q)), v = aeval T (t * q) v + aeval T (s * p) v ∧
        aeval T (t * q) v ∈ LinearMap.ker (aeval T p) ∧
          aeval T (s * p) v ∈ LinearMap.ker (aeval T q) := by
  have hpq : IsCoprime p q := ⟨s, t, hst⟩
  refine ⟨⟨Polynomial.disjoint_ker_aeval_of_isCoprime T hpq,
    Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hpq⟩, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · have h1 : aeval T (s * p + t * q) v = v := by rw [hst, map_one, one_apply_eq_self]
    rw [map_add, LinearMap.add_apply] at h1
    rw [add_comm]
    exact h1.symm
  · rw [LinearMap.mem_ker] at hv ⊢
    change (aeval T p * aeval T (t * q)) v = 0
    rw [← map_mul, show p * (t * q) = t * (p * q) by ring, map_mul]
    change aeval T t (aeval T (p * q) v) = 0
    rw [hv, map_zero]
  · rw [LinearMap.mem_ker] at hv ⊢
    change (aeval T q * aeval T (s * p)) v = 0
    rw [← map_mul, show q * (s * p) = s * (p * q) by ring, map_mul]
    change aeval T s (aeval T (p * q) v) = 0
    rw [hv, map_zero]

 

 

@[book "prop:minp-squarefree"]
theorem minp_squarefree {K : Type*} [Field K] [DecidableEq K] [Algebra K ℂ] {m : K[X]}
    (hm : m ≠ 0) :
    ¬(m.map (algebraMap K ℂ)).roots.Nodup ↔ gcd m (derivative m) ≠ 1 := by
  have hm' : m.map (algebraMap K ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap K ℂ).injective).2 hm
  rw [nodup_roots_iff_of_splits hm' (IsAlgClosed.splits _), separable_map, separable_def,
    ← gcd_isUnit_iff, ← normalize_eq_one, normalize_gcd]

 

 

@[book "def:minp-semisimple"]
def MinpSemisimple (S : Module.End F V) : Prop :=
  Squarefree (minpoly F S)

 
theorem minp_semisimple [FiniteDimensional F V] (S : Module.End F V) :
    MinpSemisimple S ↔ S.IsSemisimple :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval F S),
    fun h => h.minpoly_squarefree⟩

end Math3.A2
```
-/

/-!
## A2 Chapter 6: the Jordan form

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch06Jordan.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 6 of the volume A2.

* Generalized eigenvectors and generalized eigenspaces.
* The chain of the kernels of the powers of an operator, and where it stops.
* A generalized eigenspace is invariant, `T - λ` is nilpotent on it and `T - μ` is invertible on
  it for `μ ≠ λ`, and it is not zero exactly for an eigenvalue `λ`.
* Jordan chains, Jordan blocks, Jordan matrices and Jordan forms, and real Jordan blocks.
* Each nilpotent operator has a chain basis.
* Over an algebraically closed field each operator has a Jordan form, and each complex square
  matrix is similar to a Jordan matrix.
* The number of blocks of each size and eigenvalue is given by the ranks of the powers of
  `T - λ`, so the Jordan form is unique up to the order of its blocks.

The decomposition into generalized eigenspaces, the independence of a chain, dot diagrams,
parts 1 to 3 of the existence theorem, the similarity test, the nilpotent classes, the perturbed
block, the powers and the exponential of a block, the stability test, the determinant of an
exponential and the real Jordan form theorem are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Math3.Core

 

namespace Math3.A2

open Module Module.End

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "def:jor-generalized-eigenvector"]
def JorGenEigenvector (T : Module.End F V) (μ : F) (v : V) : Prop :=
  v ≠ 0 ∧ ∃ k : ℕ, 1 ≤ k ∧ ((T - μ • 1) ^ k) v = 0

 

@[book "def:jor-generalized-eigenspace"]
abbrev jorGenEigenspace (T : Module.End F V) (μ : F) : Submodule F V :=
  T.maxGenEigenspace μ

 
theorem mem_jorGenEigenspace (T : Module.End F V) (μ : F) (v : V) :
    v ∈ jorGenEigenspace T μ ↔ ∃ k : ℕ, 1 ≤ k ∧ ((T - μ • 1) ^ k) v = 0 := by
  rw [mem_maxGenEigenspace]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
    rw [pow_succ']
    change (T - μ • 1) (((T - μ • 1) ^ k) v) = 0
    rw [hk, map_zero]
  · rintro ⟨k, -, hk⟩
    exact ⟨k, hk⟩

 
theorem jorGenEigenvector_iff (T : Module.End F V) (μ : F) (v : V) :
    JorGenEigenvector T μ v ↔ v ≠ 0 ∧ v ∈ jorGenEigenspace T μ := by
  rw [mem_jorGenEigenspace]
  rfl

 

@[book "lem:jor-kernel-chain"]
theorem jor_kernel_chain [FiniteDimensional F V] (S : Module.End F V) :
    LinearMap.ker (S ^ 0) = ⊥ ∧
      (∀ k, LinearMap.ker (S ^ k) ≤ LinearMap.ker (S ^ (k + 1))) ∧
      (∀ k, LinearMap.ker (S ^ k) = LinearMap.ker (S ^ (k + 1)) →
        ∀ j, LinearMap.ker (S ^ (k + j)) = LinearMap.ker (S ^ k)) ∧
      ∀ m, finrank F V ≤ m → LinearMap.ker (S ^ m) = LinearMap.ker (S ^ finrank F V) := by
  refine ⟨?_, fun k => ?_, fun k h j => (ker_pow_constant h j).symm,
    fun m hm => ker_pow_eq_ker_pow_finrank_of_le hm⟩
  · rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
  · rw [pow_succ']
    exact LinearMap.ker_le_ker_comp (S ^ k) S

 

@[book "prop:jor-generalized-invariant"]
theorem jor_generalized_invariant [FiniteDimensional F V] (T : Module.End F V) (μ : F) :
    (∀ v ∈ jorGenEigenspace T μ, T v ∈ jorGenEigenspace T μ) ∧
      IsNilpotent ((T - algebraMap F (Module.End F V) μ).restrict
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T μ) μ)) ∧
      (∀ ν : F, ν ≠ μ → Function.Bijective ((T - algebraMap F (Module.End F V) ν).restrict
        (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T ν) μ))) ∧
      (jorGenEigenspace T μ ≠ ⊥ ↔ T.HasEigenvalue μ) := by
  refine ⟨fun v hv => mapsTo_maxGenEigenspace_of_comm (Commute.refl T) μ hv,
    isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T μ, fun ν hν => ?_,
    hasUnifEigenvalue_iff_hasUnifEigenvalue_one ENat.top_pos⟩
  have hinj : Function.Injective ((T - algebraMap F (Module.End F V) ν).restrict
      (mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes T ν) μ)) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ hker
    rw [LinearMap.mem_ker] at hker
    have h1 : (T - algebraMap F (Module.End F V) ν) v = 0 := congrArg Subtype.val hker
    have h2 : v ∈ T.eigenspace ν := by
      rw [mem_eigenspace_iff]
      rw [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at h1
      exact h1
    have h3 : v ∈ T.maxGenEigenspace ν ⊓ T.maxGenEigenspace μ :=
      ⟨eigenspace_le_maxGenEigenspace h2, hv⟩
    rw [(disjoint_genEigenspace T hν ⊤ ⊤).eq_bot, Submodule.mem_bot] at h3
    rw [Submodule.mem_bot]
    exact Subtype.ext h3
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

 

 

@[book "def:jor-chain"]
def jorChain (N : Module.End F V) (u : V) (k : ℕ) : Fin k → V :=
  fun i => (N ^ (k - 1 - i)) u

 

@[book "def:jor-block"]
def jorBlock (k : ℕ) (μ : F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => if i = j then μ else if (j : ℕ) = i + 1 then 1 else 0

 
theorem jorBlock_eq (k : ℕ) (μ : F) : jorBlock k μ = μ • 1 + jorBlock k 0 := by
  ext i j
  by_cases h : i = j
  · simp [jorBlock, h]
  · simp [jorBlock, h, Matrix.one_apply_ne h]

 

@[book "def:jor-form"]
def jorMatrix (bs : List (ℕ × F)) :
    Matrix (Σ i : Fin bs.length, Fin (bs.get i).1) (Σ i : Fin bs.length, Fin (bs.get i).1) F :=
  Matrix.blockDiagonal' fun i => jorBlock (bs.get i).1 (bs.get i).2

 
@[book "def:jor-form"]
def JorForm (T : Module.End F V) (bs : List (ℕ × F)) : Prop :=
  ∃ b : Basis (Σ i : Fin bs.length, Fin (bs.get i).1) F V,
    LinearMap.toMatrix b b T = jorMatrix bs

 

def jorRealBlock (k : ℕ) (a b : ℝ) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then !![a, -b; b, a] p.2 q.2
    else if (q.1 : ℕ) = p.1 + 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) p.2 q.2 else 0

 

 
theorem jor_apply_pow (N : Module.End F V) (a : ℕ) (x : V) : N ((N ^ a) x) = (N ^ (a + 1)) x := by
  rw [pow_succ', mul_apply_eq_comp]

 
theorem jor_pow_apply (N : Module.End F V) (a : ℕ) (x : V) : (N ^ a) (N x) = (N ^ (a + 1)) x := by
  rw [pow_succ, mul_apply_eq_comp]

 
theorem jor_pow_restrict_apply (N : Module.End F V) {p : Submodule F V} (h : ∀ x ∈ p, N x ∈ p)
    (m : ℕ) (x : p) : (((N.restrict h) ^ m) x : V) = (N ^ m) x := by
  rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply]

 
def jorChains {ι : Type*} (N : Module.End F V) (k : ι → ℕ) (u : ι → V) : (Σ i, Fin (k i)) → V :=
  fun p => jorChain N (u p.1) (k p.1) p.2

 
theorem jorChain_apply_zero (N : Module.End F V) (u : V) (k : ℕ) (h : 0 < k)
    (hu : (N ^ k) u = 0) : N (jorChain N u k ⟨0, h⟩) = 0 := by
  change N ((N ^ (k - 1 - 0)) u) = 0
  rw [jor_apply_pow, Nat.sub_zero, Nat.sub_add_cancel h, hu]

 
theorem jorChain_apply_succ (N : Module.End F V) (u : V) (k j : ℕ) (h : j + 1 < k) :
    N (jorChain N u k ⟨j + 1, h⟩) = jorChain N u k ⟨j, by omega⟩ := by
  change N ((N ^ (k - 1 - (j + 1))) u) = (N ^ (k - 1 - j)) u
  rw [jor_apply_pow, show k - 1 - (j + 1) + 1 = k - 1 - j by omega]

 
theorem jor_le_span_coe {ι : Type*} {C : Submodule F V} (v : ι → C)
    (hv : Submodule.span F (Set.range v) = ⊤) :
    C ≤ Submodule.span F (Set.range fun i => (v i : V)) := by
  intro x hx
  have h : (⟨x, hx⟩ : C) ∈ Submodule.span F (Set.range v) := by
    rw [hv]
    exact Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := C.subtype) h
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2

 
theorem jor_chains_subsingleton (W : Type*) [AddCommGroup W] [Module F W] [Subsingleton W]
    (N : Module.End F W) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → W), (∀ i, 1 ≤ k i) ∧
      (∀ i, (N ^ k i) (u i) = 0) ∧ Fintype.card (Σ i, Fin (k i)) = finrank F W ∧
      Submodule.span F (Set.range (jorChains N k u)) = ⊤ := by
  refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, ?_, ?_⟩
  · rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero_iff]
    exact ⟨fun p => p.1.elim⟩
  · refine eq_top_iff.2 fun x _ => ?_
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

universe u in
 

theorem jor_chains_aux (d : ℕ) :
    ∀ (W : Type u) [AddCommGroup W] [Module F W] [FiniteDimensional F W] (N : Module.End F W),
      IsNilpotent N → finrank F W ≤ d →
      ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → W), (∀ i, 1 ≤ k i) ∧
        (∀ i, (N ^ k i) (u i) = 0) ∧ Fintype.card (Σ i, Fin (k i)) = finrank F W ∧
        Submodule.span F (Set.range (jorChains N k u)) = ⊤ := by
  induction d with
  | zero =>
    intro W _ _ _ N _ hd
    have : Subsingleton W := Module.finrank_zero_iff.1 (Nat.le_zero.1 hd)
    exact jor_chains_subsingleton W N
  | succ d ih =>
    intro W _ _ _ N hN hd
    by_cases hW : Subsingleton W
    · exact jor_chains_subsingleton W N
    obtain ⟨n, hn⟩ := hN
    have hRN : ∀ x ∈ LinearMap.range N, N x ∈ LinearMap.range N :=
      fun x _ => LinearMap.mem_range_self N x
    have hRd : finrank F (LinearMap.range N) ≤ d := by
      have hRtop : LinearMap.range N ≠ ⊤ := by
        intro h
        apply hW
        have hs : Function.Surjective (N ^ n) := by
          rw [FunLike.coe_pow_eq_iterate]
          exact (LinearMap.range_eq_top.1 h).iterate n
        refine ⟨fun x y => ?_⟩
        obtain ⟨x', rfl⟩ := hs x
        obtain ⟨y', rfl⟩ := hs y
        simp only [hn, LinearMap.zero_apply]
      have := Submodule.finrank_lt hRtop
      omega
    have hNR : IsNilpotent (N.restrict hRN) := by
      exact ⟨n, LinearMap.ext fun x => Subtype.ext ((jor_pow_restrict_apply N hRN n x).trans
        (congrArg (fun f : Module.End F W => f x) hn))⟩
    obtain ⟨ι', _, k', u', hk', hu', hcard', hspan'⟩ := ih _ (N.restrict hRN) hNR hRd
    have hpos : ∀ i, 0 < k' i := fun i => hk' i
    have huW : ∀ i, (N ^ k' i) (u' i : W) = 0 := fun i => by
      have h := congrArg Subtype.val (hu' i)
      rwa [jor_pow_restrict_apply, ZeroMemClass.coe_zero] at h
    have hw0 : ∀ i, ∃ y, N y = (u' i : W) := fun i => LinearMap.mem_range.1 (u' i).2
    choose w hw using hw0
    
    have hold : ∀ i (j : ℕ) (hj : j < k' i),
        (jorChains (N.restrict hRN) k' u' ⟨i, ⟨j, hj⟩⟩).1 = (N ^ (k' i - 1 - j + 1)) (w i) := by
      intro i j hj
      change (((N.restrict hRN) ^ (k' i - 1 - j)) (u' i) : W) = _
      rw [jor_pow_restrict_apply, ← hw i, jor_pow_apply]
    have hli' := linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge hcard'
    have htopli : LinearIndependent F
        (fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) :=
      (hli'.comp (fun i => (⟨i, ⟨0, hpos i⟩⟩ : Σ i, Fin (k' i)))
        fun _ _ h => congrArg Sigma.fst h).map' _ (Submodule.ker_subtype _)
    obtain ⟨q, hq⟩ := Submodule.exists_isCompl
      (Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1))
    obtain ⟨t, ⟨cb⟩⟩ : ∃ t, Nonempty (Basis (Fin t) F ↥(q ⊓ LinearMap.ker N)) :=
      ⟨_, ⟨Module.finBasis F _⟩⟩
    have hTK : Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ≤ LinearMap.ker N := by
      refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker, hold, jor_apply_pow,
        show k' i - 1 - 0 + 1 + 1 = k' i + 1 by have := hpos i; omega, ← jor_pow_apply, hw i, huW]
    have hK : Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ⊔
          q ⊓ LinearMap.ker N = LinearMap.ker N := by
      rw [← sup_inf_assoc_of_le q hTK, hq.sup_eq_top, top_inf_eq]
    
    have hnew : ∀ i (j : ℕ) (hj : j < k' i + 1),
        jorChains N (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))
          ⟨Sum.inl i, ⟨j, hj⟩⟩ = (N ^ (k' i - j)) (w i) := by
      intro i j hj
      change (N ^ (k' i + 1 - 1 - j)) (w i) = _
      rw [Nat.add_sub_cancel]
    have hnewr : ∀ l,
        jorChains N (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))
          ⟨Sum.inr l, ⟨0, Nat.one_pos⟩⟩ = cb l := by
      intro l
      change (N ^ 0) (cb l : W) = _
      rw [pow_zero, one_apply_eq_self]
    have hRP : LinearMap.range N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      refine (jor_le_span_coe _ hspan').trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_))
      obtain ⟨i, ⟨j, hj⟩⟩ := p
      rw [SetLike.mem_coe, hold, show k' i - 1 - j + 1 = k' i - j by omega,
        ← hnew i j (by omega)]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hRNP : LinearMap.range N ≤ (Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W))))).map N := by
      refine (jor_le_span_coe _ hspan').trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_))
      obtain ⟨i, ⟨j, hj⟩⟩ := p
      rw [SetLike.mem_coe, hold, show k' i - 1 - j + 1 = k' i - (j + 1) + 1 by omega,
        ← jor_apply_pow, ← hnew i (j + 1) (by omega)]
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨_, rfl⟩)
    have hCP : q ⊓ LinearMap.ker N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      refine (jor_le_span_coe cb cb.span_eq).trans
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => ?_))
      rw [SetLike.mem_coe, ← hnewr l]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hKP : LinearMap.ker N ≤ Submodule.span F (Set.range (jorChains N
        (Sum.elim (fun i => k' i + 1) fun _ => 1) (Sum.elim w fun l => (cb l : W)))) := by
      refine hK.ge.trans <|
        sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => hRP ?_)) hCP
      exact (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).2
    refine ⟨ι' ⊕ Fin t, inferInstance, Sum.elim (fun i => k' i + 1) fun _ => 1,
      Sum.elim w fun l => (cb l : W), ?_, ?_, ?_, ?_⟩
    · rintro (i | l)
      · exact Nat.le_add_left 1 (k' i)
      · exact le_rfl
    · rintro (i | l)
      · change (N ^ (k' i + 1)) (w i) = 0
        rw [← jor_pow_apply, hw i, huW]
      · change (N ^ 1) (cb l : W) = 0
        rw [pow_one]
        exact LinearMap.mem_ker.1 (Submodule.mem_inf.1 (cb l).2).2
    · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range
        fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1)) (q ⊓ LinearMap.ker N)
      have h2 : Submodule.span F (Set.range
          fun i => (jorChains (N.restrict hRN) k' u' ⟨i, ⟨0, hpos i⟩⟩).1) ⊓
            (q ⊓ LinearMap.ker N) = ⊥ :=
        eq_bot_iff.2 (le_trans (inf_le_inf_left _ inf_le_left) hq.inf_eq_bot.le)
      rw [hK, h2, finrank_bot, finrank_span_eq_card htopli, Module.finrank_eq_card_basis cb,
        Fintype.card_fin] at h1
      have h3 := LinearMap.finrank_range_add_finrank_ker N
      rw [Fintype.card_sigma] at hcard' ⊢
      simp only [Fintype.card_fin] at hcard' ⊢
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hRNP (LinearMap.mem_range_self N x))
      have hxy : x - y ∈ LinearMap.ker N := by
        rw [LinearMap.mem_ker, map_sub, hyx, sub_self]
      have := Submodule.add_mem _ hy (hKP hxy)
      rwa [add_sub_cancel] at this

 

@[book "thm:jor-nilpotent-structure"]
theorem jor_nilpotent_structure [FiniteDimensional F V] (N : Module.End F V) (hN : IsNilpotent N) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (u : ι → V) (b : Basis (Σ i, Fin (k i)) F V),
      (∀ i, 1 ≤ k i) ∧ (∀ i, (N ^ k i) (u i) = 0) ∧ (∀ i, (N ^ (k i - 1)) (u i) ≠ 0) ∧
        ⇑b = jorChains N k u := by
  obtain ⟨ι, _, k, u, hk, hu, hcard, hspan⟩ := jor_chains_aux (finrank F V) V N hN le_rfl
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  exact ⟨ι, inferInstance, k, u, Basis.mk hli hspan.ge, hk, hu,
    fun i => by
      have h := hli.ne_zero ⟨i, ⟨0, hk i⟩⟩
      change (N ^ (k i - 1 - 0)) (u i) ≠ 0 at h
      rwa [Nat.sub_zero] at h, Basis.coe_mk _ _⟩

 

 
theorem jor_repr_zero {ι : Type*} [DecidableEq ι] {k : ι → ℕ} (b : Basis (Σ i, Fin (k i)) F V)
    (μ : ι → F) (i : ι) (h : 0 < k i) (r : Σ i, Fin (k i)) :
    b.repr (μ i • b ⟨i, ⟨0, h⟩⟩) r =
      Matrix.blockDiagonal' (fun i => jorBlock (k i) (μ i)) r ⟨i, ⟨0, h⟩⟩ := by
  obtain ⟨i', ⟨a, ha⟩⟩ := r
  rcases eq_or_ne i' i with rfl | hi
  · rw [Matrix.blockDiagonal'_apply_eq]
    rcases a with _ | a
    · simp [jorBlock]
    · simp [jorBlock]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi]
    simp [Ne.symm hi]

 
theorem jor_repr_succ {ι : Type*} [DecidableEq ι] {k : ι → ℕ} (b : Basis (Σ i, Fin (k i)) F V)
    (μ : ι → F) (i : ι) (j : ℕ) (h : j + 1 < k i) (r : Σ i, Fin (k i)) :
    b.repr (μ i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩) r =
      Matrix.blockDiagonal' (fun i => jorBlock (k i) (μ i)) r ⟨i, ⟨j + 1, h⟩⟩ := by
  obtain ⟨i', ⟨a, ha⟩⟩ := r
  rcases eq_or_ne i' i with rfl | hi
  · rw [Matrix.blockDiagonal'_apply_eq]
    by_cases h1 : a = j + 1
    · subst h1
      simp [jorBlock]
    · by_cases h2 : a = j
      · subst h2
        simp [jorBlock]
      · simp [jorBlock, h1, h2, Ne.symm h2]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hi]
    simp [Ne.symm hi]

 

theorem jor_toMatrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ι → ℕ}
    (T : Module.End F V) (b : Basis (Σ i, Fin (k i)) F V) (μ : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = μ i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = μ i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩) :
    LinearMap.toMatrix b b T = Matrix.blockDiagonal' fun i => jorBlock (k i) (μ i) := by
  ext r ⟨i, ⟨_ | j, hj⟩⟩
  · rw [LinearMap.toMatrix_apply, hb0, jor_repr_zero]
  · rw [LinearMap.toMatrix_apply, hbs, jor_repr_succ]

 
theorem jor_eq_smul_add (T : Module.End F V) (μ : F) (x : V) :
    T x = μ • x + (T - algebraMap F (Module.End F V) μ) x := by
  rw [LinearMap.sub_apply, Module.algebraMap_end_apply, add_sub_cancel]

 

theorem jorForm_of_chains [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Fintype ι]
    (k : ι → ℕ) (μ : ι → F) (u : ι → V) (hk : ∀ i, 1 ≤ k i)
    (hu : ∀ i, ((T - algebraMap F (Module.End F V) (μ i)) ^ k i) (u i) = 0)
    (hcard : Fintype.card (Σ i, Fin (k i)) = finrank F V)
    (hspan : ⊤ ≤ Submodule.span F (Set.range fun p : Σ i, Fin (k i) =>
      jorChain (T - algebraMap F (Module.End F V) (μ p.1)) (u p.1) (k p.1) p.2)) :
    ∃ bs : List (ℕ × F), (∀ p ∈ bs, 1 ≤ p.1) ∧ JorForm T bs := by
  obtain ⟨bs, f, hf⟩ : ∃ (bs : List (ℕ × F)) (f : Fin bs.length ≃ ι),
      ∀ m, bs.get m = (k (f m), μ (f m)) :=
    ⟨List.ofFn fun m => (k ((Fintype.equivFin ι).symm m), μ ((Fintype.equivFin ι).symm m)),
      (finCongr List.length_ofFn).trans (Fintype.equivFin ι).symm,
      fun m => by rw [List.get_ofFn]; rfl⟩
  have hk1 : ∀ m, (bs.get m).1 = k (f m) := fun m => by rw [hf]
  have hv : ∀ m (j : ℕ) (hj : j < (bs.get m).1),
      jorChain (T - algebraMap F (Module.End F V) (bs.get m).2) (u (f m)) (bs.get m).1 ⟨j, hj⟩ =
        ((T - algebraMap F (Module.End F V) (μ (f m))) ^ (k (f m) - 1 - j)) (u (f m)) := by
    intro m j hj
    change ((T - algebraMap F (Module.End F V) (bs.get m).2) ^ ((bs.get m).1 - 1 - j))
      (u (f m)) = _
    rw [hf]
  have hspan' : ⊤ ≤ Submodule.span F (Set.range fun p : Σ m : Fin bs.length, Fin (bs.get m).1 =>
      jorChain (T - algebraMap F (Module.End F V) (bs.get p.1).2) (u (f p.1)) (bs.get p.1).1
        p.2) := by
    refine hspan.trans (Submodule.span_mono ?_)
    rintro _ ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩
    refine ⟨⟨f.symm i, ⟨j, by rw [hk1, f.apply_symm_apply]; exact hj⟩⟩, ?_⟩
    dsimp only
    rw [hv, f.apply_symm_apply]
    rfl
  have hcard' : Fintype.card (Σ m : Fin bs.length, Fin (bs.get m).1) = finrank F V := by
    rw [← hcard, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← f.sum_comp k]
    exact Finset.sum_congr rfl fun m _ => hk1 m
  have hli := linearIndependent_of_top_le_span_of_card_eq_finrank hspan' hcard'
  refine ⟨bs, fun p hp => ?_, Basis.mk hli hspan', ?_⟩
  · obtain ⟨m, rfl⟩ := List.mem_iff_get.1 hp
    rw [hk1]
    exact hk _
  · have hu' : ∀ m, ((T - algebraMap F (Module.End F V) (bs.get m).2) ^ (bs.get m).1)
        (u (f m)) = 0 := fun m => by
      rw [hf]
      exact hu _
    refine jor_toMatrix_eq T _ (fun m => (bs.get m).2) (fun m h => ?_) fun m j h => ?_
    · rw [Basis.mk_apply, jor_eq_smul_add T (bs.get m).2, jorChain_apply_zero _ _ _ h (hu' m),
        add_zero]
    · rw [Basis.mk_apply, Basis.mk_apply, jor_eq_smul_add T (bs.get m).2, jorChain_apply_succ]

 

@[book "thm:jor-existence"]
theorem exists_jordan_form [IsAlgClosed F] [FiniteDimensional F V] (T : Module.End F V) :
    ∃ bs : List (ℕ × F), (∀ p ∈ bs, 1 ≤ p.1) ∧ JorForm T bs := by
  classical
  have hint := DirectSum.isInternal_ne_bot_iff.2
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (independent_maxGenEigenspace T) (iSup_maxGenEigenspace_eq_top T))
  let := (independent_maxGenEigenspace T).fintypeNeBotOfFiniteDimensional
  choose ι hι k u b hk hu _ hb using fun μ : {μ // T.maxGenEigenspace μ ≠ ⊥} =>
    jor_nilpotent_structure _ (isNilpotent_restrict_maxGenEigenspace_sub_algebraMap T μ.1)
  let := hι
  refine jorForm_of_chains T (ι := Σ μ, ι μ) (fun p => k p.1 p.2) (fun p => p.1.1)
    (fun p => (u p.1 p.2 : V)) (fun p => hk p.1 p.2) (fun p => ?_) ?_ ?_
  · have h := (jor_pow_restrict_apply _ _ _ _).symm.trans (congrArg Subtype.val (hu p.1 p.2))
    rwa [ZeroMemClass.coe_zero] at h
  · rw [Module.finrank_eq_card_basis (hint.collectedBasis b)]
    exact Fintype.card_congr (Equiv.sigmaAssoc fun μ i => Fin (k μ i))
  · rw [← (hint.collectedBasis b).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨μ, i, j⟩, rfl⟩
    refine ⟨⟨⟨μ, i⟩, j⟩, ?_⟩
    rw [DirectSum.IsInternal.collectedBasis_coe]
    change _ = ((b μ ⟨i, j⟩ : ↥(T.maxGenEigenspace μ.1)) : V)
    rw [hb μ]
    exact (jor_pow_restrict_apply _ _ _ _).symm

 

@[book "cor:jor-complex"]
theorem jor_complex (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ bs : List (ℕ × ℂ), (∀ p ∈ bs, 1 ≤ p.1) ∧
      ∃ (S : Matrix (Fin n) (Σ i : Fin bs.length, Fin (bs.get i).1) ℂ)
        (S' : Matrix (Σ i : Fin bs.length, Fin (bs.get i).1) (Fin n) ℂ),
        S * S' = 1 ∧ S' * S = 1 ∧ A = S * jorMatrix bs * S' := by
  obtain ⟨bs, hbs, b, hb⟩ := exists_jordan_form (Matrix.toLin' A)
  refine ⟨bs, hbs, (Pi.basisFun ℂ (Fin n)).toMatrix b, b.toMatrix (Pi.basisFun ℂ (Fin n)),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  rw [← hb, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

 

 
noncomputable def jorRank (T : Module.End F V) (μ : F) (m : ℕ) : ℕ :=
  finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m))

 

theorem jor_range_pow {ι : Type*} {k : ι → ℕ} (T : Module.End F V)
    (b : Basis (Σ i, Fin (k i)) F V) (lam : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = lam i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = lam i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩)
    (μ : F) (m : ℕ) :
    LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m) =
      Submodule.span F (Set.range fun p : {p : Σ i, Fin (k i) //
        lam p.1 ≠ μ ∨ (p.2 : ℕ) + m < k p.1} => b p.1) := by
  obtain ⟨N, hN⟩ : ∃ N, N = T - algebraMap F (Module.End F V) μ := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : ∀ i (h : 0 < k i), N (b ⟨i, ⟨0, h⟩⟩) = (lam i - μ) • b ⟨i, ⟨0, h⟩⟩ :=
    fun i h => by rw [hN, LinearMap.sub_apply, Module.algebraMap_end_apply, hb0, sub_smul]
  have hNs : ∀ i (j : ℕ) (h : j + 1 < k i),
      N (b ⟨i, ⟨j + 1, h⟩⟩) = (lam i - μ) • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩ :=
    fun i j h => by
      rw [hN, LinearMap.sub_apply, Module.algebraMap_end_apply, hbs, sub_smul,
        add_sub_right_comm]
  have hmem : ∀ m' p, (lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1) →
      b p ∈ Submodule.span F (Set.range fun q : {p : Σ i, Fin (k i) //
        lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1} => b q.1) :=
    fun _ p hp => Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩
  have hstep : ∀ m' x, x ∈ LinearMap.range (N ^ m') → N x ∈ LinearMap.range (N ^ (m' + 1)) := by
    intro m' x hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
    exact LinearMap.mem_range.2 ⟨y, (jor_apply_pow N m' y).symm⟩
  have hne : ∀ i, lam i ≠ μ → ∀ m' (j : ℕ) (hj : j < k i),
      b ⟨i, ⟨j, hj⟩⟩ ∈ LinearMap.range (N ^ m') := by
    intro i hi m'
    have hc : lam i - μ ≠ 0 := sub_ne_zero.2 hi
    induction m' with
    | zero =>
      intro j hj
      rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id]
      exact Submodule.mem_top
    | succ m' ih =>
      intro j
      induction j with
      | zero =>
        intro hj
        have h := hstep m' _ (Submodule.smul_mem _ (lam i - μ)⁻¹ (ih 0 hj))
        rwa [map_smul, hN0, smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      | succ j jh =>
        intro hj
        have h1 := hstep m' _ (Submodule.smul_mem _ (lam i - μ)⁻¹ (ih (j + 1) hj))
        rw [map_smul, hNs, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
        have h2 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (lam i - μ)⁻¹ (jh (by omega)))
        rwa [add_sub_cancel_right] at h2
  have heq : ∀ i, lam i = μ → ∀ m' (j : ℕ) (h : j + m' < k i),
      (N ^ m') (b ⟨i, ⟨j + m', h⟩⟩) = b ⟨i, ⟨j, by omega⟩⟩ := by
    intro i hi m'
    induction m' with
    | zero =>
      intro j h
      simp only [pow_zero, one_apply_eq_self, Nat.add_zero]
    | succ m' ih =>
      intro j h
      have e : (⟨i, ⟨j + (m' + 1), h⟩⟩ : Σ i, Fin (k i)) = ⟨i, ⟨j + m' + 1, by omega⟩⟩ := rfl
      rw [e, pow_succ, mul_apply_eq_comp, hNs, hi, sub_self, zero_smul, zero_add, ih]
  apply le_antisymm
  · induction m with
    | zero =>
      refine le_top.trans ?_
      rw [← b.span_eq]
      exact Submodule.span_mono (Set.range_subset_iff.2 fun p =>
        ⟨⟨p, Or.inr (by have := p.2.isLt; omega)⟩, rfl⟩)
    | succ m ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
      refine (Submodule.map_mono ih).trans ?_
      rw [Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨⟨⟨i, ⟨j, hj⟩⟩, hp⟩, rfl⟩, rfl⟩
      dsimp only at hp
      rw [SetLike.mem_coe]
      rcases j with _ | j
      · rw [hN0]
        by_cases hi : lam i = μ
        · rw [hi, sub_self, zero_smul]
          exact Submodule.zero_mem _
        · exact Submodule.smul_mem _ _ (hmem (m + 1) _ (Or.inl hi))
      · rw [hNs]
        by_cases hi : lam i = μ
        · have h := hp.resolve_left fun h => h hi
          rw [hi, sub_self, zero_smul, zero_add]
          exact hmem (m + 1) _ (Or.inr (by dsimp only; omega))
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem (m + 1) _ (Or.inl hi)))
            (hmem (m + 1) _ (Or.inl hi))
  · refine Submodule.span_le.2 (Set.range_subset_iff.2 ?_)
    rintro ⟨⟨i, ⟨j, hj⟩⟩, hp⟩
    dsimp only at hp ⊢
    by_cases hi : lam i = μ
    · have h := hp.resolve_left fun h => h hi
      exact LinearMap.mem_range.2 ⟨_, heq i hi m j h⟩
    · exact hne i hi m j hj

 

theorem jor_count {ι : Type*} [Finite ι] {k : ι → ℕ} (T : Module.End F V)
    (b : Basis (Σ i, Fin (k i)) F V) (lam : ι → F)
    (hb0 : ∀ i (h : 0 < k i), T (b ⟨i, ⟨0, h⟩⟩) = lam i • b ⟨i, ⟨0, h⟩⟩)
    (hbs : ∀ i (j : ℕ) (h : j + 1 < k i),
      T (b ⟨i, ⟨j + 1, h⟩⟩) = lam i • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩)
    (μ : F) (m : ℕ) :
    finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m)) =
      finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ (m + 1))) +
        Nat.card {i // lam i = μ ∧ m + 1 ≤ k i} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hc : ∀ m', finrank F (LinearMap.range ((T - algebraMap F (Module.End F V) μ) ^ m')) =
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + m' < k p.1).card := by
    intro m'
    rw [jor_range_pow T b lam hb0 hbs μ m', ← Fintype.card_subtype]
    exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)
  have hsplit : (Finset.univ.filter fun p : Σ i, Fin (k i) =>
      lam p.1 ≠ μ ∨ (p.2 : ℕ) + m < k p.1) =
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + (m + 1) < k p.1) ∪
        Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hi : lam p.1 = μ
        · by_cases h' : (p.2 : ℕ) + (m + 1) < k p.1
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨hi, by omega⟩
        · exact Or.inl (Or.inl hi)
    · rintro ((h | h) | ⟨_, h⟩)
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  have hdisj : Disjoint
      (Finset.univ.filter fun p : Σ i, Fin (k i) => lam p.1 ≠ μ ∨ (p.2 : ℕ) + (m + 1) < k p.1)
      (Finset.univ.filter fun p : Σ i, Fin (k i) =>
        lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1) := by
    refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
    rcases h1 with h1 | h1
    · exact h1 h2.1
    · have := h2.2
      omega
  have hbij : (Finset.univ.filter fun p : Σ i, Fin (k i) =>
      lam p.1 = μ ∧ (p.2 : ℕ) + (m + 1) = k p.1).card =
      (Finset.univ.filter fun i => lam i = μ ∧ m + 1 ≤ k i).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
      fun i hi => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, by have := hp.2; omega⟩
    · obtain ⟨i, ⟨j, hj⟩⟩ := p
      obtain ⟨i', ⟨j', hj'⟩⟩ := p'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
      dsimp only at h
      subst h
      have : j = j' := by
        have := hp.2
        have := hp'.2
        omega
      subst this
      rfl
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i, ⟨k i - (m + 1), by have := hi.2; omega⟩⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi.1, by have := hi.2; omega⟩
  rw [hc, hc, hsplit, Finset.card_union_of_disjoint hdisj, hbij, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

 

theorem jorForm_shift {T : Module.End F V} {bs : List (ℕ × F)}
    {b : Basis (Σ i : Fin bs.length, Fin (bs.get i).1) F V}
    (hb : LinearMap.toMatrix b b T = jorMatrix bs) :
    (∀ i (h : 0 < (bs.get i).1), T (b ⟨i, ⟨0, h⟩⟩) = (bs.get i).2 • b ⟨i, ⟨0, h⟩⟩) ∧
      ∀ i (j : ℕ) (h : j + 1 < (bs.get i).1),
        T (b ⟨i, ⟨j + 1, h⟩⟩) = (bs.get i).2 • b ⟨i, ⟨j + 1, h⟩⟩ + b ⟨i, ⟨j, by omega⟩⟩ := by
  constructor
  · intro i h
    refine b.repr.injective (Finsupp.ext fun r => ?_)
    rw [← LinearMap.toMatrix_apply, hb]
    exact (jor_repr_zero b (fun i => (bs.get i).2) i h r).symm
  · intro i j h
    refine b.repr.injective (Finsupp.ext fun r => ?_)
    rw [← LinearMap.toMatrix_apply, hb]
    exact (jor_repr_succ b (fun i => (bs.get i).2) i j h r).symm

 

theorem jordan_form_count {T : Module.End F V} {bs : List (ℕ × F)} (h : JorForm T bs) (μ : F)
    (m : ℕ) :
    jorRank T μ m = jorRank T μ (m + 1) +
      Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ m + 1 ≤ (bs.get i).1} := by
  obtain ⟨b, hb⟩ := h
  exact jor_count T b (fun i => (bs.get i).2) (jorForm_shift hb).1 (jorForm_shift hb).2 μ m

omit [Field F] in
 

theorem jor_card_split (l : List (ℕ × F)) (μ : F) (s : ℕ) :
    Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ s ≤ (l.get i).1} =
      Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ (l.get i).1 = s} +
        Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ s + 1 ≤ (l.get i).1} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : (l.get i).1 = s
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.ge⟩
      · exact ⟨h1, by omega⟩
  · refine Finset.disjoint_filter.2 fun i _ h1 h2 => ?_
    have := h1.2
    have := h2.2
    omega

 
theorem jordan_form_unique {T : Module.End F V} {bs bs' : List (ℕ × F)} (h : JorForm T bs)
    (h' : JorForm T bs') (hbs : ∀ p ∈ bs, 1 ≤ p.1) (hbs' : ∀ p ∈ bs', 1 ≤ p.1) :
    bs.Perm bs' := by
  classical
  have hcount : ∀ (l : List (ℕ × F)) (s : ℕ) (μ : F),
      Nat.card {i : Fin l.length // l.get i = (s, μ)} =
        Nat.card {i : Fin l.length // (l.get i).2 = μ ∧ (l.get i).1 = s} :=
    fun l s μ => Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi => ⟨by rw [hi], by rw [hi]⟩, fun hi => Prod.ext hi.2 hi.1⟩)
  have hzero : ∀ (l : List (ℕ × F)) (μ : F), (∀ p ∈ l, 1 ≤ p.1) →
      Nat.card {i : Fin l.length // l.get i = (0, μ)} = 0 := by
    intro l μ hl
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
    have := hl _ (List.mem_iff_get.2 ⟨i, rfl⟩)
    rw [hi] at this
    exact Nat.not_succ_le_zero 0 this
  refine List.perm_iff_count.2 fun a => ?_
  obtain ⟨s, μ⟩ := a
  rw [← List.ofFn_get bs, ← List.ofFn_get bs', List.count_ofFn, List.count_ofFn,
    ← Fintype.card_subtype, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  rcases s with _ | s
  · rw [hzero bs μ hbs, hzero bs' μ hbs']
  · have c1 := jordan_form_count h μ s
    have c2 := jordan_form_count h μ (s + 1)
    have c3 := jordan_form_count h' μ s
    have c4 := jordan_form_count h' μ (s + 1)
    have c5 := jor_card_split bs μ (s + 1)
    have c6 := jor_card_split bs' μ (s + 1)
    rw [hcount, hcount]
    omega

 

@[book "thm:jor-uniqueness"]
theorem jor_uniqueness {T : Module.End F V} {bs : List (ℕ × F)} (h : JorForm T bs) (μ : F)
    (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ k ≤ (bs.get i).1} =
        jorRank T μ (k - 1) - jorRank T μ k ∧
      (Nat.card {i : Fin bs.length // (bs.get i).2 = μ ∧ (bs.get i).1 = k} : ℤ) =
        jorRank T μ (k - 1) - 2 * jorRank T μ k + jorRank T μ (k + 1) ∧
      ∀ bs' : List (ℕ × F), JorForm T bs' → (∀ p ∈ bs, 1 ≤ p.1) → (∀ p ∈ bs', 1 ≤ p.1) →
        bs.Perm bs' := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have c1 := jordan_form_count h μ k
  have c2 := jordan_form_count h μ (k + 1)
  have c3 := jor_card_split bs μ (k + 1)
  rw [Nat.add_sub_cancel]
  exact ⟨by omega, by omega, fun bs' h' hbs hbs' => jordan_form_unique h h' hbs hbs'⟩

end Math3.A2
```
-/

/-!
## A2 Chapter 7: the rational canonical form

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch07Rational.lean) · 12 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 7 of the volume A2.

* The module `V_T` of an operator, and the dictionary between modules and operators: the
  submodules are the invariant subspaces, the module maps are the maps that commute with the
  operators, the polynomials that kill `V_T` are the multiples of `m_T`, and the submodule of a
  vector is its cyclic subspace.
* Cyclic subspaces, cyclic operators and companion matrices.
* The Smith form, the invariant factors, the rational canonical form and the elementary divisors.
* Similar matrices have equivalent characteristic matrices and the same invariant factors.
* The invariant factors, the similarity of two matrices and the minimal polynomial do not change
  when the field gets larger.

The basis of a cyclic subspace and its companion matrix, the characteristic polynomial of a
companion matrix, the gcds of the minors, the existence and the uniqueness of the Smith form,
the Smith form of a companion matrix, the presentation of `V_A`, the existence and the uniqueness
of the rational canonical form, the similarity test, the test for a cyclic operator, the
elementary divisor form and the Jordan form from the elementary divisors are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Math3.Core

 

namespace Math3.A2

open Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "def:rcf-module-of-operator"]
abbrev RcfModule (T : Module.End F V) : Type _ :=
  Module.AEval' T

 
theorem rcfModule_smul (T : Module.End F V) (p : F[X]) (v : V) :
    p • Module.AEval'.of T v = Module.AEval'.of T (aeval T p v) :=
  (Module.AEval.of_aeval_smul T p v).symm

 

 

@[book "def:rcf-cyclic-subspace"]
def rcfCyclic (T : Module.End F V) (v : V) : Submodule F V :=
  Submodule.span F (Set.range fun k : ℕ => (T ^ k) v)

 

@[book "def:rcf-cyclic-subspace"]
def RcfCyclicOperator (T : Module.End F V) : Prop :=
  ∃ v : V, rcfCyclic T v = ⊤

 
theorem mem_rcfCyclic (T : Module.End F V) (v w : V) :
    w ∈ rcfCyclic T v ↔ ∃ p : F[X], aeval T p v = w := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨X ^ k, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, by simp⟩
    | smul a x _ hx =>
      obtain ⟨p, rfl⟩ := hx
      exact ⟨C a * p, by simp⟩
  · rintro ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨n, rfl⟩)

 

@[book "def:rcf-companion"]
def rcfCompanion (p : F[X]) : Matrix (Fin p.natDegree) (Fin p.natDegree) F :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = p.natDegree then -p.coeff i else if (i : ℕ) = j + 1 then 1 else 0

 

 

@[book "prop:rcf-dictionary"]
theorem rcf_dictionary {V' : Type*} [AddCommGroup V'] [Module F V']
    (T : Module.End F V) (T' : Module.End F V') :
    (∀ W : Submodule F V,
      (∀ w ∈ W, T w ∈ W) ↔ ∀ p : F[X], ∀ w ∈ W, aeval T p w ∈ W) ∧
    (∀ S : V →ₗ[F] V',
      S ∘ₗ T = T' ∘ₗ S ↔ ∀ (p : F[X]) (v : V), S (aeval T p v) = aeval T' p (S v)) ∧
    (∀ p : F[X], (∀ v : V, aeval T p v = 0) ↔ minpoly F T ∣ p) ∧
    (∀ v w : V, w ∈ rcfCyclic T v ↔ ∃ p : F[X], aeval T p v = w) := by
  refine ⟨fun W => ⟨fun h p w hw => ?_, fun h w hw => ?_⟩,
    fun S => ⟨fun h p v => ?_, fun h => ?_⟩, fun p => ?_, mem_rcfCyclic T⟩
  · exact Polynomial.aeval_apply_smul_mem_of_le_comap hw p T (fun x hx => h x hx)
  · simpa using h X w hw
  · have hpow : ∀ (n : ℕ) (u : V), S ((T ^ n) u) = (T' ^ n) (S u) := by
      intro n
      induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]
        exact LinearMap.congr_fun h _
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial n a =>
      simp only [aeval_monomial, mul_apply_eq_comp, Module.algebraMap_end_apply, map_smul, hpow]
  · ext v
    simpa using h X v
  · rw [minpoly.dvd_iff, LinearMap.ext_iff]
    rfl

 

 

@[book "def:rcf-smith-form"]
def RcfSmithForm {m k : ℕ} (M : Matrix (Fin m) (Fin k) F[X]) : Prop :=
  (∀ (i : Fin m) (j : Fin k), (i : ℕ) ≠ j → M i j = 0) ∧
  (∀ (i : Fin m) (j : Fin k), (i : ℕ) = j → M i j = 0 ∨ (M i j).Monic) ∧
  (∀ (i : Fin m) (j : Fin k) (i' : Fin m) (j' : Fin k),
    (i : ℕ) = j → (i' : ℕ) = j' → (i : ℕ) ≤ i' → M i j ∣ M i' j')

 

@[book "def:rcf-invariant-factors"]
def RcfInvariantFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (d : List F[X]) : Prop :=
  ∃ P Q : Matrix (Fin n) (Fin n) F[X], IsUnit P.det ∧ IsUnit Q.det ∧
    RcfSmithForm (P * A.charmatrix * Q) ∧
    d = (List.ofFn fun i => (P * A.charmatrix * Q) i i).filter fun q => 1 ≤ q.natDegree

 

@[book "prop:rcf-similar-same"]
theorem rcf_similar_same {n : ℕ} (A S : Matrix (Fin n) (Fin n) F) (hS : IsUnit S.det) :
    (∃ P Q : Matrix (Fin n) (Fin n) F[X], IsUnit P.det ∧ IsUnit Q.det ∧
      (S * A * S⁻¹).charmatrix = P * A.charmatrix * Q) ∧
    ∀ d : List F[X], RcfInvariantFactors A d → RcfInvariantFactors (S * A * S⁻¹) d := by
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  have hSS' : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS
  have hcomm : (S * A * S⁻¹) * S = S * A := by rw [Matrix.mul_assoc, hSS', Matrix.mul_one]
  have h1 := Matrix.charmatrix_mul_map_C_of_mul_eq_mul hcomm
  have hP : S.map C * S⁻¹.map C = 1 := by
    rw [← Matrix.map_mul, hSS, Matrix.map_one _ (map_zero C) (map_one C)]
  have hP' : S⁻¹.map C * S.map C = 1 := by
    rw [← Matrix.map_mul, hSS', Matrix.map_one _ (map_zero C) (map_one C)]
  have hB : (S * A * S⁻¹).charmatrix = S.map C * A.charmatrix * S⁻¹.map C := by
    rw [← h1, Matrix.mul_assoc _ (S.map C) (S⁻¹.map C), hP, Matrix.mul_one]
  have hdet : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det → IsUnit (M.map C).det := by
    intro M hM
    have h := hM.map C
    rw [RingHom.map_det] at h
    exact h
  have hSi : IsUnit S⁻¹.det := Matrix.isUnit_nonsing_inv_det S hS
  refine ⟨⟨_, _, hdet S hS, hdet _ hSi, hB⟩, ?_⟩
  rintro d ⟨P, Q, hPd, hQd, hsm, rfl⟩
  have key : P * S⁻¹.map C * (S * A * S⁻¹).charmatrix * (S.map C * Q) =
      P * A.charmatrix * Q := by
    rw [hB]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (S⁻¹.map C) (S.map C), hP', Matrix.one_mul,
      ← Matrix.mul_assoc (S⁻¹.map C) (S.map C), hP', Matrix.one_mul]
  refine ⟨P * S⁻¹.map C, S.map C * Q, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hPd.mul (hdet _ hSi)
  · rw [Matrix.det_mul]
    exact (hdet S hS).mul hQd
  · rw [key]
    exact hsm
  · rw [key]

 

 

@[book "def:rcf-rational-form"]
def RcfRationalForm {ι : Type*} (M : Matrix ι ι F) : Prop :=
  ∃ (s : ℕ) (d : Fin s → F[X]) (e : ι ≃ Σ i : Fin s, Fin (d i).natDegree),
    (∀ i, (d i).Monic ∧ 1 ≤ (d i).natDegree) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    M = (Matrix.blockDiagonal' fun i => rcfCompanion (d i)).submatrix e e

section Elementary

variable [DecidableEq F]

 

@[book "def:rcf-elementary-divisors"]
def RcfElementaryDivisors {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (e : Multiset F[X]) : Prop :=
  ∃ d : List F[X], RcfInvariantFactors A d ∧
    e = (d : Multiset F[X]).bind fun p =>
      (UniqueFactorizationMonoid.normalizedFactors p).toFinset.val.map fun q =>
        q ^ (UniqueFactorizationMonoid.normalizedFactors p).count q

end Elementary

 

 
theorem rcf_rank_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (M.map f).rank = M.rank := by
  classical
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hP := Matrix.TransvectionStruct.det_toMatrix_prod L
  have hQ := Matrix.TransvectionStruct.det_toMatrix_prod L'
  set P := (L.map Matrix.TransvectionStruct.toMatrix).prod
  set Q := (L'.map Matrix.TransvectionStruct.toMatrix).prod
  have hdet : ∀ N : Matrix (Fin n) (Fin n) F, N.det = 1 → IsUnit (N.map f).det := by
    intro N hN
    have h1 : (N.map f).det = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hN, map_one]
    rw [h1]
    exact isUnit_one
  rw [h, Matrix.map_mul, Matrix.map_mul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hdet Q hQ),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hdet P hP),
    Matrix.rank_mul_eq_left_of_isUnit_det _ _ (hQ ▸ isUnit_one),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (hP ▸ isUnit_one),
    Matrix.diagonal_map (map_zero f), Matrix.rank_diagonal, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)

 
theorem rcf_aeval_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ} (A : Matrix (Fin n) (Fin n) F)
    (p : F[X]) : aeval (A.map f) (p.map f) = (aeval A p).map f := by
  have hc : (algebraMap K (Matrix (Fin n) (Fin n) K)).comp f =
      f.mapMatrix.comp (algebraMap F (Matrix (Fin n) (Fin n) F)) := by
    refine RingHom.ext fun a => Matrix.ext fun i j => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
    by_cases hij : i = j <;> simp [hij]
  have h := Polynomial.map_aeval_eq_aeval_map hc p A
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at h
  exact h.symm

 

theorem rcf_finrank_range [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Fintype ι]
    (I : ι → Ideal F[X]) (φ : RcfModule T ≃ₗ[F[X]] ∀ i, F[X] ⧸ I i) (r : F[X]) :
    Module.finrank F (LinearMap.range (aeval T r)) +
      ∑ i, Module.finrank F (F[X] ⧸ (I i ⊔ Ideal.span {r})) = Module.finrank F V := by
  let g : V →ₗ[F] ∀ i, F[X] ⧸ (I i ⊔ Ideal.span {r}) :=
    (LinearMap.pi fun i => (Ideal.Quotient.factorₐ F
      (le_sup_left : I i ≤ I i ⊔ Ideal.span {r})).toLinearMap ∘ₗ LinearMap.proj i) ∘ₗ
      (φ.restrictScalars F).toLinearMap ∘ₗ (Module.AEval'.of T).toLinearMap
  have hg : ∀ v i, g v i = Ideal.Quotient.factor
      (le_sup_left : I i ≤ I i ⊔ Ideal.span {r}) (φ (Module.AEval'.of T v) i) := fun _ _ => rfl
  have hφ : ∀ v, φ (Module.AEval'.of T (aeval T r v)) = r • φ (Module.AEval'.of T v) := by
    intro v
    rw [← rcfModule_smul, map_smul]
  have hsurj : LinearMap.range g = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    choose a ha using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨(Module.AEval'.of T).symm (φ.symm fun i => Ideal.Quotient.mk (I i) (a i)), ?_⟩
    funext i
    rw [hg, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Ideal.Quotient.factor_mk,
      ha]
  have hker : LinearMap.ker g = LinearMap.range (aeval T r) := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      have hc : ∀ i, ∃ c : F[X],
          φ (Module.AEval'.of T x) i = Ideal.Quotient.mk (I i) (r * c) := by
        intro i
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (φ (Module.AEval'.of T x) i)
        have h0 := congrFun hx i
        rw [hg, ← ha, Ideal.Quotient.factor_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem,
          Submodule.mem_sup] at h0
        obtain ⟨u, hu, w, hw, rfl⟩ := h0
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hw
        refine ⟨c, ?_⟩
        rw [← ha, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add, mul_comm]
      choose c hc using hc
      refine ⟨(Module.AEval'.of T).symm (φ.symm fun i => Ideal.Quotient.mk (I i) (c i)), ?_⟩
      apply (Module.AEval'.of T).injective
      apply φ.injective
      rw [hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      funext i
      rw [hc]
      rfl
    · rintro ⟨v, rfl⟩
      funext i
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (φ (Module.AEval'.of T v) i)
      rw [hg, hφ, Pi.smul_apply, ← hc]
      change Ideal.Quotient.mk _ (r * c) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self r)))
  have hfin : ∀ i, Module.Finite F (F[X] ⧸ (I i ⊔ Ideal.span {r})) := fun i =>
    Module.Finite.of_surjective (LinearMap.proj i ∘ₗ g)
      ((Function.surjective_eval i).comp (LinearMap.range_eq_top.mp hsurj))
  have h := LinearMap.finrank_range_add_finrank_ker g
  rw [hsurj, finrank_top, hker, Module.finrank_pi_fintype] at h
  rw [add_comm]
  exact h

 
theorem rcf_finrank_sup {p q : F[X]} (hp : Irreducible p) (hq : Irreducible q) (e j : ℕ)
    [Decidable (Associated p q)] :
    Module.finrank F (F[X] ⧸ (Ideal.span {p ^ e} ⊔ Ideal.span {q ^ j})) =
      if Associated p q then min e j * q.natDegree else 0 := by
  split_ifs with h
  · rw [Ideal.span_singleton_eq_span_singleton.mpr (h.pow_pow (n := e))]
    rcases le_total e j with hej | hej
    · rw [sup_eq_left.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow q hej)),
        finrank_quotient_span_eq_natDegree, natDegree_pow, min_eq_left hej]
    · rw [sup_eq_right.mpr (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow q hej)),
        finrank_quotient_span_eq_natDegree, natDegree_pow, min_eq_right hej]
  · have hc : IsCoprime (p ^ e) (q ^ j) :=
      (hp.coprime_iff_not_dvd.mpr fun hd => h (hp.associated_of_dvd hq hd)).pow
    rw [Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_span_singleton_iff _ _).mpr hc)]
    have : Subsingleton (F[X] ⧸ (⊤ : Ideal F[X])) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton

 

theorem rcf_card_factors [FiniteDimensional F V] (T : Module.End F V) {ι : Type*} [Finite ι]
    (p : ι → F[X]) (hp : ∀ i, Irreducible (p i)) (e : ι → ℕ)
    (φ : RcfModule T ≃ₗ[F[X]] ∀ i, F[X] ⧸ Ideal.span {p i ^ e i}) {q : F[X]} (hq : Irreducible q)
    (k : ℕ) :
    (Nat.card {i // Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)}} : ℤ) * q.natDegree =
      Module.finrank F (LinearMap.range (aeval T (q ^ k))) +
        Module.finrank F (LinearMap.range (aeval T (q ^ (k + 2)))) -
        2 * Module.finrank F (LinearMap.range (aeval T (q ^ (k + 1)))) := by
  classical
  have := Fintype.ofFinite ι
  have hr : ∀ j, (Module.finrank F (LinearMap.range (aeval T (q ^ j))) : ℤ) =
      Module.finrank F V -
        ∑ i, ((if Associated (p i) q then min (e i) j * q.natDegree else 0 : ℕ) : ℤ) := by
    intro j
    rw [← rcf_finrank_range T _ φ (q ^ j), Nat.cast_add, Nat.cast_sum, eq_sub_iff_add_eq]
    simp only [rcf_finrank_sup (hp _) hq]
  have hiff : ∀ i, Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)} ↔
      Associated (p i) q ∧ e i = k + 1 := by
    intro i
    rw [Ideal.span_singleton_eq_span_singleton]
    constructor
    · intro h
      have hpq := h.of_pow_associated_of_prime' (hp i).prime hq.prime k.succ_pos
      have h2 : Associated (q ^ e i) (q ^ (k + 1)) := (hpq.pow_pow (n := e i)).symm.trans h
      exact ⟨hpq, le_antisymm ((pow_dvd_pow_iff hq.ne_zero hq.not_isUnit).mp h2.dvd)
        ((pow_dvd_pow_iff hq.ne_zero hq.not_isUnit).mp h2.symm.dvd)⟩
    · rintro ⟨h, he⟩
      rw [he]
      exact h.pow_pow
  rw [hr, hr, hr, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]
  have hterm : ∀ i, (((if Ideal.span {p i ^ e i} = Ideal.span {q ^ (k + 1)} then 1 else 0 : ℕ) : ℤ)
      * q.natDegree) =
      2 * ((if Associated (p i) q then min (e i) (k + 1) * q.natDegree else 0 : ℕ) : ℤ) -
        ((if Associated (p i) q then min (e i) k * q.natDegree else 0 : ℕ) : ℤ) -
        ((if Associated (p i) q then min (e i) (k + 2) * q.natDegree else 0 : ℕ) : ℤ) := by
    intro i
    simp only [hiff]
    by_cases h : Associated (p i) q
    · simp only [h, true_and, ite_true, Nat.cast_mul]
      have h3 : (((if e i = k + 1 then 1 else 0 : ℕ) : ℤ)) =
          2 * (min (e i) (k + 1) : ℕ) - (min (e i) k : ℕ) - (min (e i) (k + 2) : ℕ) := by
        split_ifs <;> omega
      rw [h3]
      ring
    · simp [h]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

 

theorem rcf_pi_equiv {R : Type*} [CommRing R] {ι κ : Type*} [Finite ι] [Finite κ]
    (I : ι → Ideal R) (J : κ → Ideal R)
    (h : ∀ a : Ideal R, a ≠ ⊤ → Nat.card {i // I i = a} = Nat.card {j // J j = a}) :
    Nonempty ((∀ i, R ⧸ I i) ≃ₗ[R] ∀ j, R ⧸ J j) := by
  classical
  have hdrop : ∀ {μ : Type _} (I : μ → Ideal R),
      Nonempty ((∀ i, R ⧸ I i) ≃ₗ[R] ∀ i : {i // I i ≠ ⊤}, R ⧸ I i) := by
    intro μ I
    refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun i : {i // I i ≠ ⊤} => LinearMap.proj i.1)
      ⟨fun x y hxy => funext fun i => ?_, fun y => ?_⟩⟩
    · by_cases hi : I i = ⊤
      · have : Subsingleton (R ⧸ I i) := Ideal.Quotient.subsingleton_iff.mpr hi
        exact Subsingleton.elim _ _
      · exact congrFun hxy ⟨i, hi⟩
    · refine ⟨fun i => if hi : I i ≠ ⊤ then y ⟨i, hi⟩ else 0, funext fun i => ?_⟩
      exact dite_eq_left i.2
  have hdrop' : Nonempty ((∀ j, R ⧸ J j) ≃ₗ[R] ∀ j : {j // J j ≠ ⊤}, R ⧸ J j) := by
    refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun i : {i // J i ≠ ⊤} => LinearMap.proj i.1)
      ⟨fun x y hxy => funext fun i => ?_, fun y => ?_⟩⟩
    · by_cases hi : J i = ⊤
      · have : Subsingleton (R ⧸ J i) := Ideal.Quotient.subsingleton_iff.mpr hi
        exact Subsingleton.elim _ _
      · exact congrFun hxy ⟨i, hi⟩
    · refine ⟨fun i => if hi : J i ≠ ⊤ then y ⟨i, hi⟩ else 0, funext fun i => ?_⟩
      exact dite_eq_left i.2
  have hfib : ∀ a : Ideal R, Nonempty ({i : {i // I i ≠ ⊤} // I i = a} ≃
      {j : {j // J j ≠ ⊤} // J j = a}) := by
    intro a
    by_cases ha : a = ⊤
    · have h1 : IsEmpty {i : {i // I i ≠ ⊤} // I i = a} := ⟨fun x => x.1.2 (x.2.trans ha)⟩
      have h2 : IsEmpty {j : {j // J j ≠ ⊤} // J j = a} := ⟨fun x => x.1.2 (x.2.trans ha)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
    · obtain ⟨σ⟩ := Finite.card_eq.mp (h a ha)
      exact ⟨(Equiv.subtypeSubtypeEquivSubtype fun hx => hx ▸ ha).trans
        (σ.trans (Equiv.subtypeSubtypeEquivSubtype fun hx => hx ▸ ha).symm)⟩
  let σ : {i // I i ≠ ⊤} ≃ {j // J j ≠ ⊤} := Equiv.ofFiberEquiv fun a => (hfib a).some
  have hσ : ∀ i, J (σ i) = I i := fun i => Equiv.ofFiberEquiv_map (fun a => (hfib a).some) i
  obtain ⟨α⟩ := hdrop I
  obtain ⟨β⟩ := hdrop'
  exact ⟨α.trans (((LinearEquiv.piCongrRight fun i =>
    Submodule.quotEquivOfEq _ _ (hσ i).symm).trans
      (LinearEquiv.piCongrLeft R (fun j : {j // J j ≠ ⊤} => R ⧸ J j) σ)).trans β.symm)⟩

 

theorem rcf_similar_of_rank {n : ℕ} (A B : Matrix (Fin n) (Fin n) F)
    (h : ∀ r : F[X], (aeval A r).rank = (aeval B r).rank) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * B * P⁻¹ := by
  classical
  have hrank : ∀ (M : Matrix (Fin n) (Fin n) F) (r : F[X]),
      Module.finrank F (LinearMap.range (aeval (Matrix.toLin' M) r)) = (aeval M r).rank := by
    intro M r
    have h1 : aeval (Matrix.toLin' M) r = Matrix.toLin' (aeval M r) :=
      aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := F) (n := Fin n)) M r
    rw [h1, Matrix.toLin'_apply', Matrix.rank]
  have hdec : ∀ M : Matrix (Fin n) (Fin n) F, ∃ (ι : Type _) (_ : Fintype ι) (p : ι → F[X])
      (_ : ∀ i, Irreducible (p i)) (e : ι → ℕ),
      Nonempty (RcfModule (Matrix.toLin' M) ≃ₗ[F[X]] ∀ i, F[X] ⧸ Ideal.span {p i ^ e i}) := by
    intro M
    obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion
      (Module.AEval.isTorsion_of_finiteDimensional F (Fin n → F) (Matrix.toLin' M))
    exact ⟨ι, hι, p, hp, e, ⟨φ.trans (DirectSum.linearEquivFunOnFintype F[X] ι _)⟩⟩
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := hdec A
  obtain ⟨κ, _, q, hq, d, ⟨ψ⟩⟩ := hdec B
  have hcount : ∀ r : F[X], Irreducible r → ∀ k,
      Nat.card {i // Ideal.span {p i ^ e i} = Ideal.span {r ^ (k + 1)}} =
        Nat.card {j // Ideal.span {q j ^ d j} = Ideal.span {r ^ (k + 1)}} := by
    intro r hr k
    have h1 := rcf_card_factors _ p hp e φ hr k
    have h2 := rcf_card_factors _ q hq d ψ hr k
    simp only [hrank, h] at h1 h2
    have h3 : (r.natDegree : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hr.natDegree_pos.ne'
    exact Nat.cast_injective (R := ℤ) (mul_right_cancel₀ h3 (h1.trans h2.symm))
  have hexp : ∀ (r : F[X]) (k : ℕ), Ideal.span {r ^ k} ≠ ⊤ → ∃ m, k = m + 1 := by
    intro r k hk
    refine Nat.exists_eq_succ_of_ne_zero ?_
    rintro rfl
    exact hk (by rw [pow_zero, Ideal.span_singleton_one])
  obtain ⟨ω⟩ := rcf_pi_equiv (fun i => Ideal.span {p i ^ e i}) (fun j => Ideal.span {q j ^ d j}) (by
    intro a ha
    by_cases h1 : ∃ i, Ideal.span {p i ^ e i} = a
    · obtain ⟨i, rfl⟩ := h1
      obtain ⟨m, hm⟩ := hexp _ _ ha
      rw [hm]
      exact hcount _ (hp i) m
    by_cases h2 : ∃ j, Ideal.span {q j ^ d j} = a
    · obtain ⟨j, rfl⟩ := h2
      obtain ⟨m, hm⟩ := hexp _ _ ha
      rw [hm]
      exact hcount _ (hq j) m
    have h3 : IsEmpty {i // Ideal.span {p i ^ e i} = a} := ⟨fun x => h1 ⟨x.1, x.2⟩⟩
    have h4 : IsEmpty {j // Ideal.span {q j ^ d j} = a} := ⟨fun x => h2 ⟨x.1, x.2⟩⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty])
  let χ : RcfModule (Matrix.toLin' A) ≃ₗ[F[X]] RcfModule (Matrix.toLin' B) :=
    φ.trans (ω.trans ψ.symm)
  let ε : (Fin n → F) ≃ₗ[F] (Fin n → F) := (Module.AEval'.of (Matrix.toLin' A)).trans
    ((χ.restrictScalars F).trans (Module.AEval'.of (Matrix.toLin' B)).symm)
  have hε' : ∀ v, Module.AEval'.of (Matrix.toLin' B) (ε v) =
      χ (Module.AEval'.of (Matrix.toLin' A) v) := fun v => LinearEquiv.apply_symm_apply _ _
  have hε : ∀ v, ε (Matrix.toLin' A v) = Matrix.toLin' B (ε v) := by
    intro v
    apply (Module.AEval'.of (Matrix.toLin' B)).injective
    rw [hε', ← Module.AEval'.X_smul_of, ← Module.AEval'.X_smul_of, map_smul, hε']
  have hcomm : ε.toLinearMap ∘ₗ Matrix.toLin' A = Matrix.toLin' B ∘ₗ ε.toLinearMap :=
    LinearMap.ext hε
  have hm := congrArg LinearMap.toMatrix' hcomm
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin'] at hm
  have hPQ : LinearMap.toMatrix' ε.symm.toLinearMap * LinearMap.toMatrix' ε.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have hu := Matrix.isUnit_det_of_right_inverse hPQ
  refine ⟨_, hu, ?_⟩
  rw [Matrix.inv_eq_right_inv hPQ, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]

 
theorem rcf_minpoly_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : minpoly K (A.map f) = (minpoly F A).map f := by
  let _ := f.toAlgebra
  have hf : ∀ (a : F) (c : K), a • c = c * f a := fun a c => mul_comm _ _
  have hA : IsIntegral F A := Algebra.IsIntegral.isIntegral A
  have hAK : IsIntegral K (A.map f) := Algebra.IsIntegral.isIntegral _
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K)
    (LinearMap.ker_eq_bot.mpr f.injective)
  have hl1 : l 1 = 1 := by
    have h := LinearMap.congr_fun hl (1 : F)
    rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one] at h
  set g := minpoly K (A.map f) with hg
  have hgm : g.Monic := minpoly.monic hAK
  let h : F[X] := ∑ i ∈ Finset.range (g.natDegree + 1), monomial i (l (g.coeff i))
  have hdeg : h.natDegree ≤ g.natDegree := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hcoeff : h.coeff g.natDegree = 1 := by
    have h1 : h.coeff g.natDegree =
        ∑ i ∈ Finset.range (g.natDegree + 1), (monomial i (l (g.coeff i))).coeff g.natDegree :=
      finsetSum_coeff _ _ _
    rw [h1, Finset.sum_eq_single g.natDegree, coeff_monomial_same, hgm.coeff_natDegree, hl1]
    · intro i _ hi
      simp [coeff_monomial, hi]
    · intro hi
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hi
  have hmonic : h.Monic := monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff
  have hzero : aeval A h = 0 := by
    ext a b
    have h0 : aeval (A.map f) g = 0 := minpoly.aeval K (A.map f)
    have hpow : ∀ i : ℕ, A.map f ^ i = (A ^ i).map f := fun i => (map_pow f.mapMatrix A i).symm
    rw [aeval_eq_sum_range] at h0
    have h1 := congrArg l (congrFun (congrFun h0 a) b)
    rw [Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero] at h1
    simp only [h, map_sum, aeval_monomial, Matrix.sum_apply, Matrix.zero_apply]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpow, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← hf, map_smul,
      ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hle : (minpoly F A).natDegree ≤ g.natDegree :=
    (natDegree_le_natDegree (minpoly.min F A hmonic hzero)).trans hdeg
  have hdvd : g ∣ (minpoly F A).map f := minpoly.dvd _ _ (by
    rw [rcf_aeval_map, minpoly.aeval]
    exact Matrix.map_zero _ (map_zero f))
  exact (eq_of_monic_of_dvd_of_natDegree_le hgm ((minpoly.monic hA).map f) hdvd
    (by rwa [natDegree_map])).symm

 

theorem rcf_invariantFactors_map {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (d : List F[X]) (h : RcfInvariantFactors A d) :
    RcfInvariantFactors (A.map f) (d.map (Polynomial.map f)) := by
  obtain ⟨P, Q, hP, hQ, ⟨h0, hm, hd⟩, rfl⟩ := h
  set g : F[X] →+* K[X] := Polynomial.mapRingHom f
  have key : P.map g * (A.map f).charmatrix * Q.map g = (P * A.charmatrix * Q).map g := by
    rw [Matrix.charmatrix_map, Matrix.map_mul, Matrix.map_mul]
    rfl
  refine ⟨P.map g, Q.map g, ?_, ?_, ?_, ?_⟩
  · have h := hP.map g
    rw [RingHom.map_det] at h
    exact h
  · have h := hQ.map g
    rw [RingHom.map_det] at h
    exact h
  · rw [key]
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j i' j' hij hij' hii' => ?_⟩
    · simp [h0 i j hij, g]
    · rcases hm i j hij with h | h
      · left
        simp [h, g]
      · right
        exact h.map f
    · exact Polynomial.map_dvd f (hd i j i' j' hij hij' hii')
  · rw [key]
    have hfun : (fun i => (P * A.charmatrix * Q).map g i i) =
        g ∘ fun i => (P * A.charmatrix * Q) i i := rfl
    have hpr : ((fun q : K[X] => decide (1 ≤ q.natDegree)) ∘ g) =
        fun q => decide (1 ≤ q.natDegree) := by
      funext q
      simp [g, Polynomial.natDegree_map]
    rw [hfun, ← List.map_ofFn, List.filter_map, hpr]
    rfl

 

@[book "thm:rcf-field-independent"]
theorem rcf_field_independent {K : Type*} [Field K] (f : F →+* K) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F) :
    (∀ d : List F[X], RcfInvariantFactors A d →
      RcfInvariantFactors (A.map f) (d.map (Polynomial.map f))) ∧
    ((∃ S : Matrix (Fin n) (Fin n) K, IsUnit S.det ∧ A.map f = S * B.map f * S⁻¹) →
      ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * B * P⁻¹) ∧
    minpoly K (A.map f) = (minpoly F A).map f := by
  refine ⟨rcf_invariantFactors_map f A, ?_, rcf_minpoly_map f A⟩
  rintro ⟨S, hS, hAB⟩
  refine rcf_similar_of_rank A B fun r => ?_
  have hs : SemiconjBy S (B.map f) (A.map f) := by
    rw [SemiconjBy, hAB, Matrix.mul_assoc _ S⁻¹ S, Matrix.nonsing_inv_mul S hS, Matrix.mul_one]
  have hr : ∀ p : K[X], S * aeval (B.map f) p = aeval (A.map f) p * S := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial m a =>
      rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, Matrix.mul_smul,
        Matrix.smul_mul, (hs.pow_right m).eq]
  rw [← rcf_rank_map f (aeval A r), ← rcf_rank_map f (aeval B r), ← rcf_aeval_map, ← rcf_aeval_map,
    ← Matrix.rank_mul_eq_left_of_isUnit_det S _ hS, ← hr,
    Matrix.rank_mul_eq_right_of_isUnit_det S _ hS]

end Math3.A2
```
-/

/-!
## A2 Chapter 8: complex inner products

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch08Complex.lean) · 16 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 8 of the volume A2.

* Hermitian inner products, with their link to Mathlib's `InnerProductSpace ℂ`, and the
  conjugate transpose of a complex matrix.
* The Cauchy-Schwarz inequality with its case of equality, the polarization identity and
  Bessel's inequality.
* The Riesz representation of a linear functional, and the existence and the uniqueness of the
  adjoint.
* Unitary operators and matrices, and three tests for a unitary operator.
* Self-adjoint operators and Hermitian matrices: the values `⟨v, Tv⟩` and the eigenvalues are
  real, and eigenvectors for different eigenvalues are orthogonal.
* The discrete Fourier transform.

The case of equality in Bessel's inequality, the formula for the Riesz vector in an orthonormal
basis, the tests for a unitary operator by orthonormal bases and by the columns of a matrix, and
the unitarity of the Fourier matrix are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.Core

 

namespace Math3.A2

open scoped InnerProductSpace ComplexConjugate Matrix

 

 

@[book "def:cip-hermitian-inner-product"]
structure CipHermitian (E : Type*) [AddCommGroup E] [Module ℂ E] where
   
  inner : E → E → ℂ
   
  add_right : ∀ u v w : E, inner u (v + w) = inner u v + inner u w
   
  smul_right : ∀ (c : ℂ) (u v : E), inner u (c • v) = c * inner u v
   
  conj_symm : ∀ u v : E, inner v u = conj (inner u v)
   
  nonneg : ∀ v : E, (inner v v).im = 0 ∧ 0 ≤ (inner v v).re
   
  definite : ∀ v : E, inner v v = 0 → v = 0

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

 
def cipHermitianOfInner : CipHermitian V where
  inner u v := ⟪u, v⟫_ℂ
  add_right u v w := inner_add_right u v w
  smul_right c u v := inner_smul_right u v c
  conj_symm u v := (inner_conj_symm v u).symm
  nonneg v := ⟨by simpa using inner_self_im (𝕜 := ℂ) v,
    by simpa using inner_self_nonneg (𝕜 := ℂ) (x := v)⟩
  definite _ h := inner_self_eq_zero.mp h

 

@[book "def:cip-conjugate-transpose"]
abbrev cipConjTranspose {m n : Type*} (A : Matrix m n ℂ) : Matrix n m ℂ :=
  Aᴴ

 
theorem cipConjTranspose_apply {m n : Type*} (A : Matrix m n ℂ) (j : n) (k : m) :
    cipConjTranspose A j k = conj (A k j) :=
  rfl

 

 

@[book "thm:cip-cauchy-schwarz"]
theorem cip_cauchy_schwarz (u v : V) :
    ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ ∧
      (‖⟪u, v⟫_ℂ‖ = ‖u‖ * ‖v‖ ↔ ∃ c : ℂ, v = c • u ∨ u = c • v) := by
  refine ⟨norm_inner_le_norm u v, ?_⟩
  by_cases hu : u = 0
  · subst hu
    simp only [inner_zero_left, norm_zero, zero_mul, true_iff]
    exact ⟨0, Or.inr (zero_smul ℂ v).symm⟩
  by_cases hv : v = 0
  · subst hv
    simp only [inner_zero_right, norm_zero, mul_zero, true_iff]
    exact ⟨0, Or.inl (zero_smul ℂ u).symm⟩
  rw [norm_inner_eq_norm_iff hu hv]
  constructor
  · rintro ⟨r, -, h⟩
    exact ⟨r, Or.inl h⟩
  · rintro ⟨c, h | h⟩
    · refine ⟨c, ?_, h⟩
      rintro rfl
      exact hv (by simpa using h)
    · have hc : c ≠ 0 := by
        rintro rfl
        exact hu (by simpa using h)
      refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
      rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

 

@[book "prop:cip-polarization"]
theorem cip_polarization (u v : V) :
    ⟪u, v⟫_ℂ = ((‖u + v‖ : ℂ) ^ 2 - (‖v - u‖ : ℂ) ^ 2
      + Complex.I * (‖Complex.I • u + v‖ : ℂ) ^ 2
      - Complex.I * (‖v - Complex.I • u‖ : ℂ) ^ 2) / 4 := by
  have h1 : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
  have h2 : ‖Complex.I • u + v‖ = ‖u - Complex.I • v‖ := by
    have : Complex.I • u + v = Complex.I • (u - Complex.I • v) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    rw [this, norm_smul, Complex.norm_I, one_mul]
  have h3 : ‖v - Complex.I • u‖ = ‖u + Complex.I • v‖ := by
    have : v - Complex.I • u = (-Complex.I) • (u + Complex.I • v) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
      abel
    rw [this, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [h1, h2, h3, inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [RCLike.I_to_complex, Complex.coe_algebraMap]
  ring

 

@[book "prop:cip-bessel"]
theorem cip_bessel {ι : Type*} {e : ι → V} (he : Orthonormal ℂ e) (s : Finset ι) (v : V) :
    ∑ k ∈ s, ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 :=
  Orthonormal.sum_inner_products_le v he

 

 

@[book "thm:cip-riesz"]
theorem cip_riesz [FiniteDimensional ℂ V] (φ : V →ₗ[ℂ] ℂ) :
    ∃! u : V, ∀ v : V, φ v = ⟪u, v⟫_ℂ := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  refine ⟨(InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap φ),
    fun v => ?_, fun u hu => ?_⟩
  · rw [InnerProductSpace.toDual_symm_apply]
    rfl
  · apply ext_inner_right (𝕜 := ℂ)
    intro v
    rw [← hu v, InnerProductSpace.toDual_symm_apply]
    rfl

 

@[book "thm:cip-adjoint-exists"]
theorem cip_adjoint_exists [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (T : V →ₗ[ℂ] W) :
    (∀ (w : W) (v : V), ⟪LinearMap.adjoint T w, v⟫_ℂ = ⟪w, T v⟫_ℂ) ∧
    ∀ S : W → V, (∀ (w : W) (v : V), ⟪S w, v⟫_ℂ = ⟪w, T v⟫_ℂ) → S = LinearMap.adjoint T := by
  refine ⟨fun w v => LinearMap.adjoint_inner_left T v w, fun S hS => ?_⟩
  funext w
  apply ext_inner_right (𝕜 := ℂ)
  intro v
  rw [hS, LinearMap.adjoint_inner_left]

 

@[book "def:cip-adjoint"]
noncomputable abbrev cipAdjoint [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (T : V →ₗ[ℂ] W) : W →ₗ[ℂ] V :=
  LinearMap.adjoint T

 

 

@[book "def:cip-unitary"]
def CipUnitary (U : V →ₗ[ℂ] V) : Prop :=
  ∀ u v : V, ⟪U u, U v⟫_ℂ = ⟪u, v⟫_ℂ

 

@[book "def:cip-unitary"]
def CipUnitaryMatrix {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  Uᴴ * U = 1

 
theorem cipUnitaryMatrix_iff {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    CipUnitaryMatrix U ↔ U ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  rfl

 

@[book "thm:cip-unitary-equivalent"]
theorem cip_unitary_equivalent [FiniteDimensional ℂ V] (U : V →ₗ[ℂ] V) :
    (CipUnitary U ↔ ∀ v : V, ‖U v‖ = ‖v‖) ∧
    (CipUnitary U ↔ LinearMap.adjoint U * U = 1) ∧
    (CipUnitary U ↔ U * LinearMap.adjoint U = 1 ∧ LinearMap.adjoint U * U = 1) := by
  have h13 : CipUnitary U ↔ LinearMap.adjoint U * U = 1 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro u
      apply ext_inner_right (𝕜 := ℂ)
      intro v
      calc ⟪(LinearMap.adjoint U * U) u, v⟫_ℂ = ⟪U u, U v⟫_ℂ :=
            LinearMap.adjoint_inner_left U v (U u)
        _ = ⟪u, v⟫_ℂ := h u v
        _ = ⟪(1 : V →ₗ[ℂ] V) u, v⟫_ℂ := rfl
    · intro h u v
      calc ⟪U u, U v⟫_ℂ = ⟪(LinearMap.adjoint U * U) u, v⟫_ℂ :=
            (LinearMap.adjoint_inner_left U v (U u)).symm
        _ = ⟪u, v⟫_ℂ := by rw [h]; rfl
  refine ⟨(LinearMap.norm_map_iff_inner_map_map U).symm, h13, ?_⟩
  rw [h13]
  exact ⟨fun h => ⟨mul_eq_one_comm.mp h, h⟩, And.right⟩

 

 

@[book "def:cip-self-adjoint"]
def CipSelfAdjoint (T : V →ₗ[ℂ] V) : Prop :=
  ∀ u v : V, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ

 

@[book "def:cip-self-adjoint"]
def CipHermitianMatrix {n : Type*} (A : Matrix n n ℂ) : Prop :=
  Aᴴ = A

 
theorem cipSelfAdjoint_iff (T : V →ₗ[ℂ] V) : CipSelfAdjoint T ↔ T.IsSymmetric :=
  Iff.rfl

 
theorem cipHermitianMatrix_iff {n : Type*} (A : Matrix n n ℂ) :
    CipHermitianMatrix A ↔ A.IsHermitian :=
  Iff.rfl

 

@[book "thm:cip-self-adjoint-real"]
theorem cip_self_adjoint_real (T : V →ₗ[ℂ] V) :
    (CipSelfAdjoint T →
      (∀ v : V, (⟪v, T v⟫_ℂ).im = 0) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0) ∧
      ∀ (a b : ℂ) (u v : V), a ≠ b → T u = a • u → T v = b • v → ⟪u, v⟫_ℂ = 0) ∧
    ((∀ v : V, (⟪v, T v⟫_ℂ).im = 0) → CipSelfAdjoint T) := by
  refine ⟨fun hT => ⟨fun v => ?_, fun μ hμ => ?_, fun a b u v hab hu hv => ?_⟩, fun h => ?_⟩
  · have hT' : T.IsSymmetric := hT
    have h := (LinearMap.isSymmetric_iff_inner_map_self_real T).mp hT' v
    rw [← hT' v v]
    exact Complex.conj_eq_iff_im.mp h
  · have hT' : T.IsSymmetric := hT
    exact Complex.conj_eq_iff_im.mp (hT'.conj_eigenvalue_eq_self hμ)
  · have hT' : T.IsSymmetric := hT
    exact hT'.orthogonalFamily_eigenspaces hab ⟨u, Module.End.mem_eigenspace_iff.mpr hu⟩
      ⟨v, Module.End.mem_eigenspace_iff.mpr hv⟩
  · refine (LinearMap.isSymmetric_iff_inner_map_self_real T).mpr fun v => ?_
    rw [Complex.conj_eq_iff_im, ← inner_conj_symm, Complex.conj_im, h v, neg_zero]

 

 

@[book "def:cip-dft"]
noncomputable def cipDFT {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  fun k => ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
    ∑ j : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / N) * x j

end Math3.A2
```
-/

/-!
## A2 Chapter 9: the spectral theorems

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch09Spectral.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 9 of the volume A2.

* Schur forms of a complex matrix.
* Normal operators and normal matrices, the norm test for a normal operator, and the kernel, the
  eigenvectors and the orthogonality of the eigenvectors of a normal operator.
* Schur's theorem, for operators and for matrices, by induction on the dimension.
* A normal upper triangular matrix is diagonal, and the complex spectral theorem, for operators
  and for matrices.
* Positive and positive definite operators, with their link to Mathlib's
  `LinearMap.IsPositive`, and square roots.
* Positive operators have eigenvalues at least `0`, `R^* R` is positive, and a positive square
  root `R` of `T` gives `T = R^* R`.
* Polar decompositions.

The real normal form, commuting normal operators, the existence and the uniqueness of the
positive square root, the existence of the polar decomposition and the singular value
decomposition are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.UnitaryGroup
import Math3.A2.Ch08Complex

 

namespace Math3.A2

open scoped InnerProductSpace ComplexConjugate Matrix

 

 

@[book "def:spec-schur-form"]
def SpecSchurForm {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  T.BlockTriangular id ∧ ∃ Q ∈ Matrix.unitaryGroup (Fin n) ℂ, A = Q * T * Qᴴ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

 

 
@[book "def:spec-normal"]
def SpecNormal (T : V →ₗ[ℂ] V) : Prop :=
  LinearMap.adjoint T * T = T * LinearMap.adjoint T

 

@[book "def:spec-normal"]
def SpecNormalMatrix {n : Type*} [Fintype n] (A : Matrix n n ℂ) : Prop :=
  Aᴴ * A = A * Aᴴ

 
theorem specNormalMatrix_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    SpecNormalMatrix A ↔ IsStarNormal A := by
  rw [isStarNormal_iff, Matrix.star_eq_conjTranspose]
  rfl

 
theorem norm_sq_eq_re_inner_adjoint_mul (T : V →ₗ[ℂ] V) (v : V) :
    (‖T v‖ : ℂ) ^ 2 = ⟪(LinearMap.adjoint T * T) v, v⟫_ℂ := by
  rw [mul_apply_eq_comp, LinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  rfl

 

@[book "prop:spec-normal-norm"]
theorem spec_normal_norm (T : V →ₗ[ℂ] V) :
    SpecNormal T ↔ ∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖ := by
  have key : ∀ v : V, (‖LinearMap.adjoint T v‖ : ℂ) ^ 2 =
      ⟪(T * LinearMap.adjoint T) v, v⟫_ℂ := by
    intro v
    have h := norm_sq_eq_re_inner_adjoint_mul (LinearMap.adjoint T) v
    rwa [LinearMap.adjoint_adjoint] at h
  constructor
  · intro h v
    have h1 := norm_sq_eq_re_inner_adjoint_mul T v
    rw [h, ← key v] at h1
    have h2 : ‖T v‖ ^ 2 = ‖LinearMap.adjoint T v‖ ^ 2 := by exact_mod_cast h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  · intro h
    have h0 : LinearMap.adjoint T * T - T * LinearMap.adjoint T = 0 := by
      rw [← inner_map_self_eq_zero]
      intro v
      rw [LinearMap.sub_apply, inner_sub_left, ← norm_sq_eq_re_inner_adjoint_mul, ← key, h v,
        sub_self]
    exact sub_eq_zero.mp h0

 
theorem specNormal_sub (T : V →ₗ[ℂ] V) (hT : SpecNormal T) (μ : ℂ) :
    SpecNormal (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) ∧
      LinearMap.adjoint (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) =
        LinearMap.adjoint T - algebraMap ℂ (V →ₗ[ℂ] V) (conj μ) := by
  have hadj : LinearMap.adjoint (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) =
      LinearMap.adjoint T - algebraMap ℂ (V →ₗ[ℂ] V) (conj μ) := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      LinearMap.adjoint.map_smulₛₗ]
    congr 2
    exact LinearMap.adjoint_id
  refine ⟨?_, hadj⟩
  unfold SpecNormal
  rw [hadj]
  have hc : Commute (LinearMap.adjoint T) T := hT
  have h1 := Algebra.commute_algebraMap_left (conj μ) T
  have h2 := Algebra.commute_algebraMap_left μ (LinearMap.adjoint T)
  have h3 := Algebra.commute_algebraMap_left μ (algebraMap ℂ (V →ₗ[ℂ] V) (conj μ))
  exact (((hc.sub_right h2.symm).sub_left (h1.sub_right h3.symm))).eq

 

@[book "prop:spec-normal-eigen"]
theorem spec_normal_eigen (T : V →ₗ[ℂ] V) (hT : SpecNormal T) :
    LinearMap.ker T = LinearMap.ker (LinearMap.adjoint T) ∧
    (∀ (μ : ℂ) (v : V), T v = μ • v → LinearMap.adjoint T v = conj μ • v) ∧
    ∀ (a b : ℂ) (u v : V), a ≠ b → T u = a • u → T v = b • v → ⟪u, v⟫_ℂ = 0 := by
  have hker : ∀ S : V →ₗ[ℂ] V, SpecNormal S →
      LinearMap.ker S = LinearMap.ker (LinearMap.adjoint S) := by
    intro S hS
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero, (spec_normal_norm S).mp hS v,
      norm_eq_zero]
  have heig : ∀ (μ : ℂ) (v : V), T v = μ • v → LinearMap.adjoint T v = conj μ • v := by
    intro μ v hv
    obtain ⟨hS, hadj⟩ := specNormal_sub T hT μ
    have h1 : v ∈ LinearMap.ker (T - algebraMap ℂ (V →ₗ[ℂ] V) μ) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.algebraMap_end_apply, hv, sub_self]
    rw [hker _ hS, hadj, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.algebraMap_end_apply] at h1
    exact sub_eq_zero.mp h1
  refine ⟨hker T hT, heig, fun a b u v hab hu hv => ?_⟩
  have h1 : ⟪LinearMap.adjoint T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := LinearMap.adjoint_inner_left T v u
  rw [heig a u hu, hv, inner_smul_left, inner_smul_right, Complex.conj_conj] at h1
  have h2 : (a - b) * ⟪u, v⟫_ℂ = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hab)

 

 
theorem toMatrix_orthonormalBasis_apply {ι W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (b : OrthonormalBasis ι ℂ W)
    (T : W →ₗ[ℂ] W) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis T i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_apply_apply]

 

theorem exists_orthonormalBasis_inner_eq_zero (n : ℕ) :
    ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n → ∀ T : W →ₗ[ℂ] W, ∃ b : OrthonormalBasis (Fin n) ℂ W,
        ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0 := by
  induction n with
  | zero =>
    intro W _ _ _ hW _
    exact ⟨(stdOrthonormalBasis ℂ W).reindex (finCongr hW), fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro W _ _ _ hW T
    have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hW
    have : Fact (Module.finrank ℂ W = n + 1) := ⟨hW⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (LinearMap.adjoint T)
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    set u : W := ((‖v‖ : ℂ))⁻¹ • v with hu_def
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hv.2
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu1
      exact zero_ne_one hu1
    have hTu : LinearMap.adjoint T u = c • u := by
      rw [hu_def, map_smul, hv.apply_eq_smul, smul_comm]
    set K : Submodule ℂ W := (ℂ ∙ u)ᗮ
    have hK : Module.finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hu0
    have hTK : ∀ w ∈ K, T w ∈ K := by
      intro w hw
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
      rw [← LinearMap.adjoint_inner_left, hTu, inner_smul_left, hw, mul_zero]
    obtain ⟨b', hb'⟩ := ih hK (T.restrict hTK)
    have hb'K : ∀ i, ⟪u, (b' i : W)⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b' i).2
    let e : Fin (n + 1) → W := Fin.lastCases u fun i => (b' i : W)
    have he_last : e (Fin.last n) = u := Fin.lastCases_last
    have he_cast : ∀ i, e i.castSucc = b' i := fun i => Fin.lastCases_castSucc i
    have he : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rw [he_last, inner_self_eq_norm_sq_to_K, hu1]; simp
        | cast j =>
          rw [he_last, he_cast, hb'K, ite_eq_right (Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [he_last, he_cast, inner_eq_zero_symm.mp (hb'K i),
            ite_eq_right (Fin.castSucc_lt_last i).ne]
        | cast j =>
          rw [he_cast, he_cast, ← Submodule.coe_inner, orthonormal_iff_ite.mp b'.orthonormal]
          simp only [Fin.castSucc_inj]
    have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ W := by rw [Fintype.card_fin, hW]
    let b := (basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
    have hbe : ∀ i, b i = e i := fun i => by
      change ((basisOfOrthonormalOfCardEqFinrank he hcard).toOrthonormalBasis _ : _ → W) i = e i
      rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
    refine ⟨b, fun i j hij => ?_⟩
    rw [hbe, hbe]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast j =>
        rw [he_last, he_cast]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hTK _ (b' j).2)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd hij (Fin.castSucc_lt_last i).not_gt
      | cast j =>
        rw [he_cast, he_cast]
        have h := hb' i j (Fin.castSucc_lt_castSucc_iff.mp hij)
        rwa [Submodule.coe_inner] at h

 
theorem toMatrix_blockTriangular_of_inner {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (b : OrthonormalBasis (Fin n) ℂ W) (T : W →ₗ[ℂ] W)
    (h : ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0) :
    (LinearMap.toMatrix b.toBasis b.toBasis T).BlockTriangular id := fun i j hij => by
  rw [toMatrix_orthonormalBasis_apply]
  exact h i j hij

 

theorem eq_mul_toMatrix_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    A = (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis *
      LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A) *
      ((EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis)ᴴ := by
  set e := (EuclideanSpace.basisFun ι ℂ).toBasis
  set Q := e.toMatrix b.toBasis
  have hQ : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp
    ((EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b)
  have hflip : Q * b.toBasis.toMatrix e = 1 := e.toMatrix_mul_toMatrix_flip b.toBasis
  have hinv : Qᴴ = b.toBasis.toMatrix e := by
    calc Qᴴ = Qᴴ * (Q * b.toBasis.toMatrix e) := by rw [hflip, Matrix.mul_one]
      _ = b.toBasis.toMatrix e := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [hinv, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

 

@[book "thm:spec-schur"]
theorem spec_schur (T : V →ₗ[ℂ] V) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).BlockTriangular id := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_inner_eq_zero (Module.finrank ℂ V) rfl T
  exact ⟨b, toMatrix_blockTriangular_of_inner b T hb⟩

 
@[book "thm:spec-schur"]
theorem spec_schur_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ∃ T, SpecSchurForm A T := by
  obtain ⟨b, hb⟩ :=
    exists_orthonormalBasis_inner_eq_zero n finrank_euclideanSpace_fin (Matrix.toEuclideanLin A)
  exact ⟨_, toMatrix_blockTriangular_of_inner b _ hb, _,
    (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
    eq_mul_toMatrix_mul_conjTranspose A b⟩

 

 
@[book "lem:spec-triangular-normal"]
theorem spec_triangular_normal {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : T.BlockTriangular id) (hN : SpecNormalMatrix T) : T.IsDiag := by
  have key : ∀ i : Fin n, (∀ k < i, ∀ j, k < j → T k j = 0) → ∀ j, i < j → T i j = 0 := by
    intro i ih j hij
    have h := congrFun (congrFun hN i) i
    have e1 : (Tᴴ * T) i i = ((∑ k, ‖T k i‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Complex.conj_mul']
    have e2 : (T * Tᴴ) i i = ((∑ k, ‖T i k‖ ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Complex.mul_conj']
    rw [e1, e2, Complex.ofReal_inj] at h
    have hl : ∑ k, ‖T k i‖ ^ 2 = ‖T i i‖ ^ 2 := by
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
      rcases lt_or_gt_of_ne hk with hk | hk
      · rw [ih k hk i hk, norm_zero, sq, mul_zero]
      · rw [hT hk, norm_zero, sq, mul_zero]
    have hr := (Finset.add_sum_erase Finset.univ (fun k => ‖T i k‖ ^ 2) (Finset.mem_univ i)).symm
    have h0 : ∑ k ∈ Finset.univ.erase i, ‖T i k‖ ^ 2 = 0 := by linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖T i k‖)).mp h0 j
      (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hj)
  have upper : ∀ i j, i < j → T i j = 0 := fun i =>
    WellFoundedLT.induction (motive := fun i => ∀ j, i < j → T i j = 0) i key
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact upper i j h
  · exact hT h

 
theorem toMatrix_adjoint_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ V) (T : V →ₗ[ℂ] V) :
    LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T)ᴴ := by
  ext i j
  rw [Matrix.conjTranspose_apply, toMatrix_orthonormalBasis_apply,
    toMatrix_orthonormalBasis_apply, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

 

theorem exists_orthonormalBasis_isDiag {n : ℕ} (hn : Module.finrank ℂ V = n) (T : V →ₗ[ℂ] V)
    (hT : SpecNormal T) : ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsDiag := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_inner_eq_zero n hn T
  refine ⟨b, spec_triangular_normal _ (toMatrix_blockTriangular_of_inner b T hb) ?_⟩
  change _ * _ = _ * _
  rw [← toMatrix_adjoint_orthonormalBasis, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul,
    hT]

 

@[book "thm:spec-complex"]
theorem spec_complex (T : V →ₗ[ℂ] V) :
    List.TFAE [SpecNormal T,
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V, ∀ i, ∃ μ : ℂ, T (b i) = μ • b i,
      ∃ b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        (LinearMap.toMatrix b.toBasis b.toBasis T).IsDiag] := by
  tfae_have 1 → 3 := exists_orthonormalBasis_isDiag rfl T
  tfae_have 3 → 2 := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun j => ⟨LinearMap.toMatrix b.toBasis b.toBasis T j j, ?_⟩⟩
    rw [← b.sum_repr' (T (b j)), Finset.sum_eq_single j, toMatrix_orthonormalBasis_apply]
    · intro i _ hij
      rw [← toMatrix_orthonormalBasis_apply, hb hij, zero_smul]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  tfae_have 2 → 1 := by
    rintro ⟨b, hb⟩
    choose μ hμ using hb
    have hadj : ∀ i, LinearMap.adjoint T (b i) = conj (μ i) • b i := by
      intro i
      refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, LinearMap.adjoint_inner_right, hμ, inner_smul_left,
        inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      by_cases hij : j = i
      · rw [hij, ite_eq_left rfl]
      · rw [ite_eq_right hij, mul_zero, mul_zero]
    refine b.toBasis.ext fun i => ?_
    rw [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, mul_apply_eq_comp, hμ, map_smul,
      hadj, map_smul, hμ, smul_smul, smul_smul, mul_comm]
  tfae_finish

 

@[book "thm:spec-complex"]
theorem spec_complex_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    SpecNormalMatrix A ↔ ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℂ,
      A = U * Matrix.diagonal d * Uᴴ := by
  constructor
  · intro hA
    have hT : SpecNormal (Matrix.toEuclideanLin A) := by
      unfold SpecNormal
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same]
      exact congrArg _ hA
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_isDiag finrank_euclideanSpace_fin _ hT
    refine ⟨_, (EuclideanSpace.basisFun (Fin n) ℂ).toMatrix_orthonormalBasis_mem_unitary b,
      (LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toEuclideanLin A)).diag, ?_⟩
    rw [hb.diagonal_diag]
    exact eq_mul_toMatrix_mul_conjTranspose A b
  · rintro ⟨U, hU, d, rfl⟩
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hc : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
        Matrix.diagonal d * (Matrix.diagonal d)ᴴ := by
      simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, mul_comm]
    unfold SpecNormalMatrix
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hU1,
      Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc]

 

 

@[book "def:spec-positive-operator"]
def SpecPositive (T : V →ₗ[ℂ] V) : Prop :=
  CipSelfAdjoint T ∧ ∀ v : V, 0 ≤ (⟪v, T v⟫_ℂ).re

 

@[book "def:spec-positive-operator"]
def SpecPositiveDefinite (T : V →ₗ[ℂ] V) : Prop :=
  SpecPositive T ∧ ∀ v : V, v ≠ 0 → 0 < (⟪v, T v⟫_ℂ).re

omit [FiniteDimensional ℂ V] in
 
theorem specPositive_iff (T : V →ₗ[ℂ] V) : SpecPositive T ↔ T.IsPositive := by
  refine and_congr Iff.rfl (forall_congr' fun v => ?_)
  rw [← inner_re_symm (𝕜 := ℂ)]
  rfl

 
@[book "def:spec-square-root"]
def SpecSquareRoot (R T : V →ₗ[ℂ] V) : Prop :=
  R ^ 2 = T

 

theorem spec_square_root (T : V →ₗ[ℂ] V) :
    (SpecPositive T → ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0 ∧ 0 ≤ μ.re) ∧
    (∀ R : V →ₗ[ℂ] V, SpecPositive R → SpecSquareRoot R T → T = LinearMap.adjoint R * R) ∧
    ∀ R : V →ₗ[ℂ] V, SpecPositive (LinearMap.adjoint R * R) := by
  refine ⟨fun hT μ hμ => ?_, fun R hR hRT => ?_, fun R => ?_⟩
  · have him := (cip_self_adjoint_real T).1 hT.1 |>.2.1 μ hμ
    refine ⟨him, ?_⟩
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have h0 := hT.2 v
    rw [hv.apply_eq_smul, inner_smul_right, inner_self_eq_norm_sq_to_K] at h0
    have hpos : 0 < ‖v‖ ^ 2 := by
      have := norm_pos_iff.mpr hv.2
      positivity
    change 0 ≤ (μ * ((‖v‖ : ℂ)) ^ 2).re at h0
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal] at h0
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hpos
    linarith
  · have hR' := (specPositive_iff R).mp hR
    rw [hR'.adjoint_eq, ← hRT, sq]
  · rw [specPositive_iff]
    exact LinearMap.isPositive_adjoint_comp_self R

 

 

@[book "def:spec-polar"]
def SpecPolar (T U P : V →ₗ[ℂ] V) : Prop :=
  CipUnitary U ∧ SpecPositive P ∧ T = U * P

end Math3.A2
```
-/

/-!
## A2 Chapter 10: bilinear and quadratic forms

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch10Forms.lean) · 15 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 10 of the volume A2.

* Bilinear forms, symmetric and skew-symmetric forms, the matrix of a form in a basis, congruent
  matrices, the radical and nondegenerate forms.
* Orthogonal bases for a symmetric form when `1 + 1 ≠ 0`.
* Quadratic forms over a field, with their link to Mathlib's `QuadraticForm`, and polarization.
* The signature of a real symmetric form, and Sylvester's law of inertia for a real quadratic
  form.
* Alternating forms and symplectic bases.
* Hermitian forms.

The matrix form of the theorem on orthogonal bases, the real classification up to congruence,
the existence of symplectic bases and Sylvester's law for Hermitian forms are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Math3.Core

 

namespace Math3.A2

open Module

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "def:form-bilinear"]
abbrev FormBilinear (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  LinearMap.BilinForm F V

 

@[book "def:form-bilinear"]
def FormSymmetric (B : FormBilinear F V) : Prop :=
  ∀ u v : V, B u v = B v u

 
def FormSkew (B : FormBilinear F V) : Prop :=
  ∀ u v : V, B u v = -B v u

theorem formSymmetric_iff (B : FormBilinear F V) : FormSymmetric B ↔ B.IsSymm :=
  LinearMap.BilinForm.isSymm_def.symm

 

@[book "def:form-matrix"]
noncomputable def formMatrix {n : Type*} (b : Basis n F V) (B : FormBilinear F V) : Matrix n n F :=
  Matrix.of fun i j => B (b i) (b j)

theorem formMatrix_eq {n : Type*} [Fintype n] [DecidableEq n] (b : Basis n F V)
    (B : FormBilinear F V) : formMatrix b B = LinearMap.BilinForm.toMatrix b B := by
  ext i j
  simp [formMatrix]

 

@[book "def:form-congruent"]
def FormCongruent {n : Type*} [Fintype n] [DecidableEq n] (A A' : Matrix n n F) : Prop :=
  ∃ P : Matrix n n F, IsUnit P.det ∧ A' = P.transpose * A * P

 

@[book "def:form-nondegenerate"]
def formRadical (B : FormBilinear F V) : Submodule F V :=
  LinearMap.ker B

theorem mem_formRadical (B : FormBilinear F V) (u : V) :
    u ∈ formRadical B ↔ ∀ v : V, B u v = 0 := by
  rw [formRadical, LinearMap.mem_ker, LinearMap.ext_iff]
  rfl

 

@[book "def:form-nondegenerate"]
def FormNondegenerate (B : FormBilinear F V) : Prop :=
  formRadical B = ⊥

theorem formNondegenerate_iff (B : FormBilinear F V) :
    FormNondegenerate B ↔ ∀ u : V, (∀ v : V, B u v = 0) → u = 0 := by
  rw [FormNondegenerate, Submodule.eq_bot_iff]
  simp only [mem_formRadical]

 

 

@[book "thm:form-orthogonal-basis"]
theorem form_orthogonal_basis [FiniteDimensional F V] (h2 : (2 : F) ≠ 0) (B : FormBilinear F V)
    (hB : FormSymmetric B) :
    ∃ v : Basis (Fin (finrank F V)) F V, ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp ((formSymmetric_iff B).mp hB))
  exact ⟨v, fun i j hij => hv hij⟩

 

 

@[book "def:form-quadratic-field"]
def FormQuadratic (Q : V → F) : Prop :=
  (∀ (a : F) (v : V), Q (a • v) = a ^ 2 * Q v) ∧
    ∃ B : FormBilinear F V, ∀ u v : V, B u v = Q (u + v) - Q u - Q v

theorem formQuadratic_iff (Q : V → F) :
    FormQuadratic Q ↔ ∃ Q' : QuadraticForm F V, ⇑Q' = Q := by
  constructor
  · rintro ⟨h1, B, hB⟩
    refine ⟨{ toFun := Q
              toFun_smul := fun a v => by rw [h1, smul_eq_mul, sq]
              exists_companion' := ⟨B, fun u v => by rw [hB]; ring⟩ }, rfl⟩
  · rintro ⟨Q', rfl⟩
    exact ⟨fun a v => by rw [QuadraticMap.map_smul, smul_eq_mul, sq],
      QuadraticMap.polarBilin Q', fun u v => rfl⟩

 

@[book "thm:form-polarization"]
theorem form_polarization (h2 : (2 : F) ≠ 0) :
    (∀ B : FormBilinear F V, FormSymmetric B →
      ∀ u v : V, B u v = (B (u + v) (u + v) - B u u - B v v) / 2) ∧
    (∀ Q : QuadraticForm F V, ∃ B : FormBilinear F V, FormSymmetric B ∧
      (∀ u v : V, B u v = (Q (u + v) - Q u - Q v) / 2) ∧ ∀ v : V, B v v = Q v) := by
  have : Invertible (2 : F) := invertibleOfNonzero h2
  have hpol : ∀ B : FormBilinear F V, FormSymmetric B →
      ∀ u v : V, B u v = (B (u + v) (u + v) - B u u - B v v) / 2 := by
    intro B hB u v
    simp only [map_add, LinearMap.add_apply]
    rw [hB v u]
    field_simp
    ring
  refine ⟨hpol, fun Q => ?_⟩
  have hs : FormSymmetric (QuadraticMap.associated Q) := fun u v =>
    QuadraticMap.associated_isSymm F Q u v
  refine ⟨QuadraticMap.associated Q, hs, fun u v => ?_,
    fun v => QuadraticMap.associated_eq_self_apply F Q v⟩
  rw [hpol _ hs u v, QuadraticMap.associated_eq_self_apply F Q,
    QuadraticMap.associated_eq_self_apply F Q, QuadraticMap.associated_eq_self_apply F Q]

 

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

 

@[book "def:form-signature"]
def FormSignature [FiniteDimensional ℝ E] (B : FormBilinear ℝ E) (p q : ℕ) : Prop :=
  ∃ v : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, i ≠ j → B (v i) (v j) = 0) ∧
    p = (Finset.univ.filter fun i => 0 < B (v i) (v i)).card ∧
    q = (Finset.univ.filter fun i => B (v i) (v i) < 0).card

 

@[book "thm:form-sylvester"]
theorem form_sylvester [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    (v : Basis (Fin (finrank ℝ E)) ℝ E)
    (hv : (QuadraticMap.associated (R := ℝ) Q).IsOrthoᵢ v) :
    IsGreatest {r | ∃ U : Submodule ℝ E, finrank ℝ U = r ∧ (Q.restrict U).PosDef}
        {k | 0 < Q (v k)}.ncard ∧
      IsGreatest {r | ∃ U : Submodule ℝ E, finrank ℝ U = r ∧ ((-Q).restrict U).PosDef}
        {k | Q (v k) < 0}.ncard ∧
      {k | Q (v k) = 0}.ncard = finrank ℝ Q.radical := by
  have hQ : QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ fun k => Q (v k)) :=
    ⟨Q.isometryEquivWeightedSumSquares v hv⟩
  refine ⟨?_, ?_, (QuadraticForm.finrank_radical_of_equiv_weightedSumSquares hQ).symm⟩
  · rw [← QuadraticForm.sigPos_of_equiv_weightedSumSquares hQ]
    exact sigPos_isGreatest Q
  · rw [← QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
    exact sigNeg_isGreatest Q

 

 

@[book "def:form-alternating"]
def FormAlternating (B : FormBilinear F V) : Prop :=
  ∀ v : V, B v v = 0

theorem formAlternating_iff (B : FormBilinear F V) : FormAlternating B ↔ B.IsAlt :=
  Iff.rfl

 

def symplecticPos {m r : ℕ} : Fin m ⊕ Fin m ⊕ Fin r → ℕ
  | Sum.inl k => k
  | Sum.inr (Sum.inl k) => m + k
  | Sum.inr (Sum.inr k) => 2 * m + k

 

@[book "def:form-symplectic-basis"]
def FormSymplecticBasis {m r : ℕ} (B : FormBilinear F V)
    (b : Basis (Fin m ⊕ Fin m ⊕ Fin r) F V) : Prop :=
  (∀ k : Fin m, B (b (Sum.inl k)) (b (Sum.inr (Sum.inl k))) = 1) ∧
    ∀ x y : Fin m ⊕ Fin m ⊕ Fin r, symplecticPos x < symplecticPos y →
      (∀ k : Fin m, ¬(x = Sum.inl k ∧ y = Sum.inr (Sum.inl k))) → B (b x) (b y) = 0

 

open scoped ComplexConjugate

 

@[book "def:form-hermitian"]
def FormHermitian {U : Type*} [AddCommGroup U] [Module ℂ U] (H : U → U → ℂ) : Prop :=
  (∀ u : U, IsLinearMap ℂ (H u)) ∧ ∀ u v : U, H v u = conj (H u v)

theorem formHermitian_of_isSymm {U : Type*} [AddCommGroup U] [Module ℂ U]
    (B : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hB : B.IsSymm) : FormHermitian fun u v => B u v :=
  ⟨fun u => (B u).isLinear, fun u v => (LinearMap.isSymm_def.mp hB u v).symm⟩

end Math3.A2
```
-/

/-!
## A2 Chapter 11: tensor products

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch11Tensor.lean) · 22 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 11 of the volume A2.

* Bilinear maps and their values on pairs of basis vectors.
* The tensor product by its universal property, its existence, pure tensors, sums of pure
  tensors, the basis `e_i ⊗ f_j` and the dimension, and the rank of a tensor.
* The isomorphisms of commutativity, associativity, unit and distributivity, and the tensor
  product of two linear maps.
* The Kronecker product of matrices with its rules, its determinant and the vec identity, and
  the Kronecker product as the matrix of `S ⊗ T`.
* Linear maps as tensors, the contraction and the trace as a contraction.
* The complexification of a real vector space.
* Strassen's identity for `2 × 2` matrices.

The tensor rank as a matrix rank, the eigenvalues of a Kronecker product, the Sylvester equation,
the vectors and bases of a complexification, the plane of a complex eigenvalue, the exponent of
matrix multiplication and its bound by the rank are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.LinearAlgebra.Complex.Module
import Math3.Core

 

namespace Math3.A2

universe u

open Module TensorProduct
open scoped TensorProduct Kronecker

variable {F V W U : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup U] [Module F U]

 

 

@[book "def:tp-bilinear"]
abbrev TpBilinear (F V W U : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] [AddCommGroup U] [Module F U] : Type _ :=
  V →ₗ[F] W →ₗ[F] U

 

@[book "prop:tp-bilinear-basis"]
theorem tp_bilinear_basis {ι κ : Type*} (e : Basis ι F V) (f : Basis κ F W) (u : ι → κ → U) :
    ∃! β : TpBilinear F V W U, ∀ i j, β (e i) (f j) = u i j := by
  refine ⟨e.constr F fun i => f.constr F fun j => u i j, fun i j => by simp, ?_⟩
  intro β hβ
  refine e.ext fun i => f.ext fun j => ?_
  simp [hβ]

 

 

@[book "def:tp-tensor-product"]
def TpUniversal {T : Type*} [AddCommGroup T] [Module F T] (t : TpBilinear F V W T) : Prop :=
  ∀ (U' : Type u) [AddCommGroup U'] [Module F U'] (β : TpBilinear F V W U'),
    ∃! φ : T →ₗ[F] U', ∀ v w, φ (t v w) = β v w

 

@[book "thm:tp-universal"]
theorem tp_universal :
    TpUniversal.{u} (TensorProduct.mk F V W) ∧
    ∀ (T T' : Type u) [AddCommGroup T] [Module F T] [AddCommGroup T'] [Module F T']
      (t : TpBilinear F V W T) (t' : TpBilinear F V W T'),
      TpUniversal.{u} t → TpUniversal.{u} t' →
        (∃! φ : T →ₗ[F] T', ∀ v w, φ (t v w) = t' v w) ∧
        ∀ φ : T →ₗ[F] T', (∀ v w, φ (t v w) = t' v w) → Function.Bijective φ := by
  refine ⟨fun U' _ _ β => ⟨TensorProduct.lift β, fun v w => by simp, fun φ hφ =>
    TensorProduct.ext' fun v w => by simpa using hφ v w⟩, ?_⟩
  intro T T' _ _ _ _ t t' ht ht'
  refine ⟨ht T' t', fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := ht' T t
  have h1 : ψ ∘ₗ φ = LinearMap.id :=
    (ht T t).unique (fun v w => by simp [hφ, hψ]) fun v w => rfl
  have h2 : φ ∘ₗ ψ = LinearMap.id :=
    (ht' T' t').unique (fun v w => by simp [hφ, hψ]) fun v w => rfl
  exact Function.bijective_iff_has_inverse.mpr
    ⟨ψ, fun x => LinearMap.congr_fun h1 x, fun x => LinearMap.congr_fun h2 x⟩

 
@[book "def:tp-pure-tensor"]
def TpPure (t : V ⊗[F] W) : Prop :=
  ∃ (v : V) (w : W), t = v ⊗ₜ w

 

@[book "prop:tp-sum-of-pure"]
theorem tp_sum_of_pure (t : V ⊗[F] W) :
    ∃ s : List (V × W), t = (s.map fun p => p.1 ⊗ₜ[F] p.2).sum := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => exact ⟨[(v, w)], by simp⟩
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨s', rfl⟩ := hy
    exact ⟨s ++ s', by simp⟩

 

@[book "thm:tp-basis"]
theorem tp_basis {ι κ : Type*} (e : Basis ι F V) (f : Basis κ F W) :
    (∃ b : Basis (ι × κ) F (V ⊗[F] W), ∀ i j, b (i, j) = e i ⊗ₜ f j) ∧
      finrank F (V ⊗[F] W) = finrank F V * finrank F W :=
  ⟨⟨e.tensorProduct f, fun i j => by simp⟩, Module.finrank_tensorProduct⟩

 

@[book "def:tp-tensor-rank"]
noncomputable def tpRank (t : V ⊗[F] W) : ℕ :=
  sInf {r : ℕ | ∃ (v : Fin r → V) (w : Fin r → W), t = ∑ k, v k ⊗ₜ w k}

 

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

 

@[book "thm:tp-isomorphisms"]
theorem tp_isomorphisms :
    (∃! φ : V ⊗[F] W ≃ₗ[F] W ⊗[F] V, ∀ v w, φ (v ⊗ₜ w) = w ⊗ₜ v) ∧
    (∃! φ : (U ⊗[F] V) ⊗[F] W ≃ₗ[F] U ⊗[F] (V ⊗[F] W),
      ∀ u v w, φ ((u ⊗ₜ v) ⊗ₜ w) = u ⊗ₜ (v ⊗ₜ w)) ∧
    (∃! φ : F ⊗[F] V ≃ₗ[F] V, ∀ c v, φ (c ⊗ₜ v) = c • v) ∧
    (∃! φ : (V₁ × V₂) ⊗[F] W ≃ₗ[F] (V₁ ⊗[F] W) × (V₂ ⊗[F] W),
      ∀ v₁ v₂ w, φ ((v₁, v₂) ⊗ₜ w) = (v₁ ⊗ₜ w, v₂ ⊗ₜ w)) :=
  ⟨⟨TensorProduct.comm F V W, fun _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w => h v w)⟩,
    ⟨TensorProduct.assoc F U V W, fun _ _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun u v w => h u v w)⟩,
    ⟨TensorProduct.lid F V, fun _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun c v => h c v)⟩,
    ⟨TensorProduct.prodLeft F F V₁ V₂ W, fun _ _ _ => rfl, fun _ h =>
      LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun v w => h v.1 v.2 w)⟩⟩

variable {V' W' V'' W'' : Type*} [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']
  [AddCommGroup V''] [Module F V''] [AddCommGroup W''] [Module F W'']

 

@[book "prop:tp-map-product"]
theorem tp_map_product (S : V →ₗ[F] V') (T : W →ₗ[F] W') (S' : V'' →ₗ[F] V)
    (T' : W'' →ₗ[F] W) :
    (∃! φ : V ⊗[F] W →ₗ[F] V' ⊗[F] W', ∀ v w, φ (v ⊗ₜ w) = S v ⊗ₜ T w) ∧
    TensorProduct.map S T ∘ₗ TensorProduct.map S' T' = TensorProduct.map (S ∘ₗ S') (T ∘ₗ T') ∧
    TensorProduct.map (LinearMap.id : V →ₗ[F] V) (LinearMap.id : W →ₗ[F] W) = LinearMap.id ∧
    ∀ (S₀ : V ≃ₗ[F] V') (T₀ : W ≃ₗ[F] W'),
      TensorProduct.map S₀.toLinearMap T₀.toLinearMap ∘ₗ
          TensorProduct.map S₀.symm.toLinearMap T₀.symm.toLinearMap = LinearMap.id ∧
      TensorProduct.map S₀.symm.toLinearMap T₀.symm.toLinearMap ∘ₗ
          TensorProduct.map S₀.toLinearMap T₀.toLinearMap = LinearMap.id := by
  refine ⟨⟨TensorProduct.map S T, fun v w => rfl, fun φ hφ => ?_⟩,
    (TensorProduct.map_comp S T S' T').symm, TensorProduct.map_id, fun S₀ T₀ => ⟨?_, ?_⟩⟩
  · exact TensorProduct.ext' fun v w => by rw [hφ, TensorProduct.map_tmul]
  · exact TensorProduct.ext' fun v w => by simp
  · exact TensorProduct.ext' fun v w => by simp

 

 

@[book "def:tp-kronecker"]
abbrev tpKronecker {R l m n p : Type*} [Mul R] (A : Matrix l m R) (B : Matrix n p R) :
    Matrix (l × n) (m × p) R :=
  A ⊗ₖ B

theorem tpKronecker_apply {R l m n p : Type*} [Mul R] (A : Matrix l m R) (B : Matrix n p R)
    (i : l) (k : n) (j : m) (q : p) : tpKronecker A B (i, k) (j, q) = A i j * B k q :=
  rfl

 

@[book "prop:tp-kronecker-rules"]
theorem tp_kronecker_rules {l m n l' m' n' : Type*} [Fintype m] [Fintype m'] [Fintype l]
    [DecidableEq l] [Fintype l'] [DecidableEq l'] (A : Matrix l m F) (C : Matrix m n F)
    (B : Matrix l' m' F) (D : Matrix m' n' F) (A₀ : Matrix l l F) (B₀ : Matrix l' l' F) :
    A ⊗ₖ B * C ⊗ₖ D = (A * C) ⊗ₖ (B * D) ∧
    (A ⊗ₖ B).transpose = A.transpose ⊗ₖ B.transpose ∧
    (A₀ ⊗ₖ B₀)⁻¹ = A₀⁻¹ ⊗ₖ B₀⁻¹ ∧
    (A₀ ⊗ₖ B₀).trace = A₀.trace * B₀.trace :=
  ⟨(Matrix.mul_kronecker_mul A C B D).symm, (Matrix.kroneckerMap_transpose _ A B).symm,
    Matrix.inv_kronecker A₀ B₀, Matrix.trace_kronecker A₀ B₀⟩

 

@[book "prop:tp-kronecker-det"]
theorem tp_kronecker_det {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n F) (B : Matrix m m F) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card m * B.det ^ Fintype.card n :=
  Matrix.det_kronecker A B

 

@[book "prop:tp-vec"]
theorem tp_vec {m n p q : Type*} [Fintype n] [Fintype p] (A : Matrix m n F) (X : Matrix n p F)
    (B : Matrix p q F) : Matrix.vec (A * X * B) = (B.transpose ⊗ₖ A).mulVec (Matrix.vec X) := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]

 

@[book "thm:tp-kronecker-matrix"]
theorem tp_kronecker_matrix {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Finite ι'] [Finite κ'] (e : Basis ι F V) (f : Basis κ F W)
    (e' : Basis ι' F V') (f' : Basis κ' F W') (S : V →ₗ[F] V') (T : W →ₗ[F] W') :
    LinearMap.toMatrix (e.tensorProduct f) (e'.tensorProduct f') (TensorProduct.map S T) =
      LinearMap.toMatrix e e' S ⊗ₖ LinearMap.toMatrix f f' T :=
  TensorProduct.toMatrix_map e f e' f' S T

 

 

@[book "thm:tp-hom"]
theorem tp_hom [FiniteDimensional F V] [FiniteDimensional F W] :
    ∃ Φ : Dual F V ⊗[F] W ≃ₗ[F] (V →ₗ[F] W), ∀ (α : Dual F V) (w : W) (v : V),
      Φ (α ⊗ₜ w) v = α v • w :=
  ⟨dualTensorHomEquiv F V W, fun _ _ _ => rfl⟩

 

@[book "def:tp-contraction"]
abbrev tpContraction (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Dual F V ⊗[F] V →ₗ[F] F :=
  contractLeft F V

theorem tpContraction_tmul (α : Dual F V) (v : V) : tpContraction F V (α ⊗ₜ v) = α v :=
  rfl

 
@[book "prop:tp-trace-contraction"]
theorem tp_trace_contraction [FiniteDimensional F V] (T : V →ₗ[F] V) :
    LinearMap.trace F V T = tpContraction F V ((dualTensorHomEquiv F V V).symm T) := by
  rw [LinearMap.trace_eq_contract']
  rfl

 

 

@[book "def:tp-complexification"]
abbrev TpComplexification (E : Type*) [AddCommGroup E] [Module ℝ E] : Type _ :=
  ℂ ⊗[ℝ] E

 
@[book "def:tp-complexification"]
noncomputable abbrev tpComplexifyMap {E E' : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup E'] [Module ℝ E'] (T : E →ₗ[ℝ] E') :
    TpComplexification E →ₗ[ℂ] TpComplexification E' :=
  T.baseChange ℂ

theorem tpComplexifyMap_tmul {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] (T : E →ₗ[ℝ] E') (z : ℂ) (x : E) :
    tpComplexifyMap T (z ⊗ₜ x) = z ⊗ₜ T x :=
  rfl

 

 

@[book "prop:tp-strassen"]
theorem tp_strassen {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) :
    let M₁ := (A 0 0 + A 1 1) * (B 0 0 + B 1 1)
    let M₂ := (A 1 0 + A 1 1) * B 0 0
    let M₃ := A 0 0 * (B 0 1 - B 1 1)
    let M₄ := A 1 1 * (B 1 0 - B 0 0)
    let M₅ := (A 0 0 + A 0 1) * B 1 1
    let M₆ := (A 1 0 - A 0 0) * (B 0 0 + B 0 1)
    let M₇ := (A 0 1 - A 1 1) * (B 1 0 + B 1 1)
    (A * B) 0 0 = M₁ + M₄ - M₅ + M₇ ∧ (A * B) 0 1 = M₃ + M₅ ∧
      (A * B) 1 0 = M₂ + M₄ ∧ (A * B) 1 1 = M₁ - M₂ + M₃ + M₆ := by
  intro M₁ M₂ M₃ M₄ M₅ M₆ M₇
  simp only [Matrix.mul_apply, Fin.sum_univ_two, M₁, M₂, M₃, M₄, M₅, M₆, M₇]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring

end Math3.A2
```
-/

/-!
## A2 Chapter 12: the exterior algebra

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch12Exterior.lean) · 13 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 12 of the volume A2.

* Multilinear maps and alternating maps, with the rules for alternating maps.
* The alternating forms of `n` vectors in `F^n`, as multiples of the determinant.
* The exterior power `Λ^k V` by its universal property, its basis `e_S` and its dimension
  `C(n, k)`.
* The exterior powers of a linear map, and the determinant as the action on the top power, with
  the rules of the determinant.
* The exterior algebra, decomposable `k`-vectors, and the vanishing of the wedge of dependent
  vectors.
* The symmetric power.

The construction of `Λ^k V` as a quotient, the coordinates of a wedge, the compound matrix, the
Cauchy-Binet formula, the wedge product of a `k`-vector and an `l`-vector with its rules, the
wedge test for a span, the wedge of a subspace, Plücker coordinates and relations, the inner
product of `k`-vectors, the volume from a wedge, the Hodge star, the basis of a symmetric power
and the splitting of the tensor square are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Math3.Core

 

namespace Math3.A2

open Module exteriorPower

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

 

 

@[book "def:wedge-multilinear"]
abbrev WedgeMultilinear (F : Type*) {ι : Type*} (V : ι → Type*) (W : Type*) [Field F]
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [AddCommGroup W] [Module F W] : Type _ :=
  MultilinearMap (RingHom.id F) V W

 

@[book "def:wedge-alternating"]
abbrev WedgeAlternating (F V W ι : Type*) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] : Type _ :=
  V [⋀^ι]→ₗ[F] W

 

@[book "prop:wedge-alternating-rules"]
theorem wedge_alternating_rules {ι : Type*} [DecidableEq ι] [Fintype ι]
    (f : WedgeAlternating F V W ι) (v : ι → V) :
    (∀ i j : ι, i ≠ j → f (v ∘ Equiv.swap i j) = -f v) ∧
    (∀ σ : Equiv.Perm ι, f (v ∘ σ) = Equiv.Perm.sign σ • f v) ∧
    (∀ i j : ι, i ≠ j → ∀ c : F, f (Function.update v j (v j + c • v i)) = f v) ∧
    (¬LinearIndependent F v → f v = 0) :=
  ⟨fun _ _ hij => f.map_swap v hij, fun σ => f.map_perm v σ,
    fun i j hij c => by
      rw [f.map_update_add, f.map_update_smul, f.map_update_self v hij.symm, smul_zero, add_zero,
        Function.update_eq_self],
    fun h => f.map_linearDependent v h⟩

 

@[book "prop:wedge-top-forms"]
theorem wedge_top_forms {n : ℕ} (D : WedgeAlternating F (Fin n → F) F (Fin n))
    (v : Fin n → Fin n → F) :
    D v = D (Pi.basisFun F (Fin n)) * (Matrix.of fun i j => v j i).det := by
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det (Pi.basisFun F (Fin n)) D]
  rw [_root_.smul_apply, smul_eq_mul, Basis.det_apply]
  congr 2

 

 

@[book "def:wedge-exterior-power"]
abbrev WedgePower (F : Type*) (k : ℕ) (V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Type _ :=
  ⋀[F]^k V

theorem wedge_universal (k : ℕ) (f : WedgeAlternating F V W (Fin k)) :
    ∃! L : WedgePower F k V →ₗ[F] W, ∀ v : Fin k → V, L (ιMulti F k v) = f v := by
  refine ⟨alternatingMapLinearEquiv f, fun v => alternatingMapLinearEquiv_apply_ιMulti f v,
    fun L hL => ?_⟩
  apply linearMap_ext
  ext v
  simp [hL]

 

@[book "thm:wedge-basis"]
theorem wedge_basis {I : Type*} [LinearOrder I] (e : Basis I F V) (k : ℕ) :
    (∃ B : Basis (Set.powersetCard I k) F (WedgePower F k V),
      ∀ S, B S = ιMulti_family F k e S) ∧
      ∀ [FiniteDimensional F V], finrank F (WedgePower F k V) = (finrank F V).choose k :=
  ⟨⟨e.exteriorPower k, fun S => exteriorPower.basis_apply F k e S⟩,
    fun {_} => finrank_eq F V k⟩

 

@[book "prop:wedge-induced"]
theorem wedge_induced {U : Type*} [AddCommGroup U] [Module F U] (k : ℕ) (S : U →ₗ[F] V)
    (T : V →ₗ[F] W) :
    (∃! L : WedgePower F k V →ₗ[F] WedgePower F k W,
      ∀ v : Fin k → V, L (ιMulti F k v) = ιMulti F k (T ∘ v)) ∧
    map k (T ∘ₗ S) = map k T ∘ₗ map k S ∧
    map k (LinearMap.id : V →ₗ[F] V) = LinearMap.id := by
  refine ⟨⟨map k T, fun v => map_apply_ιMulti T v, fun L hL => ?_⟩, map_comp S T, map_id⟩
  apply linearMap_ext
  ext v
  simp [hL, Function.comp_def]

 

@[book "thm:wedge-det-top"]
theorem wedge_det_top [FiniteDimensional F V] (T : V →ₗ[F] V) (v : Fin (finrank F V) → V) :
    ιMulti F (finrank F V) (T ∘ v) = LinearMap.det T • ιMulti F (finrank F V) v := by
  set e := Module.finBasis F V
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff F]
  intro φ
  have h : ∀ w : Fin (finrank F V) → V,
      φ (ιMulti F (finrank F V) w) = φ (ιMulti F (finrank F V) e) * e.det w := fun w => by
    have := congrArg (fun g => g w)
      (AlternatingMap.eq_smul_basis_det e (φ.compAlternatingMap (ιMulti F (finrank F V))))
    simpa using this
  rw [map_sub, map_smul, h (T ∘ v), h v, e.det_comp, smul_eq_mul]
  ring

 

@[book "cor:wedge-det-rules"]
theorem wedge_det_rules [FiniteDimensional F V] (S T : V →ₗ[F] V) :
    LinearMap.det (S ∘ₗ T) = LinearMap.det S * LinearMap.det T ∧
    LinearMap.det (LinearMap.id : V →ₗ[F] V) = 1 ∧
    (IsUnit T ↔ LinearMap.det T ≠ 0) :=
  ⟨LinearMap.det_comp S T, LinearMap.det_id,
    (LinearMap.isUnit_iff_isUnit_det T).trans isUnit_iff_ne_zero⟩

 

 

@[book "def:wedge-exterior-algebra"]
abbrev WedgeAlgebra (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Type _ :=
  ExteriorAlgebra F V

 

theorem wedge_independence {k : ℕ} (v : Fin k → V) (h : ιMulti F k v ≠ 0) :
    LinearIndependent F v := by
  by_contra hv
  exact h ((ιMulti F k).map_linearDependent v hv)

 

@[book "def:wedge-decomposable"]
def WedgeDecomposable {k : ℕ} (ω : WedgePower F k V) : Prop :=
  ∃ v : Fin k → V, ω = ιMulti F k v

 

open scoped TensorProduct

 

@[book "def:wedge-symmetric-power"]
abbrev WedgeSymPower (F : Type) (k : ℕ) (V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Type _ :=
  Sym[F]^k V

end Math3.A2
```
-/

/-!
## A2 Chapter 13: matrix analysis

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch13MatrixAnalysis.lean) · 16 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 13 of the volume A2.

* Norms, the operator norm and its rules, and the formula for the operator norm of the norm
  `‖·‖_∞`.
* The spectral radius, the bound `ρ(A) ≤ ‖A‖`, Gelfand's formula and the Neumann series.
* The matrices near an invertible matrix.
* The Gershgorin discs, the Gershgorin theorem and the diagonally dominant matrices.
* Irreducible and primitive matrices, the theorem of Perron and Frobenius and the bounds of
  Collatz and Wielandt.

The formulas for `‖A‖_1` and `‖A‖_2`, the norm near the spectral radius, the test `A^k → 0`,
the perturbation of a linear system, the backward error, the second part of the Gershgorin
theorem, the theorem of Bauer and Fike, the min-max theorems, the positive power `(I + A)^(n - 1)`
of an irreducible matrix and the rate of a Markov chain are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Topology.Order.Compact
import Math3.A1.Ch09MarkovGraphsOdes
import Math3.Core

 

namespace Math3.A2

open scoped NNReal ENNReal Topology
open Filter

 

 

@[book "def:man-norm"]
structure ManNorm (F V : Type*) [NormedField F] [AddCommGroup V] [Module F V] where
   
  norm : V → ℝ
   
  nonneg : ∀ x, 0 ≤ norm x
   
  eq_zero : ∀ x, norm x = 0 → x = 0
   
  smul : ∀ (c : F) (x : V), norm (c • x) = ‖c‖ * norm x
   
  add_le : ∀ x y, norm (x + y) ≤ norm x + norm y

 
def manNormOfNormed (F V : Type*) [NormedField F] [NormedAddCommGroup V] [NormedSpace F V] :
    ManNorm F V where
  norm x := ‖x‖
  nonneg := norm_nonneg
  eq_zero _ h := norm_eq_zero.1 h
  smul := norm_smul
  add_le := norm_add_le

 

@[book "def:man-operator-norm"]
noncomputable abbrev manOpNorm {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : E →L[𝕜] E) : ℝ :=
  ‖A‖

 
theorem manOpNorm_le_iff {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (A : E →L[𝕜] E) {M : ℝ} (hM : 0 ≤ M) :
    manOpNorm A ≤ M ↔ ∀ x, ‖A x‖ ≤ M * ‖x‖ :=
  A.opNorm_le_iff hM

 

@[book "prop:man-operator-norm-rules"]
theorem man_operator_norm_rules {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] :
    (∀ A : E →L[𝕜] E, ‖A‖ = 0 ↔ A = 0) ∧
      (∀ (c : 𝕜) (A : E →L[𝕜] E), ‖c • A‖ = ‖c‖ * ‖A‖) ∧
      (∀ A B : E →L[𝕜] E, ‖A + B‖ ≤ ‖A‖ + ‖B‖) ∧
      (∀ (A : E →L[𝕜] E) (x : E), ‖A x‖ ≤ ‖A‖ * ‖x‖) ∧
      (∀ A B : E →L[𝕜] E, ‖A.comp B‖ ≤ ‖A‖ * ‖B‖) ∧
      ‖ContinuousLinearMap.id 𝕜 E‖ = 1 :=
  ⟨fun _ => norm_eq_zero, fun c A => norm_smul c A, norm_add_le, fun A x => A.le_opNorm x,
    fun A B => A.opNorm_comp_le B, ContinuousLinearMap.norm_id⟩

section Linfty

attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup

 

@[book "prop:man-norm-formulas"]
theorem man_norm_formulas_linfty {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] (A : Matrix n n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖ =
      ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
  have h := Matrix.linfty_opNorm_eq_opNorm A
  rw [Matrix.linfty_opNorm_def] at h
  exact h.symm

end Linfty

 

 

@[book "def:man-spectral-radius"]
noncomputable def manRho {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  sSup ((fun μ : ℂ => ‖μ‖) '' {μ | Module.End.HasEigenvalue (Matrix.toLin' A) μ})

 
theorem le_manRho {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ‖μ‖ ≤ manRho A :=
  le_csSup ((Module.End.finite_hasEigenvalue (f := Matrix.toLin' A)).image _).bddAbove
    ⟨μ, hμ, rfl⟩

 

@[book "prop:man-rho-norm"]
theorem man_rho_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (T : E →ₗ[ℂ] E) μ) : ‖μ‖ ≤ ‖T‖ := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 : T v = μ • v := by simpa using Module.End.mem_eigenspace_iff.1 hv.1
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv.2
  have h3 : ‖μ‖ * ‖v‖ ≤ ‖T‖ * ‖v‖ := by
    rw [← norm_smul, ← h1]
    exact T.le_opNorm v
  exact le_of_mul_le_mul_right h3 h2

 

@[book "thm:man-gelfand"]
theorem man_gelfand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (‖T ^ k‖ ^ (1 / k : ℝ))) atTop
      (𝓝 (spectralRadius ℂ T)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  exact spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T

 

theorem man_neumann {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R] (A : R)
    (hA : ‖A‖ < 1) :
    IsUnit (1 - A) ∧ HasSum (fun k => A ^ k) (Ring.inverse (1 - A)) ∧
      ‖Ring.inverse (1 - A)‖ ≤ 1 / (1 - ‖A‖) := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hA, hasSum_geom_series_inverse A hA, ?_⟩
  rw [← geom_series_eq_inverse A hA]
  have := tsum_geometric_le_of_norm_lt_one A hA
  rwa [norm_one, sub_self, zero_add, ← one_div] at this

 

 

@[book "lem:man-near-invertible"]
theorem man_near_invertible {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (a : Rˣ) (e : R) (h : ‖(↑a⁻¹ : R)‖ * ‖e‖ < 1) :
    ∃ u : Rˣ, (u : R) = a + e ∧
      ‖(↑u⁻¹ : R)‖ ≤ ‖(↑a⁻¹ : R)‖ / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) := by
  set t : R := -(↑a⁻¹ * e) with ht
  have htn : ‖t‖ ≤ ‖(↑a⁻¹ : R)‖ * ‖e‖ := by
    rw [ht, norm_neg]
    exact norm_mul_le _ _
  have ht1 : ‖t‖ < 1 := htn.trans_lt h
  refine ⟨a * Units.oneSub t ht1, ?_, ?_⟩
  · simp only [Units.val_mul, Units.val_oneSub, ht, sub_neg_eq_add, mul_add, mul_one,
      Units.mul_inv_cancel_left]
  · have hs : ‖∑' n : ℕ, t ^ n‖ ≤ 1 / (1 - ‖t‖) := by
      have := tsum_geometric_le_of_norm_lt_one t ht1
      rwa [norm_one, sub_self, zero_add, ← one_div] at this
    have hinv : (↑(a * Units.oneSub t ht1)⁻¹ : R) = (∑' n : ℕ, t ^ n) * ↑a⁻¹ := by
      rw [mul_inv_rev, Units.val_mul]
      rfl
    rw [hinv]
    calc ‖(∑' n : ℕ, t ^ n) * ↑a⁻¹‖ ≤ ‖∑' n : ℕ, t ^ n‖ * ‖(↑a⁻¹ : R)‖ := norm_mul_le _ _
      _ ≤ 1 / (1 - ‖t‖) * ‖(↑a⁻¹ : R)‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ 1 / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) * ‖(↑a⁻¹ : R)‖ :=
          mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (by linarith) (by linarith)) (norm_nonneg _)
      _ = ‖(↑a⁻¹ : R)‖ / (1 - ‖(↑a⁻¹ : R)‖ * ‖e‖) := by ring

 

 

@[book "def:man-gershgorin-disc"]
def manDisc {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (i : n) : Set ℂ :=
  {z | ‖z - A i i‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖A i j‖}

 
theorem manDisc_eq_closedBall {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (i : n) : manDisc A i = Metric.closedBall (A i i) (∑ j ∈ Finset.univ.erase i, ‖A i j‖) := by
  ext z
  simp [manDisc, dist_eq_norm]

 

@[book "thm:man-gershgorin"]
theorem man_gershgorin {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) : ∃ i, μ ∈ manDisc A i := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  exact ⟨i, by rw [manDisc_eq_closedBall]; exact hi⟩

 
@[book "cor:man-diagonally-dominant"]
theorem man_diagonally_dominant {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (h : ∀ i, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ < ‖A i i‖) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 (det_ne_zero_of_sum_row_lt_diag h))

 

 

@[book "def:man-irreducible"]
def ManIrreducible {n : Type*} (A : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i j, Relation.TransGen (fun a b => 0 < A b a) j i

 
theorem manIrreducible_of_pos {n : Type*} (A : Matrix n n ℝ) (h : ∀ i j, 0 < A i j) :
    ManIrreducible A :=
  ⟨fun i j => (h i j).le, fun i j => Relation.TransGen.single (h i j)⟩

 

@[book "def:man-primitive"]
def ManPrimitive {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∃ m ≥ 1, ∀ i j, 0 < (A ^ m) i j

 
theorem manPrimitive_of_pos {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (h : ∀ i j, 0 < A i j) : ManPrimitive A :=
  ⟨fun i j => (h i j).le, 1, le_rfl, by simpa using h⟩

 

section PerronFrobenius

open Matrix

variable {n : ℕ}

 
theorem man_pow_nonneg {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

 
theorem man_mulVec_apply_pos {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hw : ∀ j, 0 ≤ w j) {i j : Fin n} (hij : 0 < M i j)
    (hj : 0 < w j) : 0 < (M *ᵥ w) i :=
  calc 0 < M i j * w j := mul_pos hij hj
    _ ≤ ∑ l, M i l * w l := Finset.single_le_sum (f := fun l => M i l * w l)
        (fun l _ => mul_nonneg (hM i l) (hw l)) (Finset.mem_univ j)
    _ = (M *ᵥ w) i := rfl

 
theorem man_mulVec_pos {B : Matrix (Fin n) (Fin n) ℝ} (hB : ∀ i j, 0 < B i j)
    {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) (i : Fin n) : 0 < (B *ᵥ w) i := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
  exact man_mulVec_apply_pos (fun i j => (hB i j).le) hw (hB i j)
    (lt_of_le_of_ne (hw j) (Ne.symm hj))

 
theorem man_pow_mulVec {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    {w : Fin n → R} {μ : R} (h : M *ᵥ w = μ • w) (k : ℕ) : (M ^ k) *ᵥ w = μ ^ k • w := by
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ]

 
theorem man_map_ofReal_pow (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    A.map Complex.ofReal ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    rw [map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

 
theorem man_abs_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (w : Fin n → ℝ) (i : Fin n) : |(A *ᵥ w) i| ≤ (A *ᵥ fun j => |w j|) i := by
  change |∑ j, A i j * w j| ≤ ∑ j, A i j * |w j|
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_of_nonneg (hA i j)]

 
theorem man_norm_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (w : Fin n → ℂ) (i : Fin n) :
    ‖(A.map Complex.ofReal *ᵥ w) i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := by
  change ‖∑ j, (A i j : ℂ) * w j‖ ≤ ∑ j, A i j * ‖w j‖
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]

 

theorem ManIrreducible.exists_pow_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A)
    (i j : Fin n) : ∃ k, 1 ≤ k ∧ 0 < (A ^ k) i j := by
  have h := hA.2 i j
  induction h with
  | single h => exact ⟨1, le_rfl, by rwa [pow_one]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, hk, hpos⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    calc 0 < A c b * (A ^ k) b j := mul_pos hbc hpos
      _ ≤ ∑ l, A c l * (A ^ k) l j := Finset.single_le_sum (f := fun l => A c l * (A ^ k) l j)
          (fun l _ => mul_nonneg (hA.1 c l) (man_pow_nonneg hA.1 k l j)) (Finset.mem_univ b)

 

theorem ManIrreducible.exists_pos_comm {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, (∀ i j, 0 < B i j) ∧ A * B = B * A ∧
      ∀ (w : Fin n → ℝ) (μ : ℝ), A *ᵥ w = μ • w → ∃ c : ℝ, B *ᵥ w = c • w := by
  choose k hk1 hk using hA.exists_pow_pos
  refine ⟨∑ p : Fin n × Fin n, A ^ k p.1 p.2, fun i j => ?_, ?_, fun w μ hw => ?_⟩
  · rw [Matrix.sum_apply]
    calc 0 < (A ^ k i j) i j := hk i j
      _ ≤ ∑ p : Fin n × Fin n, (A ^ k p.1 p.2) i j :=
        Finset.single_le_sum (f := fun p : Fin n × Fin n => (A ^ k p.1 p.2) i j)
          (fun p _ => man_pow_nonneg hA.1 _ i j) (Finset.mem_univ (i, j))
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => (Commute.self_pow A _).eq
  · refine ⟨∑ p : Fin n × Fin n, μ ^ k p.1 p.2, ?_⟩
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => man_pow_mulVec hw _

 
theorem ManIrreducible.transpose {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    ManIrreducible Aᵀ :=
  ⟨fun i j => hA.1 j i, fun i j =>
    (Relation.transGen_swap (r := fun a b => 0 < A b a)).mpr (hA.2 j i)⟩

 

theorem man_exists_max_ratio [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    ∃ (s : ℝ) (z : Fin n → ℝ), 0 ≤ s ∧ (∀ i, 0 ≤ z i) ∧ z ≠ 0 ∧ (∀ i, s * z i ≤ (A *ᵥ z) i) ∧
      ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → (∀ i, t * x i ≤ (A *ᵥ x) i) →
        t ≤ s := by
  set C := ∑ i, ∑ j, A i j with hC_def
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hA i j
  set K : Set ((Fin n → ℝ) × ℝ) := (Set.Icc 0 1 ×ˢ Set.Icc 0 C) ∩
    ({p | ∑ i, p.1 i = 1} ∩ ⋂ i, {p | p.2 * p.1 i ≤ ∑ j, A i j * p.1 j}) with hK_def
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq ?_ continuous_const).inter (isClosed_iInter fun i => isClosed_le ?_ ?_))
    · exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
    · exact continuous_snd.mul ((continuous_apply i).comp continuous_fst)
    · exact continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_apply j).comp continuous_fst)
  have hsingle : ∀ i, 0 ≤ (Pi.single 0 1 : Fin n → ℝ) i := fun i => by
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  have hK0 : ((Pi.single 0 1 : Fin n → ℝ), (0 : ℝ)) ∈ K := by
    refine ⟨⟨⟨hsingle, fun i => ?_⟩, le_rfl, hC⟩, ?_, Set.mem_iInter.mpr fun i => ?_⟩
    · change (Pi.single 0 1 : Fin n → ℝ) i ≤ 1
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    · change ∑ i, (Pi.single 0 1 : Fin n → ℝ) i = 1
      rw [Finset.sum_pi_single' 0 1, ite_eq_left_iff.mpr fun h => absurd (Finset.mem_univ 0) h]
    · rw [Set.mem_ofPred_eq, zero_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hsingle j)
  obtain ⟨_, ⟨⟨z, s⟩, ⟨⟨hz01, hs⟩, hz1, hzs⟩, rfl⟩, hmax⟩ :=
    (hK.image continuous_snd).exists_isGreatest ⟨_, Set.mem_image_of_mem Prod.snd hK0⟩
  refine ⟨s, z, hs.1, fun i => hz01.1 i, ?_, fun i => Set.mem_iInter.mp hzs i,
    fun x t hx hx0 hxt => ?_⟩
  · rintro rfl
    exact zero_ne_one (Finset.sum_const_zero.symm.trans hz1)
  rcases le_or_gt t 0 with ht | ht
  · exact ht.trans hs.1
  set σ := ∑ i, x i with hσ_def
  have hσ : 0 < σ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    exact lt_of_lt_of_le (lt_of_le_of_ne (hx j) (Ne.symm hj))
      (Finset.single_le_sum (fun i _ => hx i) (Finset.mem_univ j))
  set y := σ⁻¹ • x with hy_def
  have hy0 : ∀ i, 0 ≤ y i := fun i => mul_nonneg (inv_nonneg.mpr hσ.le) (hx i)
  have hy1 : ∑ i, y i = 1 := by
    simp only [hy_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hσ.ne'
  have hyle : ∀ j, y j ≤ 1 := fun j =>
    (Finset.single_le_sum (fun i _ => hy0 i) (Finset.mem_univ j)).trans hy1.le
  have hyt : ∀ i, t * y i ≤ ∑ j, A i j * y j := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hxt i) (inv_nonneg.mpr hσ.le)
    change σ⁻¹ * (t * x i) ≤ σ⁻¹ * ∑ j, A i j * x j at h
    rw [Finset.mul_sum] at h
    simp only [hy_def, Pi.smul_apply, smul_eq_mul]
    calc t * (σ⁻¹ * x i) = σ⁻¹ * (t * x i) := by ring
      _ ≤ ∑ j, σ⁻¹ * (A i j * x j) := h
      _ = ∑ j, A i j * (σ⁻¹ * x j) := Finset.sum_congr rfl fun j _ => by ring
  have htC : t ≤ C := by
    calc t = t * ∑ i, y i := by rw [hy1, mul_one]
      _ = ∑ i, t * y i := Finset.mul_sum _ _ _
      _ ≤ ∑ i, ∑ j, A i j * y j := Finset.sum_le_sum fun i _ => hyt i
      _ ≤ C := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (hA i j) (hyle j)
  exact hmax ⟨(y, t), ⟨⟨⟨hy0, hyle⟩, ht.le, htC⟩, hy1, Set.mem_iInter.mpr hyt⟩, rfl⟩

 

theorem ManIrreducible.exists_perron [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ManIrreducible A) :
    ∃ (s : ℝ) (z : Fin n → ℝ), 0 < s ∧ (∀ i, 0 < z i) ∧ A *ᵥ z = s • z ∧
      (∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 → (∀ i, t * x i ≤ (A *ᵥ x) i) →
        t ≤ s) ∧
      (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → (∀ i, s * w i ≤ (A *ᵥ w) i) →
        A *ᵥ w = s • w) ∧
      ∀ (w : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ w i) → w ≠ 0 → A *ᵥ w = μ • w → ∀ i, 0 < w i := by
  obtain ⟨B, hB, hAB, hBw⟩ := hA.exists_pos_comm
  obtain ⟨s, z, hs0, hz, hz0, hzs, hmax⟩ := man_exists_max_ratio hA.1
  have hpos : ∀ (w : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ w i) → w ≠ 0 → A *ᵥ w = μ • w →
      ∀ i, 0 < w i := by
    intro w μ hw hw0 hAw i
    obtain ⟨c, hc⟩ := hBw w μ hAw
    have h := man_mulVec_pos hB hw hw0 i
    rw [hc, Pi.smul_apply, smul_eq_mul] at h
    refine lt_of_le_of_ne (hw i) fun h0 => ?_
    rw [← h0, mul_zero] at h
    exact lt_irrefl 0 h
  have heq : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w ≠ 0 → (∀ i, s * w i ≤ (A *ᵥ w) i) →
      A *ᵥ w = s • w := by
    intro w hw hw0 hws
    by_contra hne
    set d := A *ᵥ w - s • w with hd_def
    have hd : ∀ i, 0 ≤ d i := fun i => by
      rw [hd_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hws i]
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
    set v := B *ᵥ w with hv_def
    have hv : ∀ i, 0 < v i := man_mulVec_pos hB hw hw0
    have hBd : ∀ i, 0 < (B *ᵥ d) i := man_mulVec_pos hB hd hd0
    have hAv : A *ᵥ v = s • v + B *ᵥ d := by
      rw [hv_def, mulVec_mulVec, hAB, ← mulVec_mulVec, hd_def, mulVec_sub, mulVec_smul]
      abel
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (B *ᵥ d) i / v i
    have hε : 0 < (B *ᵥ d) i₀ / v i₀ := div_pos (hBd i₀) (hv i₀)
    have hle := hmax v (s + (B *ᵥ d) i₀ / v i₀) (fun i => (hv i).le)
      (fun h0 => (hv i₀).ne' (by rw [h0, Pi.zero_apply])) fun i => by
        rw [hAv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul]
        have := (le_div_iff₀ (hv i)).mp (hi₀ i)
        linarith
    linarith
  have hAz := heq z hz hz0 hzs
  have hzpos := hpos z s hz hz0 hAz
  refine ⟨s, z, ?_, hzpos, hAz, hmax, heq, hpos⟩
  rcases hs0.lt_or_eq with h | h
  · exact h
  exfalso
  obtain ⟨k, hk, hpk⟩ := hA.exists_pow_pos 0 0
  have h1 := man_pow_mulVec hAz k
  rw [← h, zero_pow (by omega), zero_smul] at h1
  have h2 := man_mulVec_apply_pos (man_pow_nonneg hA.1 k) hz hpk (hzpos 0)
  rw [h1, Pi.zero_apply] at h2
  exact lt_irrefl 0 h2

 
theorem man_exists_eigvec {A : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  obtain ⟨hw1, hw2⟩ := Module.End.hasEigenvector_iff.mp hw
  exact ⟨w, hw2, by rw [← Matrix.toLin'_apply]; exact Module.End.mem_eigenspace_iff.mp hw1⟩

 

theorem man_norm_le_of_eigvec {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) {s : ℝ}
    (hmax : ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
      (∀ i, t * x i ≤ (A *ᵥ x) i) → t ≤ s)
    {w : Fin n → ℂ} {μ : ℂ} (hw0 : w ≠ 0) (hw : A.map Complex.ofReal *ᵥ w = μ • w) :
    ‖μ‖ ≤ s ∧ ∀ i, ‖μ‖ * ‖w i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := by
  have hge : ∀ i, ‖μ‖ * ‖w i‖ ≤ (A *ᵥ fun j => ‖w j‖) i := fun i => by
    have h := man_norm_mulVec_le hA w i
    rwa [hw, Pi.smul_apply, smul_eq_mul, norm_mul] at h
  exact ⟨hmax _ _ (fun j => norm_nonneg _)
    (fun h => hw0 (funext fun j => by simpa using congrFun h j)) hge, hge⟩

 
theorem man_manRho_eq [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {s : ℝ} {z : Fin n → ℝ} (hs : 0 ≤ s) (hz : ∀ i, 0 < z i) (hAz : A *ᵥ z = s • z)
    (hmax : ∀ (x : Fin n → ℝ) (t : ℝ), (∀ i, 0 ≤ x i) → x ≠ 0 →
      (∀ i, t * x i ≤ (A *ᵥ x) i) → t ≤ s) :
    manRho (A.map Complex.ofReal) = s := by
  unfold manRho
  refine IsGreatest.csSup_eq ⟨⟨(s : ℂ), ?_, ?_⟩, ?_⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun j => (z j : ℂ))
      (Module.End.hasEigenvector_iff.mpr ⟨?_, ?_⟩)
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      funext i
      change ∑ j, (A i j : ℂ) * (z j : ℂ) = (s : ℂ) * (z i : ℂ)
      have h := congrFun hAz i
      change ∑ j, A i j * z j = s * z i at h
      rw [← Complex.ofReal_mul, ← h, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]
    · intro h
      exact (hz 0).ne' (by simpa using congrFun h 0)
  · change ‖(s : ℂ)‖ = s
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨w, hw0, hw⟩ := man_exists_eigvec hμ
    exact (man_norm_le_of_eigvec hA hmax hw0 hw).1

 

@[book "thm:man-perron-frobenius"]
theorem man_perron_frobenius [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A) :
    (0 < manRho (A.map Complex.ofReal) ∧ ∃ x : Fin n → ℝ, (∀ i, 0 < x i) ∧
      A *ᵥ x = manRho (A.map Complex.ofReal) • x ∧
      ∀ (y : Fin n → ℝ) (μ : ℝ), (∀ i, 0 ≤ y i) → y ≠ 0 → A *ᵥ y = μ • y →
        ∃ c : ℝ, y = c • x) ∧
    Math3.A1.algMult A (manRho (A.map Complex.ofReal)) = 1 ∧
    (ManPrimitive A → ∀ μ : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ →
      μ ≠ manRho (A.map Complex.ofReal) → ‖μ‖ < manRho (A.map Complex.ofReal)) := by
  obtain ⟨s, z, hs, hz, hAz, hmax, heq, hpos⟩ := hA.exists_perron
  obtain ⟨s', u, -, hu, hAu, -, -, -⟩ := hA.transpose.exists_perron
  rw [man_manRho_eq hA.1 hs.le hz hAz hmax]
  have hzne : z ≠ 0 := fun h => (hz 0).ne' (by rw [h, Pi.zero_apply])
  
  have hdot : ∀ y : Fin n → ℝ, u ⬝ᵥ (A *ᵥ y) = s' * (u ⬝ᵥ y) := fun y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hAu, smul_dotProduct, smul_eq_mul]
  have hupos : ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 → 0 < u ⬝ᵥ y := fun y hy hy0 => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    calc 0 < u j * y j := mul_pos (hu j) (lt_of_le_of_ne (hy j) (Ne.symm hj))
      _ ≤ ∑ l, u l * y l := Finset.single_le_sum (f := fun l => u l * y l)
          (fun l _ => mul_nonneg (hu l).le (hy l)) (Finset.mem_univ j)
      _ = u ⬝ᵥ y := rfl
  have huz := hupos z (fun i => (hz i).le) hzne
  have hss : s' = s := by
    have h := hdot z
    rw [hAz, dotProduct_smul, smul_eq_mul] at h
    exact (mul_right_cancel₀ huz.ne' h).symm
  
  have hline : ∀ w : Fin n → ℝ, A *ᵥ w = s • w → ∃ c : ℝ, w = c • z := by
    intro w hw
    refine ⟨w 0 / z 0, ?_⟩
    set v := w - (w 0 / z 0) • z with hv_def
    have hv : A *ᵥ v = s • v := by
      rw [hv_def, mulVec_sub, mulVec_smul, hw, hAz, smul_sub, smul_comm]
    have hv0 : v 0 = 0 := by
      rw [hv_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (hz 0).ne',
        sub_self]
    by_contra hne
    have hvne : v ≠ 0 := by
      rw [hv_def]
      exact sub_ne_zero.mpr hne
    have habs : ∀ i, s * |v i| ≤ (A *ᵥ fun j => |v j|) i := fun i => by
      have h := man_abs_mulVec_le hA.1 v i
      rwa [hv, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs] at h
    have hvn : (fun j => |v j|) ≠ 0 := fun h => hvne (funext fun j => by simpa using congrFun h j)
    have h0 := hpos _ s (fun j => abs_nonneg _) hvn (heq _ (fun j => abs_nonneg _) hvn habs) 0
    simp [hv0] at h0
  refine ⟨⟨hs, z, hz, hAz, fun y μ hy hy0 hAy => ?_⟩, ?_, ?_⟩
  · 
    have h := hdot y
    rw [hAy, dotProduct_smul, smul_eq_mul, hss] at h
    have hμ : μ = s := mul_right_cancel₀ (hupos y hy hy0).ne' h
    rw [hμ] at hAy
    exact hline y hAy
  · 
    refine (Math3.A1.algMult_eq_geomMult_of_ker_sq A s fun y hy => ?_).trans ?_
    · have h0 : u ⬝ᵥ ((A - s • 1) *ᵥ y) = 0 := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, hdot, hss, dotProduct_smul,
          smul_eq_mul, sub_self]
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hy
      obtain ⟨c, hc⟩ := hline _ hy
      rw [hc, dotProduct_smul, smul_eq_mul] at h0
      rw [hc, (mul_eq_zero.mp h0).resolve_right huz.ne', zero_smul]
    · have hE : Math3.A1.eigenspace A s = Submodule.span ℝ {z} := by
        ext v
        rw [Math3.A1.mem_eigenspace_iff, Submodule.mem_span_singleton]
        constructor
        · intro hv
          obtain ⟨c, hc⟩ := hline v hv
          exact ⟨c, hc.symm⟩
        · rintro ⟨c, rfl⟩
          rw [mulVec_smul, hAz, smul_comm]
      rw [Math3.A1.geomMult, hE, finrank_span_singleton hzne]
  · 
    rintro ⟨-, m, -, hAm⟩ μ hμ hne
    obtain ⟨w, hw0, hw⟩ := man_exists_eigvec hμ
    obtain ⟨hle, hge⟩ := man_norm_le_of_eigvec hA.1 hmax hw0 hw
    refine lt_of_le_of_ne hle fun hμs => hne ?_
    have hwn : (fun j => ‖w j‖) ≠ 0 := fun h => hw0 (funext fun j => by simpa using congrFun h j)
    have ha : A *ᵥ (fun j => ‖w j‖) = s • fun j => ‖w j‖ :=
      heq _ (fun j => norm_nonneg _) hwn fun i => by rw [← hμs]; exact hge i
    have hapos := hpos _ s (fun j => norm_nonneg _) hwn ha
    have hMw : ∀ i, ∑ j, ((A ^ m) i j : ℂ) * w j = μ ^ m * w i := fun i => by
      have h := congrFun (man_pow_mulVec hw m) i
      rw [man_map_ofReal_pow] at h
      exact h
    have hMa : ∀ i, ∑ j, (A ^ m) i j * ‖w j‖ = s ^ m * ‖w i‖ := fun i =>
      congrFun (man_pow_mulVec ha m) i
    obtain ⟨S, hS⟩ : ∃ S : ℂ, ∑ j, ((A ^ m) 0 j : ℂ) * w j = S := ⟨_, rfl⟩
    have hSn : ‖S‖ = ∑ j, (A ^ m) 0 j * ‖w j‖ := by
      rw [← hS, hMw 0, norm_mul, norm_pow, hμs, hMa 0]
    have hS0 : 0 < ‖S‖ := by
      rw [← hS, hMw 0, norm_mul, norm_pow, hμs]
      exact mul_pos (pow_pos hs m) (hapos 0)
    have hn : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS0.ne'
    obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, starRingEnd ℂ S / (‖S‖ : ℂ) = θ := ⟨_, rfl⟩
    have hθS : θ * S = (‖S‖ : ℂ) := by
      rw [← hθ, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn, sq]
    have hθn : ‖θ‖ = 1 := by
      rw [← hθ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hS0.le,
        div_self hS0.ne']
    have hre : ∑ j, (A ^ m) 0 j * (θ * w j).re = ‖S‖ := by
      have h := congrArg Complex.re hθS
      rw [Complex.ofReal_re] at h
      rw [← h, ← hS, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, Complex.re_ofReal_mul]
    have hterm : ∀ j, (θ * w j).re = ‖w j‖ := by
      have hnn : ∀ l ∈ Finset.univ, 0 ≤ (A ^ m) 0 l * (‖w l‖ - (θ * w l).re) := fun l _ =>
        mul_nonneg (hAm 0 l).le (sub_nonneg.mpr (by
          calc (θ * w l).re ≤ ‖θ * w l‖ := Complex.re_le_norm _
            _ = ‖w l‖ := by rw [norm_mul, hθn, one_mul]))
      have hsum : ∑ j, (A ^ m) 0 j * (‖w j‖ - (θ * w j).re) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hre, ← hSn, sub_self]
      intro j
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j
        (Finset.mem_univ j)) with h | h
      · exact absurd h (hAm 0 j).ne'
      · linarith
    have hθw : ∀ j, θ * w j = (‖w j‖ : ℂ) := fun j => by
      have h := hterm j
      have hn' : ‖θ * w j‖ = ‖w j‖ := by rw [norm_mul, hθn, one_mul]
      rw [← hn'] at h ⊢
      have h0 := (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp h)).2
      apply Complex.ext
      · rw [Complex.ofReal_re]
        exact h
      · rw [Complex.ofReal_im]
        exact h0.symm
    have hrow : μ * (‖w 0‖ : ℂ) = s * (‖w 0‖ : ℂ) := by
      have h1 := congrFun hw 0
      change ∑ j, (A 0 j : ℂ) * w j = μ * w 0 at h1
      have h2 := congrFun ha 0
      change ∑ j, A 0 j * ‖w j‖ = s * ‖w 0‖ at h2
      calc μ * (‖w 0‖ : ℂ) = θ * ∑ j, (A 0 j : ℂ) * w j := by rw [h1, ← hθw 0]; ring
        _ = ∑ j, (A 0 j : ℂ) * (‖w j‖ : ℂ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [← hθw j]; ring
        _ = s * (‖w 0‖ : ℂ) := by
            rw [← Complex.ofReal_mul, ← h2, Complex.ofReal_sum]
            simp only [Complex.ofReal_mul]
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hapos 0).ne') hrow

 

@[book "cor:man-collatz-wielandt"]
theorem man_collatz_wielandt [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} (hA : ManIrreducible A)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {t T : ℝ} (ht : ∀ i, t * x i ≤ (A *ᵥ x) i)
    (hT : ∀ i, (A *ᵥ x) i ≤ T * x i) :
    t ≤ manRho (A.map Complex.ofReal) ∧ manRho (A.map Complex.ofReal) ≤ T := by
  obtain ⟨s, z, hs, hz, hAz, hmax, -, -⟩ := hA.exists_perron
  rw [man_manRho_eq hA.1 hs.le hz hAz hmax]
  refine ⟨hmax x t (fun i => (hx i).le) (fun h => (hx 0).ne' (by rw [h, Pi.zero_apply])) ht, ?_⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => z i / x i
  set c := z i₀ / x i₀ with hc
  have hzc : ∀ i, z i ≤ c * x i := fun i => (div_le_iff₀ (hx i)).mp (hi₀ i)
  have hc0 : 0 < c := div_pos (hz i₀) (hx i₀)
  have h1 : s * z i₀ ≤ c * (T * x i₀) := by
    calc s * z i₀ = (A *ᵥ z) i₀ := by rw [hAz, Pi.smul_apply, smul_eq_mul]
      _ ≤ (A *ᵥ (c • x)) i₀ := by
          change ∑ j, A i₀ j * z j ≤ ∑ j, A i₀ j * (c • x) j
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hzc j) (hA.1 i₀ j)
      _ = c * (A *ᵥ x) i₀ := by rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      _ ≤ c * (T * x i₀) := mul_le_mul_of_nonneg_left (hT i₀) hc0.le
  have h2 : z i₀ = c * x i₀ := by rw [hc, div_mul_cancel₀ _ (hx i₀).ne']
  rw [h2] at h1
  refine le_of_mul_le_mul_right ?_ (mul_pos hc0 (hx i₀))
  calc s * (c * x i₀) ≤ c * (T * x i₀) := h1
    _ = T * (c * x i₀) := by ring

end PerronFrobenius

end Math3.A2
```
-/

/-!
## A2 Chapter 14: numerical linear algebra

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A2/Ch14Numerical.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 14 of the volume A2.

* The bound `γ_n` for a product of rounding factors.
* Hessenberg matrices, and the identity of a QR step.
* Krylov subspaces, and the eigenvalues of the Arnoldi matrix when the Arnoldi method stops.

The machine epsilon, the rounding error of an inner product, backward stability and the
stability of Householder QR depend on the rounding model of the hardware, and the book gives them
no Lean form. The growth factor, the reduction to Hessenberg form, the other parts of the QR step
and of the Arnoldi relation, the optimality of conjugate gradients and the randomized range
finder are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Span.Basic
import Math3.Core

 

namespace Math3.A2

open scoped Matrix

 

 

@[book "lem:nla-gamma"]
theorem nla_gamma {n : ℕ} (δ : Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hδ : ∀ i, |δ i| ≤ u)
    (hnu : n * u < 1) : |∏ i, (1 + δ i) - 1| ≤ n * u / (1 - n * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u < 1 := by nlinarith
  have hpos : 0 < 1 - n * u := by linarith
  have hnu0 : 0 ≤ n * u := mul_nonneg (Nat.cast_nonneg n) hu
  have hlo : (1 - u) ^ n ≤ ∏ i, (1 + δ i) := by
    rw [← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · linarith
    · linarith [neg_abs_le (δ i), hδ i]
  have hhi : ∏ i, (1 + δ i) ≤ (1 + u) ^ n := by
    rw [← Fin.prod_const]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · linarith [neg_abs_le (δ i), hδ i]
    · linarith [le_abs_self (δ i), hδ i]
  have hbern : 1 + n * (-u) ≤ (1 - u) ^ n := by
    rw [sub_eq_add_neg]
    exact one_add_mul_le_pow (by linarith) n
  have hexp : (1 + u) ^ n ≤ Real.exp (n * u) := by
    calc (1 + u) ^ n ≤ Real.exp u ^ n := by
          gcongr
          linarith [Real.add_one_le_exp u]
      _ = Real.exp (n * u) := by rw [← Real.exp_nat_mul]
  have hexp2 : Real.exp (n * u) * (1 - n * u) ≤ 1 := by
    have h := Real.add_one_le_exp (-(n * u))
    have h2 : Real.exp (n * u) * Real.exp (-(n * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (n * u)]
  have hup : ∏ i, (1 + δ i) ≤ 1 / (1 - n * u) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  rw [abs_le]
  constructor
  · have : n * u ≤ n * u / (1 - n * u) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    linarith
  · have : 1 / (1 - n * u) - 1 = n * u / (1 - n * u) := by
      field_simp
      ring
    linarith

 

 

@[book "def:nla-hessenberg"]
def NlaHessenberg {F : Type*} [Zero F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j : Fin n, j.val + 1 < i.val → H i j = 0

 
@[book "def:nla-hessenberg"]
def NlaUnreduced {F : Type*} [Zero F] {n : ℕ} (H : Matrix (Fin n) (Fin n) F) : Prop :=
  NlaHessenberg H ∧ ∀ (i j : Fin n), i.val = j.val + 1 → H i j ≠ 0

 
theorem nlaHessenberg_of_blockTriangular {F : Type*} [Zero F] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) F) (hH : H.BlockTriangular id) : NlaHessenberg H :=
  fun i j hij => hH (show j < i from Fin.lt_def.2 (by omega))

 

@[book "thm:nla-qr-step"]
theorem nla_qr_step {n : Type*} [Fintype n] [DecidableEq n] (H Q R : Matrix n n ℝ) (s : ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (hR : R = Qᵀ * (H - s • 1)) :
    R * Q + s • 1 = Qᵀ * H * Q ∧ Matrix.charpoly (R * Q + s • 1) = Matrix.charpoly H := by
  have h : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).1 hQ
  have h' : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).1 hQ
  have e : R * Q + s • 1 = Qᵀ * H * Q := by
    rw [hR, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, h]
    abel
  refine ⟨e, ?_⟩
  rw [e, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h', Matrix.one_mul]

 

 

@[book "def:nla-krylov-subspace"]
def nlaKrylov {F n : Type*} [Field F] [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (b : n → F) (k : ℕ) : Submodule F (n → F) :=
  Submodule.span F (Set.range fun i : Fin k => (A ^ (i : ℕ)) *ᵥ b)

 
theorem pow_mulVec_mem_nlaKrylov {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (b : n → F) {i k : ℕ} (hi : i < k) : (A ^ i) *ᵥ b ∈ nlaKrylov A b k :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

 

theorem nla_arnoldi_eigenvalue {F n k : Type*} [Field F] [Fintype n] [Fintype k]
    (A : Matrix n n F) (Q : Matrix n k F) (H : Matrix k k F)
    (hQ : ∀ x : k → F, Q *ᵥ x = 0 → x = 0) (hAQ : A * Q = Q * H) {μ : F} {v : k → F}
    (hv : v ≠ 0) (hHv : H *ᵥ v = μ • v) : ∃ w : n → F, w ≠ 0 ∧ A *ᵥ w = μ • w := by
  refine ⟨Q *ᵥ v, fun h => hv (hQ v h), ?_⟩
  rw [Matrix.mulVec_mulVec, hAQ, ← Matrix.mulVec_mulVec, hHv, Matrix.mulVec_smul]

end Math3.A2
```
-/
