import Math3.A4

/-!
# Rings — formal edition

Rings combine addition and multiplication. Ideals let us form quotients, and polynomial rings provide a concrete setting in which factorization and algebraic relations can be studied together.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A4 Chapter 1: Rings and Ideals

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch01RingsIdeals.lean) · 31 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 1 of A4 Rings. A ring of the book is a type with `Ring R` in
Mathlib, and a commutative ring is a type with `CommRing R`. The book words each notion with
elements and sets. This file gives the book form as a predicate and proves that it agrees
with the notion of Mathlib: `IsUnit`, `IsNilpotent`, `IsIdempotentElem`, `Subring`,
`Set.center`, `RingHom`, `RingHom.ker`, `RingEquiv` and `Ideal`.

An ideal of the book is two-sided. For a commutative ring this is `Ideal R` of Mathlib. For the
matrix ring, the two-sided ideals are `TwoSidedIdeal (Matrix _ _ F)`.

```text
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.SimpleRing.Matrix
import Math3.Core

 

namespace Math3.A4

open Matrix

section Ring

variable {R : Type*}

 

@[book "def:rng-ring"]
def RingAxioms (R : Type*) [Add R] [Mul R] [Neg R] [Zero R] [One R] : Prop :=
  (∀ a b c : R, a + b + c = a + (b + c)) ∧ (∀ a : R, 0 + a = a ∧ a + 0 = a) ∧
    (∀ a : R, -a + a = 0 ∧ a + -a = 0) ∧ (∀ a b : R, a + b = b + a) ∧
    (∀ a b c : R, a * b * c = a * (b * c)) ∧ (∀ a : R, 1 * a = a ∧ a * 1 = a) ∧
    (∀ a b c : R, a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c)

 
theorem ringAxioms_of_ring [Ring R] : RingAxioms R :=
  ⟨add_assoc, fun a => ⟨zero_add a, add_zero a⟩, fun a => ⟨neg_add_cancel a, add_neg_cancel a⟩,
    add_comm, mul_assoc, fun a => ⟨one_mul a, mul_one a⟩,
    fun a b c => ⟨mul_add a b c, add_mul a b c⟩⟩

 
@[book "def:rng-commutative"]
def IsCommutative (R : Type*) [Mul R] : Prop :=
  ∀ a b : R, a * b = b * a

 
theorem isCommutative_of_commRing [CommRing R] : IsCommutative R :=
  mul_comm

 
@[book "prop:rng-basic-rules"]
theorem basic_rules [Ring R] (a b c : R) :
    (0 * a = 0 ∧ a * 0 = 0) ∧ (-a * b = -(a * b) ∧ a * -b = -(a * b)) ∧ -a * -b = a * b ∧
      -1 * a = -a ∧ ((1 : R) = 0 → ∀ x : R, x = 0) ∧
      (a * (b - c) = a * b - a * c ∧ (a - b) * c = a * c - b * c) := by
  refine ⟨⟨zero_mul a, mul_zero a⟩, ⟨neg_mul a b, mul_neg a b⟩, neg_mul_neg a b, neg_one_mul a,
    fun h x => ?_, ⟨mul_sub a b c, sub_mul a b c⟩⟩
  rw [← mul_one x, h, mul_zero]

 
@[book "def:rng-unit"]
def IsUnitElem [Ring R] (a : R) : Prop :=
  ∃ b : R, a * b = 1 ∧ b * a = 1

 
theorem isUnitElem_iff [Ring R] (a : R) : IsUnitElem a ↔ IsUnit a :=
  isUnit_iff_exists.symm

 

@[book "prop:rng-units-group"]
theorem units_group [Ring R] :
    (∀ a b : R, IsUnit a → IsUnit b → IsUnit (a * b)) ∧ IsUnit (1 : R) ∧
      ∀ a : R, IsUnit a → ∃ b : R, IsUnit b ∧ a * b = 1 ∧ b * a = 1 := by
  refine ⟨fun a b ha hb => ha.mul hb, isUnit_one, fun a ha => ?_⟩
  obtain ⟨u, rfl⟩ := ha
  exact ⟨↑u⁻¹, u⁻¹.isUnit, u.mul_inv, u.inv_mul⟩

 
@[book "def:rng-zero-divisor"]
def IsZeroDivisor [Ring R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)

 
theorem not_isZeroDivisor_of_isUnit [Ring R] {a : R} (h : IsUnit a) : ¬IsZeroDivisor a := by
  rintro ⟨-, b, hb, hab | hba⟩
  · exact hb ((h.mul_right_eq_zero).mp hab)
  · exact hb ((h.mul_left_eq_zero).mp hba)

 

@[book "prop:rng-zn-unit-or-zero-divisor"]
theorem zmod_unit_or_zero_divisor {n : ℕ} (hn : 2 ≤ n) (a : ZMod n) (ha : a ≠ 0) :
    (Nat.gcd a.val n = 1 → IsUnit a) ∧ (1 < Nat.gcd a.val n → IsZeroDivisor a) ∧
      ¬(IsUnit a ∧ IsZeroDivisor a) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => not_isZeroDivisor_of_isUnit h.1 h.2⟩
  · rw [← ZMod.natCast_zmod_val a]
    exact (ZMod.isUnit_iff_coprime _ _).mpr h
  · set g := Nat.gcd a.val n with hg
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left a.val n
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right a.val n
    rw [← hg] at hk hm
    have hn0 : 0 < n := by omega
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, mul_zero] at hm; omega
      · exact h0
    have hmn : m < n := by
      rw [hm]; exact lt_mul_left hm0 h
    refine ⟨ha, (m : ZMod n), ?_, Or.inl ?_⟩
    · rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd hm0 hd) (by omega)
    · rw [← ZMod.natCast_zmod_val a, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hk]
      exact ⟨k, by rw [hm]; ring⟩

 
@[book "def:rng-nilpotent"]
def IsNilpotentElem [Ring R] (a : R) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ a ^ m = 0

 
theorem isNilpotentElem_iff [Ring R] (a : R) : IsNilpotentElem a ↔ IsNilpotent a := by
  constructor
  · rintro ⟨m, -, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      refine ⟨1, le_rfl, ?_⟩
      rw [pow_zero] at hm
      rw [pow_one, ← mul_one a, hm, mul_zero]
    · exact ⟨m, h0, hm⟩

 
@[book "def:rng-idempotent"]
def IsIdempotent [Ring R] (e : R) : Prop :=
  e ^ 2 = e

 
theorem isIdempotent_iff [Ring R] (e : R) : IsIdempotent e ↔ IsIdempotentElem e := by
  rw [IsIdempotent, IsIdempotentElem, sq]

 
@[book "def:rng-division-ring"]
def IsDivisionRing (R : Type*) [Ring R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ a : R, a ≠ 0 → IsUnit a

 
theorem isDivisionRing_of_divisionRing [DivisionRing R] : IsDivisionRing R :=
  ⟨one_ne_zero, fun _ ha => ha.isUnit⟩

 

@[book "def:rng-subring"]
def IsSubring [Ring R] (S : Set R) : Prop :=
  ∃ T : Subring R, (T : Set R) = S

 

@[book "prop:rng-subring-test"]
theorem isSubring_iff [Ring R] (S : Set R) :
    IsSubring S ↔
      1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.one_mem, fun a ha b hb => T.sub_mem ha hb, fun a ha b hb => T.mul_mem ha hb⟩
  · rintro ⟨h1, hsub, hmul⟩
    have h0 : (0 : R) ∈ S := by simpa using hsub 1 h1 1 h1
    have hneg : ∀ a ∈ S, -a ∈ S := fun a ha => by simpa using hsub 0 h0 a ha
    refine ⟨{ carrier := S
              one_mem' := h1
              mul_mem' := fun ha hb => hmul _ ha _ hb
              zero_mem' := h0
              add_mem' := fun {a b} ha hb => ?_
              neg_mem' := fun ha => hneg _ ha }, rfl⟩
    simpa using hsub a ha (-b) (hneg b hb)

 
@[book "def:rng-center"]
def center (R : Type*) [Ring R] : Set R :=
  {a | ∀ b : R, a * b = b * a}

 
theorem center_eq [Ring R] : center R = Set.center R := by
  ext a
  rw [Semigroup.mem_center_iff]
  exact ⟨fun h b => (h b).symm, fun h b => (h b).symm⟩

 
@[book "prop:rng-matrix-center"]
theorem matrix_center (F : Type*) [Field F] (n : ℕ) :
    center (Matrix (Fin n) (Fin n) F) =
      Set.range (fun c : F => c • (1 : Matrix (Fin n) (Fin n) F)) := by
  rw [center_eq, Matrix.center_eq_range]
  ext M
  simp [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

end Ring

section Hom

variable {R S : Type*} [Ring R] [Ring S]

 
@[book "def:rng-homomorphism"]
def IsRingHom (φ : R → S) : Prop :=
  (∀ a b, φ (a + b) = φ a + φ b) ∧ (∀ a b, φ (a * b) = φ a * φ b) ∧ φ 1 = 1

 
theorem isRingHom_iff (φ : R → S) : IsRingHom φ ↔ ∃ f : R →+* S, ⇑f = φ := by
  constructor
  · rintro ⟨hadd, hmul, hone⟩
    refine ⟨{ toFun := φ, map_one' := hone, map_mul' := hmul, map_add' := hadd
              map_zero' := ?_ }, rfl⟩
    have h := hadd 0 0
    rw [add_zero] at h
    simpa using h
  · rintro ⟨f, rfl⟩
    exact ⟨map_add f, map_mul f, map_one f⟩

 
@[book "prop:rng-from-z"]
theorem from_int : (∀ f g : ℤ →+* R, f = g) ∧ ∀ k : ℤ, Int.castRingHom R k = k • (1 : R) :=
  ⟨fun f g => Subsingleton.elim f g, fun k => by simp⟩

 
@[book "def:rng-kernel"]
def ker (φ : R →+* S) : Set R :=
  {a | φ a = 0}

 
@[book "def:rng-kernel"]
def im (φ : R →+* S) : Set S :=
  Set.range φ

 
theorem ker_eq (φ : R →+* S) : ker φ = (RingHom.ker φ : Set R) := by
  ext a
  simp [ker, RingHom.mem_ker]

 
@[book "def:rng-isomorphism"]
def IsRingIso (φ : R →+* S) : Prop :=
  Function.Bijective φ

 
@[book "def:rng-isomorphism"]
def Isomorphic (R S : Type*) [Ring R] [Ring S] : Prop :=
  Nonempty (R ≃+* S)

 
theorem isRingIso_iff (φ : R →+* S) : IsRingIso φ ↔ ∃ e : R ≃+* S, ⇑e = φ := by
  constructor
  · intro h
    exact ⟨RingEquiv.ofBijective φ h, rfl⟩
  · rintro ⟨e, he⟩
    rw [IsRingIso, ← he]
    exact e.bijective

 

@[book "def:rng-ideal"]
def IsIdeal (I : Set R) : Prop :=
  0 ∈ I ∧ (∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) ∧ (∀ a ∈ I, -a ∈ I) ∧
    ∀ r : R, ∀ a ∈ I, r * a ∈ I ∧ a * r ∈ I

 
theorem isIdeal_iff {A : Type*} [CommRing A] (I : Set A) :
    IsIdeal I ↔ ∃ J : Ideal A, (J : Set A) = I := by
  constructor
  · rintro ⟨h0, hadd, -, hmul⟩
    exact ⟨{ carrier := I, zero_mem' := h0, add_mem' := fun ha hb => hadd _ ha _ hb
             smul_mem' := fun r a ha => (hmul r a ha).1 }, rfl⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.zero_mem, fun a ha b hb => J.add_mem ha hb, fun a ha => J.neg_mem ha,
      fun r a ha => ⟨J.mul_mem_left r ha, J.mul_mem_right r ha⟩⟩

 

@[book "prop:rng-ideal-test"]
theorem ideal_test (I : Set R) (hI : I.Nonempty) :
    IsIdeal I ↔ (∀ a ∈ I, ∀ b ∈ I, a - b ∈ I) ∧ ∀ r : R, ∀ a ∈ I, r * a ∈ I ∧ a * r ∈ I := by
  constructor
  · rintro ⟨-, hadd, hneg, hmul⟩
    exact ⟨fun a ha b hb => by simpa [sub_eq_add_neg] using hadd a ha (-b) (hneg b hb), hmul⟩
  · rintro ⟨hsub, hmul⟩
    obtain ⟨x, hx⟩ := hI
    have h0 : (0 : R) ∈ I := by simpa using hsub x hx x hx
    have hneg : ∀ a ∈ I, -a ∈ I := fun a ha => by simpa using hsub 0 h0 a ha
    exact ⟨h0, fun a ha b hb => by simpa using hsub a ha (-b) (hneg b hb), hneg, hmul⟩

 

@[book "prop:rng-ideal-test"]
theorem ideal_eq_top_iff {A : Type*} [CommRing A] (I : Ideal A) :
    (I = ⊤ ↔ (1 : A) ∈ I) ∧ (I = ⊤ ↔ ∃ u ∈ I, IsUnit u) := by
  refine ⟨Ideal.eq_top_iff_one I, ⟨fun h => ⟨1, h ▸ Submodule.mem_top, isUnit_one⟩, ?_⟩⟩
  rintro ⟨u, hu, hunit⟩
  exact Ideal.eq_top_of_isUnit_mem I hu hunit

 
@[book "thm:rng-kernel-ideal"]
theorem ker_isIdeal (φ : R →+* S) : IsIdeal (ker φ) := by
  refine ⟨map_zero φ, fun a ha b hb => ?_, fun a ha => ?_, fun r a ha => ⟨?_, ?_⟩⟩
  · change φ (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  · change φ (-a) = 0
    rw [map_neg, ha, neg_zero]
  · change φ (r * a) = 0
    rw [map_mul, ha, mul_zero]
  · change φ (a * r) = 0
    rw [map_mul, ha, zero_mul]

end Hom

section Ideals

variable {A : Type*} [CommRing A]

 
@[book "def:rng-generated-ideal"]
def generated {n : ℕ} (a : Fin n → A) : Set A :=
  {x | ∃ r : Fin n → A, x = ∑ i, r i * a i}

 
@[book "def:rng-generated-ideal"]
def principal (a : A) : Set A :=
  {x | ∃ r : A, x = r * a}

 
theorem generated_eq {n : ℕ} (a : Fin n → A) :
    generated a = (Ideal.span (Set.range a) : Set A) := by
  ext x
  rw [SetLike.mem_coe, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  simp only [generated, Set.mem_ofPred_eq, smul_eq_mul]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

 
theorem principal_eq (a : A) : principal a = (Ideal.span {a} : Set A) := by
  ext x
  rw [SetLike.mem_coe, Ideal.mem_span_singleton']
  exact ⟨fun ⟨r, hr⟩ => ⟨r, hr.symm⟩, fun ⟨r, hr⟩ => ⟨r, hr.symm⟩⟩

 

@[book "prop:rng-ideal-operations"]
theorem ideal_operations (I J : Ideal A) :
    (∀ x, x ∈ I ⊔ J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      ((I ⊓ J : Ideal A) : Set A) = (I : Set A) ∩ (J : Set A) ∧
      (∀ K : Ideal A, I * J ≤ K ↔ ∀ a ∈ I, ∀ b ∈ J, a * b ∈ K) ∧
      (I * J ≤ I ⊓ J ∧ I ⊓ J ≤ I ∧ I ≤ I ⊔ J) ∧ ∀ K : Ideal A, I ≤ K → J ≤ K → I ⊔ J ≤ K :=
  ⟨fun _ => Submodule.mem_sup, Submodule.coe_inf, fun _ => Ideal.mul_le,
    ⟨Ideal.mul_le_inf, inf_le_left, le_sup_left⟩, fun _ hI hJ => sup_le hI hJ⟩

 
@[book "thm:rng-ideals-of-z"]
theorem ideals_of_int (I : Ideal ℤ) : ∃! n : ℕ, I = Ideal.span {(n : ℤ)} := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  rw [Ideal.submodule_span_eq] at hg
  refine ⟨g.natAbs, ?_, fun m hm => ?_⟩
  · dsimp only
    rw [hg, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs,
      Int.natAbs_natCast]
  · rw [hg, Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs,
      Int.natAbs_natCast] at hm
    exact hm.symm

 

@[book "thm:rng-field-ideals"]
theorem isField_iff_ideals [Nontrivial A] : IsField A ↔ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤ := by
  rw [Ring.isField_iff_isSimpleOrder_ideal]
  exact ⟨fun h I => h.eq_bot_or_eq_top I, fun h => ⟨h⟩⟩

end Ideals

 
@[book "prop:rng-hom-from-field"]
theorem hom_from_field_injective {F S : Type*} [Field F] [Ring S] [Nontrivial S]
    (φ : F →+* S) : Function.Injective φ :=
  φ.injective

 

@[book "prop:rng-matrix-ideals"]
theorem matrix_ideals (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n)
    (I : TwoSidedIdeal (Matrix (Fin n) (Fin n) F)) : I = ⊥ ∨ I = ⊤ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact IsSimpleOrder.eq_bot_or_eq_top I

end Math3.A4
```
-/

/-!
## A4 Chapter 2: Quotient Rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch02QuotientRings.lean) · 20 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 2 of A4 Rings. The quotient ring `R/I` of the book is `R ⧸ I` of
Mathlib, and the quotient map `a ↦ a + I` is `Ideal.Quotient.mk I`. Most results are stated
for a commutative ring, where an ideal of the book is `Ideal R` of Mathlib. The ring
`F[x]/(f)` of the book, with the class `α` of `x`, is `AdjoinRoot f` with `AdjoinRoot.root f`.

```text
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.A4.Ch01RingsIdeals

 

universe u

namespace Math3.A4

open Polynomial

 

@[book "prop:rquo-well-defined"]
theorem product_well_defined {R : Type*} [Ring R] (I : AddSubgroup R) :
    (∀ a a' b b' : R, a - a' ∈ I → b - b' ∈ I → a * b - a' * b' ∈ I) ↔
      ∀ r : R, ∀ x ∈ I, r * x ∈ I ∧ x * r ∈ I := by
  constructor
  · intro h r x hx
    refine ⟨?_, ?_⟩
    · simpa using h r r x 0 (by simp [I.zero_mem]) (by simpa using hx)
    · simpa using h x 0 r r (by simpa using hx) (by simp [I.zero_mem])
  · intro h a a' b b' ha hb
    have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by
      simp only [mul_sub, sub_mul]
      abel
    rw [e]
    exact I.add_mem (h a _ hb).1 (h b' _ ha).2

section Comm

variable {A S : Type*} [CommRing A] [CommRing S]

 
@[book "def:rquo-quotient-ring"]
abbrev QuotientRing (I : Ideal A) : Type _ :=
  A ⧸ I

 
@[book "def:rquo-quotient-ring"]
abbrev quotientMap (I : Ideal A) : A →+* QuotientRing I :=
  Ideal.Quotient.mk I

 
theorem quotientMap_eq_iff (I : Ideal A) (a b : A) :
    quotientMap I a = quotientMap I b ↔ a - b ∈ I :=
  Ideal.Quotient.eq

 

@[book "prop:rquo-ideals-kernels"]
theorem isIdeal_iff_kernel {A : Type u} [CommRing A] (I : Set A) :
    IsIdeal I ↔ ∃ (T : Type u) (_ : CommRing T) (φ : A →+* T), ker φ = I := by
  constructor
  · intro h
    obtain ⟨J, rfl⟩ := (isIdeal_iff I).mp h
    refine ⟨A ⧸ J, inferInstance, Ideal.Quotient.mk J, ?_⟩
    rw [ker_eq, Ideal.mk_ker]
  · rintro ⟨T, _, φ, rfl⟩
    exact ker_isIdeal φ

 

@[book "prop:rquo-universal"]
theorem quotient_universal (I : Ideal A) (φ : A →+* S) (h : I ≤ RingHom.ker φ) :
    ∃! ψ : A ⧸ I →+* S, ∀ a : A, ψ (Ideal.Quotient.mk I a) = φ a := by
  have h' : ∀ a ∈ I, φ a = 0 := fun a ha => h ha
  refine ⟨Ideal.Quotient.lift I φ h', fun a => Ideal.Quotient.lift_mk I φ h', fun ψ hψ => ?_⟩
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp only [RingHom.comp_apply]
  rw [hψ a, Ideal.Quotient.lift_mk]

 

@[book "thm:rquo-first-isomorphism"]
theorem first_isomorphism (φ : A →+* S) :
    IsIdeal (ker φ) ∧ IsSubring (Set.range φ) ∧
      ∃ e : A ⧸ RingHom.ker φ ≃+* φ.range,
        ∀ a : A, (e (Ideal.Quotient.mk _ a) : S) = φ a :=
  ⟨ker_isIdeal φ, ⟨φ.range, RingHom.coe_range φ⟩, RingHom.quotientKerEquivRange φ,
    fun _ => rfl⟩

 

@[book "prop:rquo-image-preimage"]
theorem image_preimage (φ : A →+* S) :
    (∀ J : Ideal S, IsIdeal (φ ⁻¹' (J : Set S)) ∧ ker φ ⊆ φ ⁻¹' (J : Set S)) ∧
      (Function.Surjective φ → ∀ I : Ideal A, IsIdeal (φ '' (I : Set A))) := by
  refine ⟨fun J => ⟨(isIdeal_iff _).mpr ⟨J.comap φ, rfl⟩, fun a ha => ?_⟩,
    fun hφ I => (isIdeal_iff _).mpr ⟨I.map φ, ?_⟩⟩
  · change φ a ∈ J
    rw [show φ a = 0 from ha]
    exact J.zero_mem
  · ext y
    rw [SetLike.mem_coe, Ideal.mem_map_iff_of_surjective φ hφ]
    rfl

 

@[book "thm:rquo-correspondence"]
theorem correspondence (I : Ideal A) :
    (∀ J : Ideal A, I ≤ J → (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J) ∧
      (∀ K : Ideal (A ⧸ I), (K.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = K) ∧
      (∀ J₁ J₂ : Ideal A, I ≤ J₁ → I ≤ J₂ →
        (J₁ ≤ J₂ ↔ J₁.map (Ideal.Quotient.mk I) ≤ J₂.map (Ideal.Quotient.mk I))) := by
  have hc : ∀ J : Ideal A, I ≤ J →
      (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
    intro J hJ
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hJ]
  refine ⟨hc, fun K => Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K,
    fun J₁ J₂ h₁ h₂ => ⟨Ideal.map_mono, fun h => ?_⟩⟩
  rw [← hc J₁ h₁, ← hc J₂ h₂]
  exact Ideal.comap_mono h

 

@[book "prop:rquo-third-isomorphism"]
theorem third_isomorphism (I J : Ideal A) (h : I ≤ J) :
    ∃ e : (A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* A ⧸ J,
      ∀ a : A, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk J a :=
  ⟨DoubleQuot.quotQuotEquivQuotOfLE h, fun a => DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk a h⟩

 
theorem isSubring_add (T : Subring A) (I : Ideal A) :
    IsSubring {x | ∃ s ∈ T, ∃ a ∈ I, x = s + a} := by
  rw [isSubring_iff]
  refine ⟨⟨1, T.one_mem, 0, I.zero_mem, (add_zero 1).symm⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, a, ha, rfl⟩ _ ⟨t, ht, b, hb, rfl⟩
    exact ⟨s - t, T.sub_mem hs ht, a - b, I.sub_mem ha hb, by ring⟩
  · rintro _ ⟨s, hs, a, ha, rfl⟩ _ ⟨t, ht, b, hb, rfl⟩
    refine ⟨s * t, T.mul_mem hs ht, s * b + a * t + a * b, ?_, by ring⟩
    exact I.add_mem (I.add_mem (I.mul_mem_left s hb) (I.mul_mem_right t ha))
      (I.mul_mem_left a hb)

 

@[book "prop:rquo-second-isomorphism"]
theorem second_isomorphism (T : Subring A) (I : Ideal A) :
    ∃ U : Subring A, (U : Set A) = {x | ∃ s ∈ T, ∃ a ∈ I, x = s + a} ∧
      ∃ hTU : T ≤ U, ∃ e : T ⧸ I.comap T.subtype ≃+* U ⧸ I.comap U.subtype,
        ∀ s : T, e (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Subring.inclusion hTU s) := by
  obtain ⟨U, hU⟩ := isSubring_add T I
  have hTU : T ≤ U := fun s hs => by
    rw [← SetLike.mem_coe, hU]
    exact ⟨s, hs, 0, I.zero_mem, (add_zero s).symm⟩
  let f : T →+* U ⧸ I.comap U.subtype :=
    (Ideal.Quotient.mk (I.comap U.subtype)).comp (Subring.inclusion hTU)
  have hsurj : Function.Surjective f := by
    rintro ⟨u⟩
    have hu : (u : A) ∈ (U : Set A) := u.2
    rw [hU] at hu
    obtain ⟨s, hs, a, ha, hsa⟩ := hu
    refine ⟨⟨s, hs⟩, ?_⟩
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ u
    rw [Ideal.Quotient.eq, Ideal.mem_comap]
    change (s : A) - u ∈ I
    rw [hsa]
    simpa using I.neg_mem ha
  have hker : RingHom.ker f = I.comap T.subtype := by
    ext s
    rw [RingHom.mem_ker, Ideal.mem_comap]
    change Ideal.Quotient.mk _ _ = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    rfl
  refine ⟨U, hU, hTU, (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj), fun s => rfl⟩

 
@[book "def:rquo-prime-ideal"]
def IsPrimeIdeal (P : Ideal A) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : A, a * b ∈ P → a ∈ P ∨ b ∈ P

 
theorem isPrimeIdeal_iff (P : Ideal A) : IsPrimeIdeal P ↔ P.IsPrime :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun {a b} h => h2 a b h⟩, fun h => ⟨h.ne_top, fun _ _ => h.mem_or_mem⟩⟩

 
@[book "def:rquo-maximal-ideal"]
def IsMaximalIdeal (M : Ideal A) : Prop :=
  M ≠ ⊤ ∧ ∀ J : Ideal A, M ≤ J → J = M ∨ J = ⊤

 
theorem isMaximalIdeal_iff (M : Ideal A) : IsMaximalIdeal M ↔ M.IsMaximal := by
  rw [Ideal.isMaximal_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun J hJ => ?_⟩
    rcases h2 J hJ.le with h | h
    · exact absurd h hJ.ne'
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun J hJ => ?_⟩
    rcases eq_or_lt_of_le hJ with h | h
    · exact Or.inl h.symm
    · exact Or.inr (h2 J h)

 

@[book "thm:rquo-prime-maximal"]
theorem prime_maximal_quotient (I : Ideal A) :
    (I.IsPrime ↔ IsDomain (A ⧸ I)) ∧ (I.IsMaximal ↔ IsField (A ⧸ I)) :=
  ⟨Ideal.Quotient.isDomain_iff_prime I |>.symm,
    Ideal.Quotient.maximal_ideal_iff_isField_quotient I⟩

 
@[book "prop:rquo-maximal-is-prime"]
theorem maximal_isPrime (M : Ideal A) (h : M.IsMaximal) : M.IsPrime :=
  h.isPrime

 
@[book "prop:rquo-maximal-exists"]
theorem exists_maximal_le (I : Ideal A) (hI : I ≠ ⊤) : ∃ M : Ideal A, M.IsMaximal ∧ I ≤ M :=
  Ideal.exists_le_maximal I hI

 

@[book "cor:rquo-nonunit-maximal"]
theorem nonunit_maximal [Nontrivial A] :
    (∃ M : Ideal A, M.IsMaximal) ∧ ∀ a : A, ¬IsUnit a → ∃ M : Ideal A, M.IsMaximal ∧ a ∈ M :=
  ⟨Ideal.exists_maximal A, fun _ ha => exists_max_ideal_of_mem_nonunits ha⟩

end Comm

 
@[book "cor:rquo-zn-field"]
theorem zmod_field_iff {n : ℕ} (hn : 2 ≤ n) :
    (IsField (ZMod n) ↔ IsDomain (ZMod n)) ∧ (IsDomain (ZMod n) ↔ n.Prime) := by
  have : NeZero n := ⟨by omega⟩
  have hfin : IsDomain (ZMod n) → IsField (ZMod n) := fun _ => Finite.isDomain_to_isField _
  have hdom : IsDomain (ZMod n) ↔ n.Prime := by
    constructor
    · intro _
      have h := CharP.char_is_prime_or_zero (ZMod n) n
      exact h.resolve_right (NeZero.ne n)
    · intro hp
      have : Fact n.Prime := ⟨hp⟩
      infer_instance
  exact ⟨⟨fun h => h.isDomain, hfin⟩, hdom⟩

section Poly

variable {F : Type*} [Field F]

 

@[book "prop:rquo-irreducible-maximal"]
theorem irreducible_tfae (f : F[X]) (hf : 1 ≤ f.natDegree) :
    List.TFAE [Irreducible f, (Ideal.span {f}).IsMaximal, IsField (F[X] ⧸ Ideal.span {f}),
      IsDomain (F[X] ⧸ Ideal.span {f})] := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  tfae_have 1 → 2 := fun h => PrincipalIdealRing.isMaximal_of_irreducible h
  tfae_have 2 ↔ 3 := Ideal.Quotient.maximal_ideal_iff_isField_quotient _
  tfae_have 2 → 4 := fun h => (Ideal.Quotient.isDomain_iff_prime _).mpr h.isPrime
  tfae_have 4 → 1 := fun h =>
    ((Ideal.span_singleton_prime hf0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp h)).irreducible
  tfae_finish

 

@[book "thm:rquo-adjoin-root"]
theorem adjoin_root (f : F[X]) [Fact (Irreducible f)] :
    IsField (AdjoinRoot f) ∧ Function.Injective (AdjoinRoot.of f) ∧
      f.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).gen = AdjoinRoot.root f ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).dim = f.natDegree ∧
      Module.finrank F (AdjoinRoot f) = f.natDegree :=
  ⟨Field.toIsField _, (AdjoinRoot.of f).injective, AdjoinRoot.eval₂_root f, rfl, rfl,
    (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finrank⟩

 
@[book "cor:rquo-root-exists"]
theorem root_exists {F : Type u} [Field F] (g : F[X]) (hg : 1 ≤ g.natDegree) :
    ∃ (K : Type u) (_ : Field K) (i : F →+* K),
      Function.Injective i ∧ ∃ α : K, g.eval₂ i α = 0 := by
  have hdeg : g.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap F (AlgebraicClosure F)) g hdeg
  exact ⟨AlgebraicClosure F, inferInstance, algebraMap F _, (algebraMap F _).injective, α, hα⟩

end Poly

end Math3.A4
```
-/

/-!
## A4 Chapter 3: Domains and Fractions

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch03DomainsFractions.lean) · 30 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 3 of A4 Rings. A domain of the book is a commutative ring with
`IsDomain`. The ring `ℤ[√d]` of the book is `ℤ√d` (`Zsqrtd d`) of Mathlib, the pairs `(a, b)`
read as `a + b√d`; its conjugate is `star` and its norm is `Zsqrtd.norm`. The field of fractions
`Frac R` is `FractionRing R`, and the class `a/b` is `algebraMap a / algebraMap b`. The
Frobenius map is `frobenius R p`. The local ring `ℤ_(p)` is the localization of `ℤ` at the
prime ideal `(p)`.

```text
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Math3.A4.Ch02QuotientRings

 

namespace Math3.A4

open Polynomial

section Domain

variable {A : Type*} [CommRing A]

 
@[book "def:idom-domain"]
def IsIntegralDomain (A : Type*) [CommRing A] : Prop :=
  (1 : A) ≠ 0 ∧ ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0

 
theorem isIntegralDomain_iff : IsIntegralDomain A ↔ IsDomain A := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial, nontrivial_iff, noZeroDivisors_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun {a b} h => h2 a b h, ⟨1, 0, h1⟩⟩
  · rintro ⟨h2, x, y, hxy⟩
    refine ⟨fun h => hxy ?_, fun a b h => h2 h⟩
    rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero]

 

@[book "prop:idom-cancellation"]
theorem isIntegralDomain_iff_cancel [Nontrivial A] :
    IsIntegralDomain A ↔ ∀ a b c : A, c ≠ 0 → a * c = b * c → a = b := by
  constructor
  · rintro ⟨-, h⟩ a b c hc habc
    have : (a - b) * c = 0 := by rw [sub_mul, habc, sub_self]
    rcases h _ _ this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hc
  · intro h
    refine ⟨one_ne_zero, fun a b hab => ?_⟩
    by_cases hb : b = 0
    · exact Or.inr hb
    · exact Or.inl (h a 0 b hb (by rw [hab, zero_mul]))

 
@[book "prop:idom-zn-domain"]
theorem zmod_isDomain_iff {n : ℕ} (hn : 2 ≤ n) : IsDomain (ZMod n) ↔ n.Prime :=
  (zmod_field_iff hn).2

 
@[book "thm:idom-finite-domain-field"]
theorem finite_domain_isField [IsDomain A] [Finite A] : IsField A :=
  Finite.isDomain_to_isField A

 
@[book "prop:idom-roots"]
theorem card_roots_le [IsDomain A] (f : A[X]) (hf : f ≠ 0) (s : Finset A)
    (hs : ∀ x ∈ s, f.IsRoot x) : s.card ≤ f.natDegree :=
  Polynomial.card_le_degree_of_subset_roots fun x hx => (Polynomial.mem_roots hf).mpr (hs x hx)

 
@[book "thm:idom-characteristic"]
theorem ringChar_eq_zero_or_prime [IsDomain A] : ringChar A = 0 ∨ (ringChar A).Prime :=
  (CharP.char_is_prime_or_zero A (ringChar A)).symm

 

@[book "cor:idom-finite-domain-size"]
theorem finite_domain_card [IsDomain A] [Finite A] :
    IsField A ∧ ∃ p : ℕ, p.Prime ∧ CharP A p ∧ ∃ k : ℕ, 1 ≤ k ∧ Nat.card A = p ^ k := by
  have hp : (ringChar A).Prime :=
    (CharP.char_is_prime_or_zero A (ringChar A)).resolve_right
      (CharP.char_ne_zero_of_finite A (ringChar A))
  refine ⟨finite_domain_isField, ringChar A, hp, inferInstance, ?_⟩
  let _ : Field A := (finite_domain_isField (A := A)).toField
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨k, -, hk⟩ := FiniteField.card A (ringChar A)
  exact ⟨k, k.pos, by rw [Nat.card_eq_fintype_card, hk]⟩

end Domain

 
@[book "lem:idom-binomial-mod-p"]
theorem prime_dvd_choose {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k < p) :
    p ∣ p.choose k :=
  Nat.Prime.dvd_choose_self hp hk.ne' hkp

section Quadratic

 
@[book "def:idom-quadratic-ring"]
abbrev QuadInt (d : ℤ) : Type :=
  ℤ√d

variable {d : ℤ}

 
@[book "def:idom-norm"]
def conj (x : ℤ√d) : ℤ√d :=
  ⟨x.re, -x.im⟩

 
@[book "def:idom-norm"]
def qnorm (x : ℤ√d) : ℤ :=
  x.re ^ 2 - d * x.im ^ 2

 
theorem conj_eq_star (x : ℤ√d) : conj x = star x := by
  ext <;> simp [conj]

 
theorem qnorm_eq (x : ℤ√d) : qnorm x = x.norm ∧ ((qnorm x : ℤ) : ℤ√d) = x * conj x := by
  have h : qnorm x = x.norm := by
    rw [qnorm, Zsqrtd.norm_def]
    ring
  exact ⟨h, by rw [h, conj_eq_star, Zsqrtd.norm_eq_mul_conj]⟩

 
@[book "prop:idom-norm-multiplicative"]
theorem conj_mul_qnorm_mul (x y : ℤ√d) :
    conj (x * y) = conj x * conj y ∧ qnorm (x * y) = qnorm x * qnorm y := by
  simp only [conj_eq_star, (qnorm_eq _).1]
  exact ⟨star_mul' x y, Zsqrtd.norm_mul x y⟩

 

@[book "prop:idom-units-norm"]
theorem isUnit_iff_qnorm (x : ℤ√d) :
    (IsUnit x ↔ qnorm x = 1 ∨ qnorm x = -1) ∧
      (qnorm x = 1 ∨ qnorm x = -1 → x * ((qnorm x : ℤ√d) * conj x) = 1) := by
  refine ⟨by rw [Zsqrtd.isUnit_iff_norm_isUnit, ← (qnorm_eq x).1, Int.isUnit_iff], fun h => ?_⟩
  rw [mul_left_comm, ← (qnorm_eq x).2, ← Int.cast_mul]
  rcases h with h | h <;> rw [h] <;> norm_num

 
def unitSqrt2 : (ℤ√2)ˣ where
  val := ⟨1, 1⟩
  inv := ⟨-1, 1⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

 
theorem eq_pow_of_norm (b : ℕ) :
    ∀ a : ℤ, 1 ≤ a → (a ^ 2 - 2 * (b : ℤ) ^ 2 = 1 ∨ a ^ 2 - 2 * (b : ℤ) ^ 2 = -1) →
      ∃ n : ℕ, (⟨a, b⟩ : ℤ√2) = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a ha hn
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have : a = 1 := by
        push_cast at hn
        rcases hn with h | h <;> nlinarith
      subst this
      exact ⟨0, by ext <;> simp⟩
    · have hb1 : (1 : ℤ) ≤ b := by exact_mod_cast hb
      have h2b : a < 2 * b := by rcases hn with h | h <;> nlinarith
      have hab : (b : ℤ) ≤ a := by rcases hn with h | h <;> nlinarith
      obtain ⟨c, hc⟩ : ∃ c : ℕ, (c : ℤ) = a - b := ⟨(a - b).toNat, Int.toNat_of_nonneg (by omega)⟩
      have hcb : c < b := by omega
      obtain ⟨m, hm⟩ := ih c hcb (2 * b - a) (by omega) (by
        rw [hc]
        rcases hn with h | h
        · right; nlinarith
        · left; nlinarith)
      refine ⟨m + 1, ?_⟩
      rw [pow_succ, Units.val_mul, ← hm]
      change _ = (⟨2 * b - a, c⟩ : ℤ√2) * ⟨1, 1⟩
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> rw [hc] <;> ring

 
theorem eq_zpow_of_pos (a b : ℤ) (ha : 1 ≤ a)
    (hn : a ^ 2 - 2 * b ^ 2 = 1 ∨ a ^ 2 - 2 * b ^ 2 = -1) :
    ∃ n : ℤ, (⟨a, b⟩ : ℤ√2) = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) ∨
      (⟨a, b⟩ : ℤ√2) = -((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  rcases le_or_gt 0 b with hb | hb
  · obtain ⟨m, hm⟩ := eq_pow_of_norm b.toNat a ha (by rwa [Int.toNat_of_nonneg hb])
    rw [Int.toNat_of_nonneg hb] at hm
    exact ⟨m, Or.inl (by rw [hm, zpow_natCast])⟩
  · obtain ⟨m, hm⟩ := eq_pow_of_norm (-b).toNat a ha (by rwa [Int.toNat_of_nonneg (by omega),
      neg_sq])
    rw [Int.toNat_of_nonneg (by omega)] at hm
    have hprod : (⟨a, b⟩ : ℤ√2) * ⟨a, -b⟩ = ((a ^ 2 - 2 * b ^ 2 : ℤ) : ℤ√2) := by
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;>
        ring
    refine ⟨-(m : ℤ), ?_⟩
    rw [zpow_neg, zpow_natCast]
    rcases hn with h | h
    · left
      rw [h, Int.cast_one, hm] at hprod
      exact Units.eq_inv_of_mul_eq_one_right hprod
    · right
      rw [h, Int.cast_neg, Int.cast_one, hm] at hprod
      rw [← Units.eq_inv_of_mul_eq_one_right (a := -(⟨a, b⟩ : ℤ√2))
        (by rw [neg_mul, hprod, neg_neg]), neg_neg]

 
@[book "prop:idom-sqrt2-units"]
theorem sqrt2_units (x : ℤ√2) :
    IsUnit x ↔ ∃ n : ℤ, x = ((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) ∨
      x = -((unitSqrt2 ^ n : (ℤ√2)ˣ) : ℤ√2) := by
  constructor
  · intro hx
    have hn := ((isUnit_iff_qnorm x).1.mp hx)
    simp only [qnorm] at hn
    rcases lt_trichotomy x.re 0 with ha | ha | ha
    · obtain ⟨n, hn'⟩ := eq_zpow_of_pos (-x.re) (-x.im) (by omega) (by rwa [neg_sq, neg_sq])
      refine ⟨n, ?_⟩
      have hx' : x = -(⟨-x.re, -x.im⟩ : ℤ√2) := by ext <;> simp
      rcases hn' with h | h
      · exact Or.inr (by rw [hx', h])
      · exact Or.inl (by rw [hx', h, neg_neg])
    · exfalso
      rw [ha] at hn
      rcases hn with h | h
      · nlinarith
      · have : 2 * (x.im * x.im) = 1 := by nlinarith
        omega
    · obtain ⟨n, hn'⟩ := eq_zpow_of_pos x.re x.im (by omega) hn
      exact ⟨n, by rwa [show (⟨x.re, x.im⟩ : ℤ√2) = x from rfl] at hn'⟩
  · rintro ⟨n, h | h⟩ <;> rw [h]
    · exact Units.isUnit _
    · exact (Units.isUnit _).neg

end Quadratic

section Frobenius

variable (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

 
@[book "def:idom-frobenius"]
def frob : A → A :=
  fun x => x ^ p

 
theorem frob_eq : frob A p = frobenius A p := by
  ext x
  rw [frob, frobenius_def]

 
@[book "prop:idom-frobenius-hom"]
theorem frob_isRingHom : IsRingHom (frob A p) := by
  rw [isRingHom_iff, frob_eq]
  exact ⟨frobenius A p, rfl⟩

 
@[book "prop:idom-frobenius-hom"]
theorem frob_injective [IsDomain A] : Function.Injective (frob A p) := by
  rw [frob_eq]
  exact frobenius_inj A p

 
@[book "prop:idom-frobenius-hom"]
theorem frob_bijective (K : Type*) [Field K] [Finite K] [CharP K p] :
    Function.Bijective (frob K p) :=
  Finite.injective_iff_bijective.mp (frob_injective K p)

end Frobenius

 
@[book "cor:idom-fermat"]
theorem fermat (p : ℕ) [Fact p.Prime] :
    (∀ a : ZMod p, a ^ p = a) ∧ ∀ a : ℤ, a ^ p ≡ a [ZMOD p] := by
  refine ⟨ZMod.pow_card, fun a => ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow]
  exact ZMod.pow_card _

section Fractions

variable {A : Type*} [CommRing A] [IsDomain A]

 
def pairRel (x y : A × {b : A // b ≠ 0}) : Prop :=
  x.1 * y.2 = x.2 * y.1

 
@[book "prop:idom-pairs-relation"]
theorem pairRel_equivalence : Equivalence (pairRel (A := A)) := by
  refine ⟨fun x => mul_comm _ _, fun {x y} h => ?_, fun {x y z} hxy hyz => ?_⟩
  · simp only [pairRel] at h ⊢
    rw [mul_comm, ← h, mul_comm]
  · simp only [pairRel] at hxy hyz ⊢
    have hy : (y.2 : A) ≠ 0 := y.2.2
    apply mul_left_cancel₀ hy
    calc (y.2 : A) * (x.1 * z.2) = (x.1 * y.2) * z.2 := by ring
      _ = (x.2 * y.1) * z.2 := by rw [hxy]
      _ = x.2 * (y.1 * z.2) := by ring
      _ = x.2 * (y.2 * z.1) := by rw [hyz]
      _ = (y.2 : A) * (x.2 * z.1) := by ring

 
@[book "def:idom-field-of-fractions"]
abbrev Frac (A : Type*) [CommRing A] [IsDomain A] : Type _ :=
  FractionRing A

 
@[book "def:idom-field-of-fractions"]
noncomputable def frac (a b : A) : Frac A :=
  algebraMap A (Frac A) a / algebraMap A (Frac A) b

 

@[book "thm:idom-fraction-field"]
theorem fraction_field :
    IsField (Frac A) ∧ Function.Injective (algebraMap A (Frac A)) ∧
      ∀ z : Frac A, ∃ a b : A, b ≠ 0 ∧ z = algebraMap A _ a * (algebraMap A _ b)⁻¹ := by
  refine ⟨Field.toIsField _, IsFractionRing.injective A (Frac A), fun z => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, div_eq_mul_inv _ _⟩

 

@[book "thm:idom-universal"]
theorem fraction_universal {K : Type*} [Field K] (φ : A →+* K) (hφ : Function.Injective φ) :
    ∃! Φ : Frac A →+* K, ∀ a : A, Φ (algebraMap A _ a) = φ a := by
  refine ⟨IsFractionRing.lift hφ, IsFractionRing.lift_algebraMap hφ, fun Ψ hΨ => ?_⟩
  apply IsLocalization.ringHom_ext (nonZeroDivisors A)
  ext a
  simp [hΨ a, IsFractionRing.lift_algebraMap hφ]

 
@[book "thm:idom-universal"]
theorem fraction_lift_spec {K : Type*} [Field K] (φ : A →+* K) (hφ : Function.Injective φ) :
    (∀ a b : A, IsFractionRing.lift hφ (frac a b) = φ a * (φ b)⁻¹) ∧
      Function.Injective (IsFractionRing.lift (K := Frac A) hφ) := by
  refine ⟨fun a b => ?_, (IsFractionRing.lift (K := Frac A) hφ).injective⟩
  rw [frac, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
    div_eq_mul_inv]

end Fractions

 

@[book "cor:idom-smallest-field"]
theorem smallest_field {K : Type*} [Field K] (R : Subring K) :
    let L : Set K := {x | ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a * b⁻¹}
    (∃ F : Subfield K, (F : Set K) = L) ∧ (∀ F : Subfield K, (R : Set K) ⊆ F → L ⊆ F) ∧
      ∃ Φ : FractionRing R →+* K, Function.Injective Φ ∧ Set.range Φ = L := by
  intro L
  refine ⟨⟨Subfield.closure R, ?_⟩, fun F hF => ?_, ?_⟩
  · ext x
    rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      by_cases h0 : z = 0
      · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [h0]⟩
      · exact ⟨y, hy, z, hz, h0, div_eq_mul_inv y z⟩
    · rintro ⟨a, ha, b, hb, -, rfl⟩
      exact ⟨a, ha, b, hb, div_eq_mul_inv a b⟩
  · rintro _ ⟨a, ha, b, hb, -, rfl⟩
    exact F.mul_mem (hF ha) (F.inv_mem (hF hb))
  · have hinj : Function.Injective R.subtype := Subtype.val_injective
    refine ⟨IsFractionRing.lift hinj,
      (IsFractionRing.lift (K := FractionRing R) hinj).injective, ?_⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      refine ⟨a, a.2, b, b.2, ?_, ?_⟩
      · exact fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
      · rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
          div_eq_mul_inv]
        rfl
    · rintro ⟨a, ha, b, hb, -, rfl⟩
      refine ⟨algebraMap R _ ⟨a, ha⟩ / algebraMap R _ ⟨b, hb⟩, ?_⟩
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
        div_eq_mul_inv]
      rfl

section Localization

variable {A : Type*} [CommRing A]

 
@[book "def:idom-multiplicative-set"]
def IsMultiplicativeSet (S : Set A) : Prop :=
  1 ∈ S ∧ ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S

 
theorem isMultiplicativeSet_iff (S : Set A) :
    IsMultiplicativeSet S ↔ ∃ M : Submonoid A, (M : Set A) = S := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨{ carrier := S, one_mem' := h1, mul_mem' := fun ha hb => h2 _ ha _ hb }, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨M.one_mem, fun s hs t ht => M.mul_mem hs ht⟩

variable [IsDomain A]

 
@[book "def:idom-ring-of-fractions"]
def ringOfFractions (S : Set A) : Set (Frac A) :=
  {x | ∃ a : A, ∃ s ∈ S, x = frac a s}

 

@[book "prop:idom-ring-of-fractions"]
theorem ringOfFractions_spec (S : Set A) (hS : IsMultiplicativeSet S) (h0 : (0 : A) ∉ S) :
    IsSubring (ringOfFractions S) ∧ Set.range (algebraMap A (Frac A)) ⊆ ringOfFractions S ∧
      ∀ s ∈ S, ∃ y ∈ ringOfFractions S, algebraMap A (Frac A) s * y = 1 := by
  have hinj := IsFractionRing.injective A (Frac A)
  have hne : ∀ s ∈ S, algebraMap A (Frac A) s ≠ 0 := fun s hs =>
    (map_ne_zero_iff _ hinj).mpr (fun h => h0 (h ▸ hs))
  refine ⟨(isSubring_iff _).mpr ⟨⟨1, 1, hS.1, by simp [frac]⟩, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨a, s, hs, rfl⟩ _ ⟨b, t, ht, rfl⟩
    refine ⟨a * t - s * b, s * t, hS.2 s hs t ht, ?_⟩
    simp only [frac, map_sub, map_mul]
    rw [div_sub_div _ _ (hne s hs) (hne t ht)]
  · rintro _ ⟨a, s, hs, rfl⟩ _ ⟨b, t, ht, rfl⟩
    refine ⟨a * b, s * t, hS.2 s hs t ht, ?_⟩
    simp only [frac, map_mul]
    rw [div_mul_div_comm]
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, 1, hS.1, by simp [frac]⟩
  · intro s hs
    refine ⟨frac 1 s, ⟨1, s, hs, rfl⟩, ?_⟩
    rw [frac, map_one, mul_one_div, div_self (hne s hs)]

end Localization

 
instance span_prime_isPrime (p : ℕ) [Fact p.Prime] : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

 
abbrev LocalZ (p : ℕ) [Fact p.Prime] : Type :=
  Localization.AtPrime (Ideal.span {(p : ℤ)})

 

@[book "prop:idom-local"]
theorem localZ_spec (p : ℕ) [Fact p.Prime] :
    (∀ (a : ℤ) (b : (Ideal.span {(p : ℤ)}).primeCompl),
        IsUnit (IsLocalization.mk' (LocalZ p) a b) ↔ ¬(p : ℤ) ∣ a) ∧
      (∀ x : LocalZ p, x ∈ IsLocalRing.maximalIdeal (LocalZ p) ↔ ¬IsUnit x) ∧
      IsLocalRing.maximalIdeal (LocalZ p) = Ideal.span {algebraMap ℤ (LocalZ p) p} ∧
      ∀ M : Ideal (LocalZ p), M.IsMaximal → M = IsLocalRing.maximalIdeal (LocalZ p) := by
  refine ⟨fun a b => ?_, fun x => IsLocalRing.mem_maximalIdeal x, ?_,
    fun M hM => IsLocalRing.eq_maximalIdeal hM⟩
  · rw [IsLocalization.AtPrime.isUnit_mk'_iff, Ideal.primeCompl, Submonoid.mem_mk,
      Subsemigroup.mem_mk, Set.mem_compl_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}), Ideal.map_span,
      Set.image_singleton]

end Math3.A4
```
-/

/-!
## A4 Chapter 4: Factorization in Domains

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch04FactorizationDomains.lean) · 27 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 4 of A4 Rings. Associates are `Associated` of Mathlib, an irreducible
element is `Irreducible`, a prime element is `Prime`, a PID is `IsPrincipalIdealRing` with
`IsDomain`, and a UFD is `UniqueFactorizationMonoid`. The book form of each notion is a
predicate here, with a proof that it agrees with Mathlib.

The ring `ℤ[√-5]` is `ℤ√(-5)` and the Gaussian integers `ℤ[i]` are `GaussianInt`, with the
norm `Zsqrtd.norm`.

```text
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Math3.A4.Ch01RingsIdeals

 

namespace Math3.A4

open Polynomial

section Divisibility

variable {R : Type*} [CommRing R]

 
@[book "prop:ufd-divides-ideal"]
theorem dvd_iff_span_le (a b : R) : b ∣ a ↔ Ideal.span {a} ≤ Ideal.span {b} :=
  Ideal.span_singleton_le_span_singleton.symm

 
@[book "def:ufd-associates"]
def AreAssociates (a b : R) : Prop :=
  ∃ u : R, IsUnit u ∧ a = u * b

 
theorem areAssociates_iff (a b : R) : AreAssociates a b ↔ Associated a b := by
  rw [Associated.comm]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu.unit, by rw [mul_comm]; rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, u.isUnit, mul_comm _ _⟩

 
@[book "prop:ufd-associates-ideal"]
theorem associated_tfae [IsDomain R] (a b : R) :
    List.TFAE [Associated a b, a ∣ b ∧ b ∣ a, Ideal.span {a} = Ideal.span {b}] := by
  tfae_have 1 ↔ 2 := dvd_dvd_iff_associated.symm
  tfae_have 1 ↔ 3 := Ideal.span_singleton_eq_span_singleton.symm
  tfae_finish

 

@[book "def:ufd-gcd"]
def IsGcd (d a b : R) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ c : R, c ∣ a → c ∣ b → c ∣ d

 
theorem isGcd_gcd [IsDomain R] [GCDMonoid R] (a b : R) : IsGcd (gcd a b) a b :=
  ⟨gcd_dvd_left a b, gcd_dvd_right a b, fun _ hca hcb => dvd_gcd hca hcb⟩

 

@[book "def:ufd-irreducible"]
def IsIrreducibleElem (p : R) : Prop :=
  p ≠ 0 ∧ ¬IsUnit p ∧ ∀ a b : R, p = a * b → IsUnit a ∨ IsUnit b

 
theorem isIrreducibleElem_iff [IsDomain R] (p : R) : IsIrreducibleElem p ↔ Irreducible p := by
  rw [irreducible_iff]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, fun a b h => h2 a b h⟩
  · intro h
    exact ⟨fun h0 => not_irreducible_zero (h0 ▸ irreducible_iff.mpr h), h.1,
      fun a b hab => h.2 hab⟩

 
@[book "def:ufd-prime"]
def IsPrimeElem (p : R) : Prop :=
  p ≠ 0 ∧ ¬IsUnit p ∧ ∀ a b : R, p ∣ a * b → p ∣ a ∨ p ∣ b

 
theorem isPrimeElem_iff (p : R) : IsPrimeElem p ↔ Prime p :=
  Iff.rfl

 
@[book "prop:ufd-prime-ideal"]
theorem prime_iff_span_isPrime [IsDomain R] {p : R} (hp : p ≠ 0) :
    Prime p ↔ (Ideal.span {p}).IsPrime :=
  (Ideal.span_singleton_prime hp).symm

 
@[book "prop:ufd-prime-irreducible"]
theorem prime_irreducible [IsDomain R] {p : R} (hp : Prime p) : Irreducible p :=
  hp.irreducible

end Divisibility

section SqrtMinusFive

 
theorem norm_ne_two_three (x : ℤ√(-5)) : x.norm ≠ 2 ∧ x.norm ≠ 3 := by
  rw [Zsqrtd.norm_def]
  have h1 : x.im * x.im = 0 ∨ 1 ≤ x.im * x.im := by
    rcases eq_or_ne x.im 0 with h | h
    · left; rw [h, mul_zero]
    · right; nlinarith [mul_self_pos.mpr h]
  rcases h1 with h1 | h1
  · have key : ∀ r : ℤ, r * r ≠ 2 ∧ r * r ≠ 3 := by
      intro r
      rcases le_or_gt r (-2) with h2 | h2
      · constructor <;> intro h <;> nlinarith
      rcases le_or_gt 2 r with h3 | h3
      · constructor <;> intro h <;> nlinarith
      interval_cases r <;> norm_num
    have h' : x.re * x.re - -5 * x.im * x.im = x.re * x.re := by linear_combination 5 * h1
    rw [h']
    exact key x.re
  · constructor <;> intro h <;> nlinarith [mul_self_nonneg x.re]

 
theorem isUnit_iff_norm_one (x : ℤ√(-5)) : IsUnit x ↔ x.norm = 1 :=
  (Zsqrtd.norm_eq_one_iff' (by norm_num) x).symm

 
theorem irreducible_of_norm (x : ℤ√(-5)) (h : x.norm = 4 ∨ x.norm = 9 ∨ x.norm = 6) :
    Irreducible x := by
  rw [irreducible_iff, isUnit_iff_norm_one]
  refine ⟨by omega, fun a b hab => ?_⟩
  rw [isUnit_iff_norm_one, isUnit_iff_norm_one]
  have hn := Zsqrtd.norm_mul a b
  rw [← hab] at hn
  have ha := Zsqrtd.norm_nonneg (by norm_num) a
  have hb := Zsqrtd.norm_nonneg (by norm_num) b
  obtain ⟨ha2, ha3⟩ := norm_ne_two_three a
  obtain ⟨hb2, hb3⟩ := norm_ne_two_three b
  have hle : a.norm ≤ 9 := by
    rcases eq_or_lt_of_le hb with hb0 | hb0
    · rw [← hb0, mul_zero] at hn; omega
    · have hb1 : 1 ≤ b.norm := by omega
      have := mul_le_mul_of_nonneg_left hb1 ha
      rcases h with h | h | h <;> linarith
  have hpos : 1 ≤ a.norm := by
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · rw [← ha0, zero_mul] at hn; omega
    · omega
  interval_cases hx : a.norm <;> omega

 

@[book "prop:ufd-sqrt-minus-five"]
theorem sqrt_minus_five :
    let two : ℤ√(-5) := ⟨2, 0⟩
    let three : ℤ√(-5) := ⟨3, 0⟩
    let u : ℤ√(-5) := ⟨1, 1⟩
    let v : ℤ√(-5) := ⟨1, -1⟩
    (Irreducible two ∧ Irreducible three ∧ Irreducible u ∧ Irreducible v) ∧
      (¬Prime two ∧ ¬Prime three ∧ ¬Prime u ∧ ¬Prime v) ∧
      (two * three = ⟨6, 0⟩ ∧ u * v = ⟨6, 0⟩) ∧
      (¬Associated two u ∧ ¬Associated two v ∧ ¬Associated three u ∧ ¬Associated three v) := by
  intro two three u v
  have n2 : two.norm = 4 := by simp [two, Zsqrtd.norm_def]
  have n3 : three.norm = 9 := by simp [three, Zsqrtd.norm_def]
  have nu : u.norm = 6 := by simp [u, Zsqrtd.norm_def]
  have nv : v.norm = 6 := by simp [v, Zsqrtd.norm_def]
  have e1 : two * three = ⟨6, 0⟩ := by ext <;> simp [two, three]
  have e2 : u * v = ⟨6, 0⟩ := by ext <;> simp [u, v]
  have ndvd : ∀ x y : ℤ√(-5), x ∣ y → x.norm ∣ y.norm := fun x y ⟨c, hc⟩ =>
    ⟨c.norm, by rw [hc, Zsqrtd.norm_mul]⟩
  have nassoc : ∀ x y : ℤ√(-5), Associated x y → x.norm = y.norm := by
    rintro x y ⟨w, rfl⟩
    rw [Zsqrtd.norm_mul, (isUnit_iff_norm_one _).mp w.isUnit, mul_one]
  have np : ∀ p x y : ℤ√(-5), x * y = ⟨6, 0⟩ → ¬p.norm ∣ x.norm → ¬p.norm ∣ y.norm →
      p ∣ ⟨6, 0⟩ → ¬Prime p := by
    intro p x y hxy hx hy h6 hp
    rcases hp.dvd_or_dvd (hxy ▸ h6) with h | h
    · exact hx (ndvd _ _ h)
    · exact hy (ndvd _ _ h)
  have d3 : two ∣ ⟨6, 0⟩ := ⟨three, e1.symm⟩
  have d2 : three ∣ ⟨6, 0⟩ := ⟨two, by rw [← e1, mul_comm]⟩
  have dv : u ∣ ⟨6, 0⟩ := ⟨v, e2.symm⟩
  have du : v ∣ ⟨6, 0⟩ := ⟨u, by rw [← e2, mul_comm]⟩
  refine ⟨⟨irreducible_of_norm _ (by omega), irreducible_of_norm _ (by omega),
    irreducible_of_norm _ (by omega), irreducible_of_norm _ (by omega)⟩,
    ⟨np two u v e2 (by rw [n2, nu]; norm_num) (by rw [n2, nv]; norm_num) d3,
      np three u v e2 (by rw [n3, nu]; norm_num) (by rw [n3, nv]; norm_num) d2,
      np u two three e1 (by rw [nu, n2]; norm_num) (by rw [nu, n3]; norm_num) dv,
      np v two three e1 (by rw [nv, n2]; norm_num) (by rw [nv, n3]; norm_num) du⟩,
    ⟨e1, e2⟩, ?_⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    have := nassoc _ _ h <;> simp_all

end SqrtMinusFive

section Euclidean

variable {R : Type*} [CommRing R]

 

@[book "def:ufd-euclidean"]
def IsEuclideanFn (δ : R → ℕ) : Prop :=
  ∀ a b : R, b ≠ 0 → ∃ q r : R, a = q * b + r ∧ (r = 0 ∨ δ r < δ b)

 

@[book "prop:ufd-gaussian-euclidean"]
theorem gaussian_division (x y : GaussianInt) (hy : y ≠ 0) :
    ∃ q r : GaussianInt, x = q * y + r ∧ 2 * r.norm ≤ y.norm := by
  have hy' : (y : ℂ) ≠ 0 := by
    rwa [Ne, ← GaussianInt.toComplex_zero, GaussianInt.toComplex_inj]
  refine ⟨x / y, x % y, by rw [GaussianInt.mod_def]; ring, ?_⟩
  have hhalf : Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ)) ≤ 1 / 2 := by
    calc Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ))
        _ = Complex.normSq ((x / y : ℂ).re - ((x / y : GaussianInt) : ℂ).re +
            ((x / y : ℂ).im - ((x / y : GaussianInt) : ℂ).im) * Complex.I : ℂ) :=
          congr_arg _ <| by apply Complex.ext <;> simp
        _ ≤ Complex.normSq (1 / 2 + 1 / 2 * Complex.I) := by
          have : |(2⁻¹ : ℝ)| = 2⁻¹ := abs_of_nonneg (by simp)
          exact GaussianInt.normSq_le_normSq_of_re_le_of_im_le
            (by
              rw [GaussianInt.toComplex_re_div]
              simp [Complex.normSq, this]
              simpa using abs_sub_round (x / y : ℂ).re)
            (by
              rw [GaussianInt.toComplex_im_div]
              simp [Complex.normSq, this]
              simpa using abs_sub_round (x / y : ℂ).im)
        _ = 1 / 2 := by simp [Complex.normSq]; norm_num
  have key : ((x % y).norm : ℝ) =
      Complex.normSq (y : ℂ) * Complex.normSq ((x / y : ℂ) - ((x / y : GaussianInt) : ℂ)) := by
    rw [GaussianInt.intCast_real_norm, GaussianInt.mod_def, GaussianInt.toComplex_sub,
      GaussianInt.toComplex_mul, ← Complex.normSq_mul, mul_sub, mul_div_cancel₀ _ hy']
  have hyn : (y.norm : ℝ) = Complex.normSq (y : ℂ) := GaussianInt.intCast_real_norm y
  have h2 : (2 * (x % y).norm : ℝ) ≤ y.norm := by
    rw [key, hyn]
    nlinarith [Complex.normSq_nonneg (y : ℂ)]
  exact_mod_cast h2

 
@[book "prop:ufd-gaussian-euclidean"]
theorem gaussian_isEuclideanFn : IsEuclideanFn (fun z : GaussianInt => z.norm.natAbs) := by
  intro a b hb
  obtain ⟨q, r, h, hr⟩ := gaussian_division a b hb
  refine ⟨q, r, h, ?_⟩
  by_cases hr0 : r = 0
  · exact Or.inl hr0
  · right
    have h1 := GaussianInt.norm_pos.mpr hr0
    have h2 := GaussianInt.norm_pos.mpr hb
    simp only
    omega

 

@[book "prop:ufd-euclid-gcd"]
theorem euclid_gcd {E : Type*} [EuclideanDomain E] [DecidableEq E] (a b : E) :
    IsGcd (EuclideanDomain.gcd a b) a b ∧ ∃ s t : E, s * a + t * b = EuclideanDomain.gcd a b :=
  ⟨⟨EuclideanDomain.gcd_dvd_left a b, EuclideanDomain.gcd_dvd_right a b,
      fun _ hca hcb => EuclideanDomain.dvd_gcd hca hcb⟩,
    EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, by
      rw [EuclideanDomain.gcd_eq_gcd_ab]; ring⟩

 
@[book "def:ufd-pid"]
def IsPID (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ ∀ I : Ideal R, ∃ d : R, I = Ideal.span {d}

 
theorem isPID_iff : IsPID R ↔ IsDomain R ∧ IsPrincipalIdealRing R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨fun I => ?_⟩⟩
    obtain ⟨d, hd⟩ := h2 I
    exact ⟨⟨d, hd⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun I => ?_⟩
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    exact ⟨d, hd⟩

 
@[book "thm:ufd-euclidean-pid"]
theorem euclidean_isPID [IsDomain R] (δ : R → ℕ) (hδ : IsEuclideanFn δ) : IsPID R := by
  refine ⟨inferInstance, fun I => ?_⟩
  by_cases hI : I = ⊥
  · exact ⟨0, by rw [hI]; exact (Ideal.span_singleton_eq_bot.mpr rfl).symm⟩
  have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ δ x = n := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨δ x, x, hx, hx0, rfl⟩
  classical
  obtain ⟨d, hd, hd0, hdn⟩ := Nat.find_spec hex
  refine ⟨d, le_antisymm (fun a ha => ?_) ((Ideal.span_singleton_le_iff_mem I).mpr hd)⟩
  obtain ⟨q, r, hqr, hr⟩ := hδ a d hd0
  rw [Ideal.mem_span_singleton]
  by_cases hr0 : r = 0
  · exact ⟨q, by rw [hqr, hr0, add_zero, mul_comm]⟩
  exfalso
  have hrI : r ∈ I := by
    have : r = a - q * d := by rw [hqr]; ring
    rw [this]
    exact I.sub_mem ha (I.mul_mem_left q hd)
  have := Nat.find_min' hex ⟨r, hrI, hr0, rfl⟩
  have hlt := hr.resolve_left hr0
  omega

 
@[book "prop:ufd-pid-bezout"]
theorem pid_bezout [IsPrincipalIdealRing R] (a b : R) :
    (∃ d : R, Ideal.span {a, b} = Ideal.span {d}) ∧
      ∀ d : R, Ideal.span {a, b} = Ideal.span {d} → IsGcd d a b ∧ ∃ s t : R, d = s * a + t * b := by
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {a, b})).principal
    exact ⟨d, hd⟩
  · have hdm : d ∈ Ideal.span {a, b} := hd ▸ Ideal.mem_span_singleton_self d
    obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hdm
    have ha : a ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    have hb : b ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    refine ⟨⟨Ideal.mem_span_singleton.mp ha, Ideal.mem_span_singleton.mp hb,
      fun c hca hcb => ?_⟩, s, t, hst.symm⟩
    rw [← hst]
    exact dvd_add (dvd_mul_of_dvd_right hca s) (dvd_mul_of_dvd_right hcb t)

 

@[book "prop:ufd-pid-irreducible-maximal"]
theorem pid_irreducible_maximal [IsDomain R] [IsPrincipalIdealRing R] {p : R}
    (hp : Irreducible p) :
    (Ideal.span {p}).IsMaximal ∧ (Ideal.span {p}).IsPrime ∧ Prime p ∧
      IsField (R ⧸ Ideal.span {p}) := by
  have hmax := PrincipalIdealRing.isMaximal_of_irreducible hp
  exact ⟨hmax, hmax.isPrime, (Ideal.span_singleton_prime hp.ne_zero).mp hmax.isPrime,
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax⟩

end Euclidean

 

@[book "cor:ufd-polynomial-field"]
theorem polynomial_field_ideals (F : Type*) [Field F] :
    IsPID F[X] ∧
      (∀ f : F[X], Irreducible f → (Ideal.span {f}).IsPrime ∧ Ideal.span {f} ≠ ⊥) ∧
      ∀ P : Ideal F[X], P ≠ ⊥ → P.IsPrime →
        (∃ f : F[X], Irreducible f ∧ P = Ideal.span {f}) ∧ P.IsMaximal ∧
          ∃! f : F[X], f.Monic ∧ P = Ideal.span {f} := by
  refine ⟨isPID_iff.mpr ⟨inferInstance, inferInstance⟩, fun f hf =>
    ⟨(Ideal.span_singleton_prime hf.ne_zero).2 hf.prime,
      by rw [Ne, Ideal.span_singleton_eq_bot]; exact hf.ne_zero⟩, fun P hP hprime => ?_⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal P).principal
  rw [Ideal.submodule_span_eq] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hP (by rw [hg, Ideal.span_singleton_eq_bot])
  have hgp : Prime g := (Ideal.span_singleton_prime hg0).mp (hg ▸ hprime)
  refine ⟨⟨g, hgp.irreducible, hg⟩, IsPrime.to_maximal_ideal hP, ?_⟩
  refine ⟨g * C g.leadingCoeff⁻¹, ⟨monic_mul_leadingCoeff_inv hg0, ?_⟩, ?_⟩
  · rw [hg, Ideal.span_singleton_mul_right_unit]
    exact isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)))
  · rintro f ⟨hf, hfP⟩
    apply eq_of_monic_of_associated hf (monic_mul_leadingCoeff_inv hg0)
    rw [← Ideal.span_singleton_eq_span_singleton, ← hfP, hg, Ideal.span_singleton_mul_right_unit]
    exact isUnit_C.mpr (IsUnit.mk0 _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)))

section UFD

variable {R : Type*} [CommRing R] [IsDomain R]

 

@[book "def:ufd-ufd"]
def IsUFD (R : Type*) [CommRing R] [IsDomain R] : Prop :=
  (∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : Multiset R, (∀ p ∈ f, Irreducible p) ∧ f.prod = a) ∧
    ∀ f g : Multiset R, (∀ p ∈ f, Irreducible p) → (∀ p ∈ g, Irreducible p) →
      f.prod = g.prod → Multiset.Rel Associated f g

 
theorem isUFD_of_ufm [UniqueFactorizationMonoid R] : IsUFD R := by
  refine ⟨fun a ha hu => ?_, fun f g hf hg h =>
    UniqueFactorizationMonoid.factors_unique hf hg (h ▸ Associated.refl _)⟩
  obtain ⟨f, hf, ⟨u, hfu⟩⟩ := WfDvdMonoid.exists_factors a ha
  induction f using Multiset.induction_on with
  | empty =>
    exfalso
    apply hu
    rw [← hfu, Multiset.prod_zero, one_mul]
    exact u.isUnit
  | cons p f _ =>
    refine ⟨(p * u) ::ₘ f, fun q hq => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hq with rfl | hq
      · exact (irreducible_mul_units u).mpr (hf p (Multiset.mem_cons_self p f))
      · exact hf q (Multiset.mem_cons_of_mem hq)
    · rw [Multiset.prod_cons, ← hfu, Multiset.prod_cons]
      ring

 
@[book "prop:ufd-ufd-irreducible-prime"]
theorem ufd_irreducible_prime [UniqueFactorizationMonoid R] {p : R} (hp : Irreducible p) :
    Prime p :=
  irreducible_iff_prime.mp hp

 

@[book "prop:ufd-prime-criterion"]
theorem ufd_of_irreducible_prime
    (hfac : ∀ a : R, a ≠ 0 → ¬IsUnit a → ∃ f : Multiset R, (∀ p ∈ f, Irreducible p) ∧ f.prod = a)
    (hprime : ∀ p : R, Irreducible p → Prime p) : UniqueFactorizationMonoid R := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro a ha
  by_cases hu : IsUnit a
  · exact ⟨0, by simp, by rw [Multiset.prod_zero]; exact associated_one_iff_isUnit.mpr hu |>.symm⟩
  · obtain ⟨f, hf, hfa⟩ := hfac a ha hu
    exact ⟨f, fun p hp => hprime p (hf p hp), hfa ▸ Associated.refl _⟩

omit [IsDomain R] in
 
@[book "lem:ufd-ascending-principal"]
theorem pid_ascending_chain [IsPrincipalIdealRing R] (I : ℕ →o Ideal R) :
    ∃ n, ∀ m, n ≤ m → I n = I m :=
  monotone_stabilizes_iff_noetherian.mpr inferInstance I

 
@[book "thm:ufd-pid-ufd"]
theorem pid_ufd [IsPrincipalIdealRing R] : UniqueFactorizationMonoid R ∧ IsUFD R :=
  ⟨inferInstance, isUFD_of_ufm⟩

end UFD

section Gaussian

open GaussianInt

 

@[book "prop:ufd-gaussian-mod-p"]
theorem gaussian_mod_p (p : ℕ) [Fact p.Prime] :
    ∃ e : GaussianInt ⧸ Ideal.span {(p : GaussianInt)} ≃+*
        AdjoinRoot (X ^ 2 + 1 : (ZMod p)[X]),
      e (Ideal.Quotient.mk _ ⟨0, 1⟩) = AdjoinRoot.root _ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set f : (ZMod p)[X] := X ^ 2 + 1 with hf
  clear_value f
  have hmon : f.Monic := by
    rw [hf, ← C_1]
    exact monic_X_pow_add_C 1 two_ne_zero
  have hdeg : f.natDegree = 2 := by
    rw [hf, ← C_1]
    exact natDegree_X_pow_add_C
  have hr : AdjoinRoot.root f * AdjoinRoot.root f = ((-1 : ℤ) : AdjoinRoot f) := by
    have h : eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) (X ^ 2 + 1) = 0 := by
      rw [← hf]
      exact AdjoinRoot.eval₂_root f
    simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
    push_cast
    linear_combination h
  let φ : GaussianInt →+* AdjoinRoot f := Zsqrtd.lift ⟨AdjoinRoot.root f, hr⟩
  have hφ : ∀ z : GaussianInt,
      φ z = AdjoinRoot.mk f (C (z.re : ZMod p) + C (z.im : ZMod p) * X) := by
    intro z
    simp [φ, Zsqrtd.lift, AdjoinRoot.mk_X]
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    have hlt : (g %ₘ f).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt g hmon (by
        intro h1; rw [h1, natDegree_one] at hdeg; omega)
      omega
    have hg := eq_X_add_C_of_natDegree_le_one hlt
    have hdiv := modByMonic_add_div g f
    refine ⟨⟨((g %ₘ f).coeff 0).val, ((g %ₘ f).coeff 1).val⟩, ?_⟩
    rw [hφ, AdjoinRoot.mk_eq_mk]
    refine ⟨-(g /ₘ f), ?_⟩
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
    linear_combination hdiv - hg
  have hker : RingHom.ker φ = Ideal.span {(p : GaussianInt)} := by
    ext z
    rw [RingHom.mem_ker, hφ, AdjoinRoot.mk_eq_zero, Ideal.mem_span_singleton,
      ← Int.cast_natCast, Zsqrtd.intCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · intro h
      have hle : (C (z.re : ZMod p) + C (z.im : ZMod p) * X).natDegree < f.natDegree := by
        have : (C (z.re : ZMod p) + C (z.im : ZMod p) * X).natDegree ≤ 1 := by
          compute_degree
        omega
      have h0 := eq_zero_of_dvd_of_natDegree_lt h hle
      have hc0 := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
      have hc1 := congrArg (fun q : (ZMod p)[X] => q.coeff 1) h0
      simp only [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, coeff_X_one,
        coeff_C_of_ne_zero one_ne_zero, mul_zero, mul_one, add_zero, zero_add,
        coeff_zero] at hc0 hc1
      exact ⟨hc0, hc1⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj), ?_⟩
  rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, hφ]
  simp

 
@[book "lem:ufd-minus-one-square"]
theorem neg_one_square_iff (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have h2 : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hodd
  omega

 
theorem gaussian_prime_of_norm_prime (x : GaussianInt) (h : (x.norm.natAbs).Prime) : Prime x := by
  have hirr : Irreducible x := by
    rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [← Zsqrtd.norm_eq_one_iff] at hu
      exact h.one_lt.ne' hu
    · rw [hab, Zsqrtd.norm_mul, Int.natAbs_mul, Nat.prime_mul_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h)
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
  exact irreducible_iff_prime.mp hirr

 

@[book "thm:ufd-gaussian-primes"]
theorem gaussian_primes (p : ℕ) [hp : Fact p.Prime] :
    ((2 : GaussianInt) = -⟨0, 1⟩ * ⟨1, 1⟩ ^ 2 ∧ Prime (⟨1, 1⟩ : GaussianInt)) ∧
      (p % 4 = 3 → Prime (p : GaussianInt)) ∧
      (p % 4 = 1 → ∃ π : GaussianInt, Prime π ∧ (p : GaussianInt) = π * star π ∧
        π.norm = p ∧ ¬Associated π (star π)) := by
  refine ⟨⟨by ext <;> simp [sq], gaussian_prime_of_norm_prime _ (by
    simpa [Zsqrtd.norm_def] using Nat.prime_two)⟩,
    fun h3 => prime_of_nat_prime_of_mod_four_eq_three p h3,
    fun h1 => ?_⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hn : (⟨a, b⟩ : GaussianInt).norm = p := by
    rw [Zsqrtd.norm_def]
    push_cast [← hab]
    ring
  refine ⟨⟨a, b⟩, gaussian_prime_of_norm_prime _ (by rw [hn]; simpa using hp.out), ?_, hn, ?_⟩
  · rw [← Zsqrtd.norm_eq_mul_conj, hn]
    rfl
  · rintro ⟨u, hu⟩
    have hdvd : (⟨a, b⟩ : GaussianInt) ∣ ⟨2 * a, 0⟩ :=
      ⟨1 + u, by rw [mul_add, mul_one, hu]; ext <;> simp; ring⟩
    obtain ⟨c, hc⟩ := hdvd
    have hnorm := congrArg Zsqrtd.norm hc
    rw [Zsqrtd.norm_mul, hn] at hnorm
    have h4 : (p : ℤ) ∣ 4 * ((a : ℤ) * a) := ⟨c.norm, by rw [← hnorm, Zsqrtd.norm_def]; ring⟩
    have h4' : p ∣ 4 * (a * a) := by exact_mod_cast h4
    have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      omega
    rcases (Nat.Prime.dvd_mul hp.out).mp h4' with h | h
    · have := Nat.le_of_dvd (by norm_num) h
      omega
    · rcases (Nat.Prime.dvd_mul hp.out).mp h with h | h <;>
      · rcases Nat.eq_zero_or_pos a with ha | ha
        · subst ha
          have hb : b * b = p := by rw [← hab]; ring
          have := hp.out
          rw [← hb] at this
          rcases Nat.prime_mul_iff.mp this with ⟨-, hb1⟩ | ⟨-, hb1⟩ <;> subst hb1 <;> omega
        · have := Nat.le_of_dvd ha h
          nlinarith

 

@[book "thm:ufd-two-squares"]
theorem two_squares (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  have h2 : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hodd
  have hsq : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have h := Nat.mod_lt x (show 4 > 0 by norm_num)
    rw [Nat.pow_mod]
    interval_cases x % 4 <;> simp
  constructor
  · rintro ⟨a, b, hab⟩
    have := hsq a
    have := hsq b
    omega
  · intro h1
    exact Nat.Prime.sq_add_sq (by omega)

end Gaussian

end Math3.A4
```
-/

/-!
## A4 Chapter 5: Polynomial Rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch05PolynomialRings.lean) · 23 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 5 of A4 Rings. The ring `R[x]` is `Polynomial R`, written `R[X]`,
and `R[x₁, …, xₙ]` is `MvPolynomial (Fin n) R`. The content of a polynomial over a GCD domain
is `Polynomial.content`, and a primitive polynomial is `Polynomial.IsPrimitive`. The field of
fractions of `R` is any field `K` with `IsFractionRing R K`.

```text
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Math3.A4.Ch01RingsIdeals

 

namespace Math3.A4

open Polynomial

section Basic

variable {R : Type*} [CommRing R]

 

@[book "def:pring-polynomial-ring"]
abbrev PolyRing (R : Type*) [CommRing R] : Type _ :=
  R[X]

 
theorem coeff_mul_eq (f g : PolyRing R) (k : ℕ) :
    (f * g).coeff k = ∑ x ∈ Finset.antidiagonal k, f.coeff x.1 * g.coeff x.2 :=
  Polynomial.coeff_mul f g k

 
@[book "prop:pring-degree"]
theorem degree_rules (f g : R[X]) :
    (f + g).natDegree ≤ max f.natDegree g.natDegree ∧
      (f * g).natDegree ≤ f.natDegree + g.natDegree ∧
      (f * g).coeff (f.natDegree + g.natDegree) = f.leadingCoeff * g.leadingCoeff ∧
      (f.leadingCoeff * g.leadingCoeff ≠ 0 →
        (f * g).natDegree = f.natDegree + g.natDegree) :=
  ⟨natDegree_add_le f g, natDegree_mul_le, coeff_mul_degree_add_degree f g,
    natDegree_mul'⟩

 

@[book "prop:pring-degree"]
theorem degree_mul_domain [IsDomain R] {f g : R[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).natDegree = f.natDegree + g.natDegree ∧ IsDomain R[X] :=
  ⟨natDegree_mul hf hg, inferInstance⟩

 
@[book "prop:pring-units"]
theorem poly_units [IsDomain R] (f : R[X]) : IsUnit f ↔ ∃ a : R, IsUnit a ∧ f = C a := by
  rw [Polynomial.isUnit_iff]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

 

@[book "prop:pring-universal"]
theorem poly_universal {S : Type*} [CommRing S] (φ : R →+* S) (s : S) :
    (∃! Φ : R[X] →+* S, (∀ a, Φ (C a) = φ a) ∧ Φ X = s) ∧
      ∀ f : R[X], eval₂RingHom φ s f =
        ∑ i ∈ Finset.range (f.natDegree + 1), φ (f.coeff i) * s ^ i := by
  refine ⟨⟨eval₂RingHom φ s, ⟨fun a => eval₂_C φ s, eval₂_X φ s⟩, ?_⟩, fun f => ?_⟩
  · rintro Ψ ⟨h1, h2⟩
    apply Polynomial.ringHom_ext
    · intro a
      rw [h1, coe_eval₂RingHom, eval₂_C]
    · rw [h2, coe_eval₂RingHom, eval₂_X]
  · rw [coe_eval₂RingHom, eval₂_eq_sum_range]

 

@[book "thm:pring-division"]
theorem poly_division [Nontrivial R] (f g : R[X]) (hg : g.Monic) :
    ∃! qr : R[X] × R[X], f = qr.1 * g + qr.2 ∧ qr.2.degree < g.degree := by
  refine ⟨(f /ₘ g, f %ₘ g), ⟨?_, degree_modByMonic_lt f hg⟩, ?_⟩
  · conv_lhs => rw [← modByMonic_add_div f g]
    ring
  · rintro ⟨q, r⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    obtain ⟨hq, hr⟩ := div_modByMonic_unique (f := f) q r hg ⟨by rw [h1]; ring, h2⟩
    rw [hq, hr]

 

@[book "prop:pring-factor-theorem"]
theorem factor_theorem (f : R[X]) (c : R) :
    (∃ q : R[X], f = (X - C c) * q + C (f.eval c)) ∧ (X - C c ∣ f ↔ f.IsRoot c) ∧
      RingHom.ker (evalRingHom c) = Ideal.span {X - C c} ∧
      Nonempty ((R[X] ⧸ Ideal.span {X - C c}) ≃+* R) := by
  refine ⟨⟨f /ₘ (X - C c), ?_⟩, dvd_iff_isRoot, ker_evalRingHom c,
    ⟨(quotientSpanXSubCAlgEquiv c).toRingEquiv⟩⟩
  conv_lhs => rw [← modByMonic_add_div f (X - C c)]
  rw [modByMonic_X_sub_C_eq_C_eval]
  ring

 

@[book "thm:pring-roots"]
theorem roots_dvd [IsDomain R] {f : R[X]} (hf : f ≠ 0) (s : Finset R)
    (hs : ∀ c ∈ s, f.IsRoot c) :
    (∏ c ∈ s, (X - C c)) ∣ f ∧ s.card ≤ f.natDegree := by
  have hsub : s.val ≤ f.roots :=
    (Multiset.le_iff_subset s.nodup).mpr fun c hc => (mem_roots hf).mpr (hs c hc)
  refine ⟨?_, card_le_degree_of_subset_roots (Multiset.subset_of_le hsub)⟩
  calc (∏ c ∈ s, (X - C c)) = (s.val.map fun c => X - C c).prod := rfl
    _ ∣ (f.roots.map fun a => X - C a).prod :=
      Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)
    _ ∣ f := prod_multiset_X_sub_C_dvd f

end Basic

section Several

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

 

@[book "prop:pring-several-domain"]
theorem several_domain (n : ℕ) :
    IsDomain (MvPolynomial (Fin n) R) ∧
      ∀ p : MvPolynomial (Fin n) R, IsUnit p ↔ ∃ a : R, IsUnit a ∧ p = MvPolynomial.C a := by
  refine ⟨inferInstance, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · obtain ⟨q, hq⟩ := hp.exists_right_inv
    have hp0 : p ≠ 0 := by rintro rfl; simp at hq
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hdeg := totalDegree_mul_of_isDomain hp0 hq0
    rw [hq, totalDegree_one] at hdeg
    have hpC := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
    have hqC := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
    refine ⟨p.coeff 0, isUnit_iff_exists_inv.mpr ⟨q.coeff 0, ?_⟩, hpC⟩
    apply MvPolynomial.C_injective (Fin n) R
    rw [MvPolynomial.C_mul, ← hpC, ← hqC, hq, MvPolynomial.C_1]
  · rintro ⟨a, ha, rfl⟩
    exact ha.map MvPolynomial.C

end Several

section TwoVariables

open MvPolynomial

variable {F : Type*} [Field F]

 
noncomputable abbrev idealXY (F : Type*) [Field F] : Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span {X 0, X 1}

theorem mem_idealXY (p : MvPolynomial (Fin 2) F) :
    p ∈ idealXY F ↔ constantCoeff p = 0 := by
  have hset : ({X 0, X 1} : Set (MvPolynomial (Fin 2) F)) = X '' Set.univ := by
    ext q
    simp [Fin.exists_fin_two, eq_comm]
  rw [idealXY, hset, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  · intro h
    by_contra h0
    obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.mpr h0)
    exact hi rfl
  · intro h m hm
    by_contra hne
    push Not at hne
    have hm0 : m = 0 := Finsupp.ext fun i => hne i (Set.mem_univ i)
    subst hm0
    exact (mem_support_iff.mp hm) h

 
theorem dvd_X_eq (d : MvPolynomial (Fin 2) F) (hd : constantCoeff d = 0) (i : Fin 2)
    (h : d ∣ X i) : ∃ a : F, a ≠ 0 ∧ X i = d * MvPolynomial.C a := by
  obtain ⟨e, he⟩ := h
  have hX : (X i : MvPolynomial (Fin 2) F) ≠ 0 := X_ne_zero i
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact hX he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact hX he
  have hdeg := totalDegree_mul_of_isDomain hd0 he0
  rw [← he, totalDegree_X] at hdeg
  have hdpos : d.totalDegree ≠ 0 := by
    intro h0
    apply hd0
    rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← constantCoeff_eq, hd, MvPolynomial.C_0]
  have heC := totalDegree_eq_zero_iff_eq_C.mp (by omega : e.totalDegree = 0)
  refine ⟨e.coeff 0, fun h0 => he0 (by rw [heC, h0, MvPolynomial.C_0]), by rw [he, ← heC]⟩

 

@[book "prop:pring-not-principal"]
theorem idealXY_spec :
    (∀ p : MvPolynomial (Fin 2) F, p ∈ idealXY F ↔ constantCoeff p = 0) ∧
      (idealXY F).IsMaximal ∧ ¬(idealXY F).IsPrincipal := by
  refine ⟨mem_idealXY, ?_, ?_⟩
  · have hker : idealXY F = RingHom.ker (constantCoeff : MvPolynomial (Fin 2) F →+* F) := by
      ext p
      rw [mem_idealXY, RingHom.mem_ker]
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective _
      fun a => ⟨MvPolynomial.C a, constantCoeff_C (Fin 2) a⟩
  · rintro ⟨d, hd⟩
    have hspan : idealXY F = Ideal.span {d} := hd
    have hdm : d ∈ idealXY F := hspan ▸ Ideal.mem_span_singleton_self d
    have hd0 : constantCoeff d = 0 := (mem_idealXY d).mp hdm
    have hdvd : ∀ i : Fin 2, d ∣ X i := fun i => by
      rw [← Ideal.mem_span_singleton, ← hspan]
      exact Ideal.subset_span (by fin_cases i <;> simp)
    obtain ⟨a, ha, h0⟩ := dvd_X_eq d hd0 0 (hdvd 0)
    obtain ⟨b, hb, h1⟩ := dvd_X_eq d hd0 1 (hdvd 1)
    have hkey : (X 0 : MvPolynomial (Fin 2) F) * MvPolynomial.C b = X 1 * MvPolynomial.C a := by
      rw [h0, h1]
      ring
    have hev := congrArg (MvPolynomial.eval ![(1 : F), 0]) hkey
    exact hb (by simpa using hev)

end TwoVariables

section Content

variable {R : Type*} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]

 
@[book "def:pring-content"]
def cont (f : R[X]) : R :=
  f.content

omit [IsDomain R] in
 

theorem cont_isGcd (f : R[X]) :
    (∀ n, cont f ∣ f.coeff n) ∧ ∀ r : R, (∀ n, r ∣ f.coeff n) → r ∣ cont f := by
  refine ⟨fun n => content_dvd_coeff n, fun r hr => ?_⟩
  rw [cont, dvd_content_iff_C_dvd, C_dvd_iff_dvd_coeff]
  exact hr

 
@[book "def:pring-primitive"]
def IsPrimitivePoly (f : R[X]) : Prop :=
  f ≠ 0 ∧ IsUnit (cont f)

 
theorem isPrimitivePoly_iff (f : R[X]) : IsPrimitivePoly f ↔ f.IsPrimitive := by
  rw [isPrimitive_iff_content_eq_one, IsPrimitivePoly, cont, ← normalize_eq_one,
    normalize_content]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun h0 => ?_, h⟩
    rw [h0, content_zero] at h
    exact zero_ne_one h

 
@[book "prop:pring-content-primitive"]
theorem content_primitive (f : R[X]) (hf : f ≠ 0) :
    (f = C f.content * f.primPart ∧ f.primPart.IsPrimitive) ∧
      ∀ (d : R) (g : R[X]), g.IsPrimitive → f = C d * g →
        ∃ u : Rˣ, d = f.content * u ∧ g = C (↑u⁻¹ : R) * f.primPart := by
  refine ⟨⟨eq_C_content_mul_primPart f, isPrimitive_primPart f⟩, fun d g hg hfd => ?_⟩
  have hassoc : Associated f.content d := by
    have h1 := associated_content_mul (C d) g
    rw [← hfd, content_C, hg.content_eq_one, mul_one] at h1
    exact h1.trans (normalize_associated d)
  obtain ⟨u, hu⟩ := hassoc
  refine ⟨u, hu.symm, ?_⟩
  have hc : f.content ≠ 0 := by rwa [Ne, content_eq_zero_iff]
  have key : f.primPart = C (u : R) * g := by
    apply mul_left_cancel₀ (C_ne_zero.mpr hc)
    rw [← eq_C_content_mul_primPart, ← mul_assoc, ← C_mul, hu]
    exact hfd
  rw [key, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

 
@[book "prop:pring-content-fraction"]
theorem content_fraction_exists (h : K[X]) (hh : h ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ f₁ : R[X], f₁.IsPrimitive ∧ h = C c * f₁.map (algebraMap R K) := by
  obtain ⟨b, hb, hP⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) h
  set P := IsLocalization.integerNormalization (nonZeroDivisors R) h
  have hb0 : algebraMap R K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hP0 : P ≠ 0 := by
    rw [Ne, IsLocalization.integerNormalization_eq_zero_iff le_rfl]
    exact hh
  have hc0 : algebraMap R K P.content ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K), content_eq_zero_iff]
    exact hP0
  refine ⟨(algebraMap R K b)⁻¹ * algebraMap R K P.content,
    mul_ne_zero (inv_ne_zero hb0) hc0, P.primPart, isPrimitive_primPart P, ?_⟩
  have hPm : P.map (algebraMap R K) = C (algebraMap R K b) * h := by
    rw [hP, ← IsScalarTower.algebraMap_smul K b h, smul_eq_C_mul]
  have hsplit : P.map (algebraMap R K) =
      C (algebraMap R K P.content) * P.primPart.map (algebraMap R K) := by
    conv_lhs => rw [eq_C_content_mul_primPart P]
    rw [Polynomial.map_mul, map_C]
  rw [C_mul, mul_assoc, ← hsplit, hPm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hb0, C_1,
    one_mul]

 

@[book "prop:pring-content-fraction"]
theorem content_fraction_unique {c d : K} (hc : c ≠ 0) (hd : d ≠ 0) {f g : R[X]}
    (hf : f.IsPrimitive) (hg : g.IsPrimitive)
    (h : C c * f.map (algebraMap R K) = C d * g.map (algebraMap R K)) :
    ∃ u : Rˣ, d = c * algebraMap R K u ∧ g = C (↑u⁻¹ : R) * f := by
  have h1 : f.map (algebraMap R K) ∣ g.map (algebraMap R K) := by
    refine ⟨C (c / d), mul_left_cancel₀ (C_ne_zero.mpr hd) ?_⟩
    rw [← h, mul_comm (f.map _), ← mul_assoc, ← C_mul,
      show d * (c / d) = c by field_simp]
  have h2 : g.map (algebraMap R K) ∣ f.map (algebraMap R K) := by
    refine ⟨C (d / c), mul_left_cancel₀ (C_ne_zero.mpr hc) ?_⟩
    rw [h, mul_comm (g.map _), ← mul_assoc, ← C_mul,
      show c * (d / c) = d by field_simp]
  obtain ⟨U, hU⟩ := associated_of_dvd_dvd (hf.dvd_of_fraction_map_dvd_fraction_map h1)
    (hg.dvd_of_fraction_map_dvd_fraction_map h2)
  obtain ⟨u, hu, hCu⟩ := Polynomial.isUnit_iff.mp U.isUnit
  rw [← hCu] at hU
  have hfK : f.map (algebraMap R K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective R K)).mpr hf.ne_zero
  refine ⟨hu.unit⁻¹, ?_, ?_⟩
  · rw [← hU, Polynomial.map_mul, map_C, mul_comm (f.map _), ← mul_assoc, ← C_mul] at h
    have hcd := C_injective (mul_right_cancel₀ hfK h)
    rw [hcd, mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]
  · rw [inv_inv, IsUnit.unit_spec, ← hU, mul_comm]

omit [IsDomain R] in
 
@[book "thm:pring-gauss-lemma"]
theorem gauss_lemma {f g : R[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) :
    (f * g).IsPrimitive :=
  hf.mul hg

omit [IsDomain R] in
 
@[book "prop:pring-content-product"]
theorem content_product (f g : R[X]) : Associated (f * g).content (f.content * g.content) :=
  associated_content_mul f g

 
@[book "lem:pring-divides-primitive"]
theorem dvd_of_dvd_fraction {f g : R[X]} (hf : f.IsPrimitive)
    (h : f.map (algebraMap R K) ∣ g.map (algebraMap R K)) : f ∣ g :=
  hf.dvd_of_fraction_map_dvd_fraction_map h

 

@[book "prop:pring-irreducible-over-fraction-field"]
theorem irreducible_over_fraction {f : R[X]} (hf : f.IsPrimitive) :
    (∀ G H : K[X], f.map (algebraMap R K) = G * H →
      ∃ g h : R[X], f = g * h ∧ g.natDegree = G.natDegree ∧ h.natDegree = H.natDegree) ∧
      (Irreducible f ↔ Irreducible (f.map (algebraMap R K))) := by
  refine ⟨fun G H hGH => ?_, hf.irreducible_iff_irreducible_map_fraction_map⟩
  have hinj := IsFractionRing.injective R K
  have hfK : f.map (algebraMap R K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr hf.ne_zero
  have hG : G ≠ 0 := by rintro rfl; rw [zero_mul] at hGH; exact hfK hGH
  have hH : H ≠ 0 := by rintro rfl; rw [mul_zero] at hGH; exact hfK hGH
  obtain ⟨c, hc, g₁, hg₁, rfl⟩ := content_fraction_exists (R := R) G hG
  obtain ⟨d, hd, h₁, hh₁, rfl⟩ := content_fraction_exists (R := R) H hH
  have heq : C 1 * f.map (algebraMap R K) = C (c * d) * (g₁ * h₁).map (algebraMap R K) := by
    rw [C_1, one_mul, hGH, Polynomial.map_mul, C_mul]
    ring
  obtain ⟨u, -, hu⟩ := content_fraction_unique one_ne_zero (mul_ne_zero hc hd) hf
    (hg₁.mul hh₁) heq
  refine ⟨C (u : R) * g₁, h₁, ?_, ?_, ?_⟩
  · rw [mul_assoc, hu, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  · rw [natDegree_C_mul u.ne_zero, natDegree_C_mul hc, natDegree_map_eq_of_injective hinj]
  · rw [natDegree_C_mul hd, natDegree_map_eq_of_injective hinj]

omit [NormalizedGCDMonoid R] in
 

theorem irreducible_C_iff' (a : R) : Irreducible (C a) ↔ Irreducible a := by
  simp only [irreducible_iff, Polynomial.isUnit_C]
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x y hxy => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun f g hfg => ?_⟩⟩
  · have := h2 (show C a = C x * C y by rw [hxy, C_mul])
    simpa only [Polynomial.isUnit_C] using this
  · have ha : a ≠ 0 := by
      rintro rfl
      rcases h2 (show (0 : R) = 0 * 0 by simp) with h | h <;> exact not_isUnit_zero h
    have hf : f ≠ 0 := by rintro rfl; rw [zero_mul, C_eq_zero] at hfg; exact ha hfg
    have hg : g ≠ 0 := by rintro rfl; rw [mul_zero, C_eq_zero] at hfg; exact ha hfg
    have hdeg := congrArg natDegree hfg
    rw [natDegree_C, natDegree_mul hf hg] at hdeg
    rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0),
      eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0), ← C_mul, C_inj] at hfg
    rcases h2 hfg with h | h
    · left
      rw [eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)]
      exact h.map C
    · right
      rw [eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)]
      exact h.map C

variable [UniqueFactorizationMonoid R]

omit [NormalizedGCDMonoid R] in
 

@[book "prop:pring-irreducibles"]
theorem poly_irreducibles (p : R[X]) :
    (Irreducible p ↔ (∃ a : R, Irreducible a ∧ p = C a) ∨
      (p.IsPrimitive ∧ 1 ≤ p.natDegree ∧ Irreducible (p.map (algebraMap R K)))) ∧
      (Irreducible p → Prime p) := by
  refine ⟨⟨fun hp => ?_, ?_⟩, fun hp => irreducible_iff_prime.mp hp⟩
  · by_cases hd : p.natDegree = 0
    · left
      have hpC := eq_C_of_natDegree_eq_zero hd
      refine ⟨p.coeff 0, (irreducible_C_iff' _).mp (hpC ▸ hp), hpC⟩
    · right
      have hprim := hp.isPrimitive hd
      exact ⟨hprim, by omega, hprim.irreducible_iff_irreducible_map_fraction_map.mp hp⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨hprim, -, hirr⟩)
    · exact (irreducible_C_iff' a).mpr ha
    · exact hprim.irreducible_iff_irreducible_map_fraction_map.mpr hirr

end Content

 
@[book "thm:pring-ufd"]
theorem poly_ufd (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] :
    UniqueFactorizationMonoid R[X] :=
  inferInstance

 

@[book "cor:pring-z-ufd"]
theorem mvpoly_ufd (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (F : Type*) [Field F] (n : ℕ) :
    UniqueFactorizationMonoid (MvPolynomial (Fin n) R) ∧
      UniqueFactorizationMonoid (MvPolynomial (Fin n) ℤ) ∧
      UniqueFactorizationMonoid (MvPolynomial (Fin n) F) ∧
      ¬IsPrincipalIdealRing ℤ[X] ∧ ¬IsPrincipalIdealRing (MvPolynomial (Fin 2) F) :=
  ⟨inferInstance, inferInstance, inferInstance,
    fun _ => Int.not_isField Ideal.IsField.of_isPrincipalIdealRing_polynomial,
    fun h => idealXY_spec.2.2 (h.principal _)⟩

section RationalRoots

variable {A K : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [Field K]
  [Algebra A K] [IsFractionRing A K]

open IsFractionRing

 

@[book "cor:pring-rational-roots"]
theorem rational_roots {f : A[X]} {r : K} (hr : aeval r f = 0) :
    num A r ∣ f.coeff 0 ∧ (den A r : A) ∣ f.leadingCoeff ∧
      (f.Monic → ∃ a : A, r = algebraMap A K a) := by
  refine ⟨num_dvd_of_is_root hr, den_dvd_of_is_root hr, fun hm => ?_⟩
  obtain ⟨a, ha⟩ := isInteger_of_is_root_of_monic hm hr
  exact ⟨a, ha.symm⟩

end RationalRoots

end Math3.A4
```
-/

/-!
## A4 Chapter 6: Irreducibility Tests

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch06Irreducibility.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 6 of A4 Rings: the root test in degree 2 and 3, reduction modulo a
prime, the Eisenstein criterion, the shift `x ↦ x + a`, the cyclotomic polynomial `Φ_p`, and the
polynomial `x⁴ + 1`.

The count of irreducible polynomials over `𝔽_p` (the product formula for `x^{p^n} - x`, the sum
`∑ d N_p(d) = p^n` and its bounds), the degree pattern of a factorization modulo `p`, the bound
on the coefficients of a factor, the degrees of the factors of `Φ_n` modulo `q`, and the roots
of `x⁴ + 1` modulo `p` are not stated here.

```text
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Math3.A4.Ch01RingsIdeals

 

namespace Math3.A4

open Polynomial

 
@[book "thm:irrt-degree-three"]
theorem irreducible_iff_no_root {F : Type*} [Field F] (f : F[X])
    (hdeg : f.natDegree = 2 ∨ f.natDegree = 3) :
    Irreducible f ↔ ∀ a : F, ¬f.IsRoot a := by
  have h2 : 2 ≤ f.natDegree := by omega
  have h3 : f.natDegree ≤ 3 := by omega
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h2
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3, Multiset.eq_zero_iff_forall_notMem]
  simp only [mem_roots hf0]

 
@[book "def:irrt-reduction"]
noncomputable abbrev reduceMod (p : ℕ) (f : ℤ[X]) : (ZMod p)[X] :=
  f.map (Int.castRingHom (ZMod p))

 
theorem coeff_reduceMod (p : ℕ) (f : ℤ[X]) (i : ℕ) :
    (reduceMod p f).coeff i = (f.coeff i : ZMod p) := by
  simp [reduceMod]

 

@[book "thm:irrt-mod-p"]
theorem irreducible_of_reduceMod (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hprim : f.IsPrimitive)
    (hdeg : 1 ≤ f.natDegree) (hlead : ¬(p : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (reduceMod p f)) :
    Irreducible f ∧ Irreducible (f.map (algebraMap ℤ ℚ)) := by
  set φ := Int.castRingHom (ZMod p)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hmap : (f.map φ).natDegree = f.natDegree := by
    refine natDegree_map_of_leadingCoeff_ne_zero φ ?_
    rwa [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap0 : f.map φ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hmap
    omega
  have key : ∀ a b : ℤ[X], f = a * b → IsUnit (a.map φ) → IsUnit a := by
    intro a b hab hu
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hf0 hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hf0 hab
    have h1 := natDegree_mul ha0 hb0
    have hm : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    have hma0 : a.map φ ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hmap0 hm
    have hmb0 : b.map φ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      exact hmap0 hm
    have h2 := natDegree_mul hma0 hmb0
    rw [← hm] at h2
    have h3 : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
    have h4 : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
    have h5 := natDegree_eq_zero_of_isUnit hu
    rw [← hab] at h1
    have ha : a.natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero ha
    rw [hC]
    refine isUnit_C.mpr (hprim _ ?_)
    rw [← hC]
    exact Dvd.intro b hab.symm
  have hZ : Irreducible f := by
    refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have hm : reduceMod p f = a.map φ * b.map φ := by
        rw [reduceMod, hab, Polynomial.map_mul]
      rcases hirr.isUnit_or_isUnit hm with h | h
      · exact Or.inl (key a b hab h)
      · exact Or.inr (key b a (by rw [hab, mul_comm]) h)
  exact ⟨hZ, (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ⟩

 

@[book "def:irrt-eisenstein"]
def IsEisenstein (f : ℤ[X]) (p : ℕ) : Prop :=
  1 ≤ f.natDegree ∧ (∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) ∧ ¬(p : ℤ) ∣ f.leadingCoeff ∧
    ¬(p : ℤ) ^ 2 ∣ f.coeff 0

 
theorem isEisenstein_iff (f : ℤ[X]) (p : ℕ) :
    IsEisenstein f p ↔ 1 ≤ f.natDegree ∧ f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨by rwa [Ideal.mem_span_singleton], fun hn => Ideal.mem_span_singleton.mpr
      (h2 _ hn), by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]⟩⟩
  · rintro ⟨h1, hE⟩
    refine ⟨h1, fun i hi => Ideal.mem_span_singleton.mp (hE.mem hi), ?_, ?_⟩
    · rw [← Ideal.mem_span_singleton]
      exact hE.leading
    · rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      exact hE.notMem

 
theorem IsEisenstein.irreducible {f : ℤ[X]} {p : ℕ} (hp : p.Prime) (hf : IsEisenstein f p)
    (hprim : f.IsPrimitive) : Irreducible f := by
  obtain ⟨h1, hE⟩ := (isEisenstein_iff f p).mp hf
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  exact hE.irreducible hprime hprim h1

 

@[book "thm:irrt-eisenstein"]
theorem eisenstein {f : ℤ[X]} {p : ℕ} (hp : p.Prime) (hf : IsEisenstein f p) :
    Irreducible (f.map (algebraMap ℤ ℚ)) ∧ (f.IsPrimitive → Irreducible f) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h1
  set c := f.content
  set g := f.primPart
  have hfg : f = C c * g := eq_C_content_mul_primPart f
  have hc0 : c ≠ 0 := by
    intro h
    exact hf0 (content_eq_zero_iff.mp h)
  have hcoeff : ∀ i, f.coeff i = c * g.coeff i := fun i => by rw [hfg, coeff_C_mul]
  have hdeg : g.natDegree = f.natDegree := by rw [hfg, natDegree_C_mul hc0]
  have hpc : ¬(p : ℤ) ∣ c := fun h => h3 (h.trans (content_dvd_coeff _))
  have hg : IsEisenstein g p := by
    refine ⟨hdeg ▸ h1, fun i hi => ?_, fun h => h3 ?_, fun h => h4 ?_⟩
    · have := h2 i (hdeg ▸ hi)
      rw [hcoeff] at this
      exact (hpZ.dvd_or_dvd this).resolve_left hpc
    · rw [leadingCoeff, ← hdeg, hcoeff]
      exact h.mul_left c
    · rw [hcoeff]
      exact h.mul_left c
  have hgirr : Irreducible g := hg.irreducible hp (isPrimitive_primPart f)
  refine ⟨?_, fun hprim => IsEisenstein.irreducible hp ?_ hprim⟩
  · have hgQ := ((isPrimitive_primPart f).irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp hgirr
    rw [hfg, Polynomial.map_mul, map_C]
    refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mpr hgQ
    exact (map_ne_zero_iff _ (algebraMap ℤ ℚ).injective_int).mpr hc0
  · exact ⟨h1, h2, h3, h4⟩

 
@[book "cor:irrt-x-n-minus-p"]
theorem X_pow_sub_prime_irreducible {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    Irreducible (X ^ n - C (p : ℚ)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdeg : (X ^ n - C (p : ℤ)).natDegree = n := natDegree_X_pow_sub_C _
  have hmon : (X ^ n - C (p : ℤ)).Monic := monic_X_pow_sub_C _ (by omega)
  have hE : IsEisenstein (X ^ n - C (p : ℤ)) p := by
    refine ⟨by omega, fun i hi => ?_, ?_, ?_⟩
    · rw [hdeg] at hi
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp
    · rw [hmon.leadingCoeff]
      exact hpZ.not_dvd_one
    · have hc0 : (X ^ n - C (p : ℤ)).coeff 0 = -(p : ℤ) := by
        simp [coeff_X_pow, show (0 : ℕ) ≠ n by omega]
      rw [hc0, dvd_neg, sq]
      intro h
      have : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hp0).mp (by rwa [mul_one])
      exact hpZ.not_dvd_one this
  have := (eisenstein hp hE).1
  rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_natCast] at this

 
@[book "prop:irrt-shift"]
theorem irreducible_shift {R : Type*} [CommRing R] [IsDomain R] (f : R[X]) (a : R) :
    Irreducible f ↔ Irreducible (f.comp (X + C a)) := by
  have e : algEquivAevalXAddC a f = f.comp (X + C a) := by
    rw [algEquivAevalXAddC_apply, comp_eq_aeval]
  rw [← e]
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC a)).symm

 
@[book "prop:irrt-cyclotomic-prime"]
theorem cyclotomic_prime_irreducible (p : ℕ) [hp : Fact p.Prime] :
    Irreducible (∑ i ∈ Finset.range p, X ^ i : ℚ[X]) := by
  rw [← cyclotomic_prime ℚ p]
  exact cyclotomic.irreducible_rat hp.out.pos

 
@[book "lem:irrt-squarefree"]
theorem dvd_derivative_of_sq_dvd {F : Type*} [Field F] {f g : F[X]} (h : g ^ 2 ∣ f) :
    g ∣ derivative f := by
  obtain ⟨k, rfl⟩ := h
  rw [sq, derivative_mul, derivative_mul]
  exact ⟨derivative g * k + derivative g * k + g * derivative k, by ring⟩

 
@[book "lem:irrt-squares"]
theorem mul_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (ha' : ¬IsSquare a) (hb' : ¬IsSquare b) : IsSquare (a * b) := by
  rw [ZMod.euler_criterion p ha] at ha'
  rw [ZMod.euler_criterion p hb] at hb'
  rw [ZMod.euler_criterion p (mul_ne_zero ha hb), mul_pow,
    (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left ha',
    (ZMod.pow_div_two_eq_neg_one_or_one p hb).resolve_left hb']
  norm_num

 
@[book "prop:irrt-x4-plus-1"]
theorem X_pow_four_add_one :
    Irreducible (X ^ 4 + 1 : ℚ[X]) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬Irreducible (X ^ 4 + 1 : (ZMod p)[X]) := by
  refine ⟨?_, fun p _ => ?_⟩
  · have h8 : cyclotomic 8 ℚ = X ^ 4 + 1 := by
      rw [show (8 : ℕ) = 2 ^ (2 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [← h8]
    exact cyclotomic.irreducible_rat (by norm_num)
  have key : ∀ g h : (ZMod p)[X], g.Monic → h.Monic → g.natDegree = 2 → h.natDegree = 2 →
      X ^ 4 + 1 = g * h → ¬Irreducible (X ^ 4 + 1 : (ZMod p)[X]) := by
    intro g h hg hh dg dh e hirr
    rcases hirr.isUnit_or_isUnit e with hu | hu
    · rw [hg.isUnit_iff] at hu
      rw [hu, natDegree_one] at dg
      omega
    · rw [hh.isUnit_iff] at hu
      rw [hu, natDegree_one] at dh
      omega
  have hsq : IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) := by
    by_cases hp2 : p = 2
    · left
      subst hp2
      exact ⟨1, rfl⟩
    by_contra hcon
    push Not at hcon
    have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd two_pos h'
      have := (Fact.out : p.Prime).two_le
      omega
    apply hcon.2.2
    have := mul_isSquare_of_not_isSquare h1 h2 hcon.1 hcon.2.1
    rwa [neg_one_mul] at this
  rcases hsq with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · have hC : C s * C s = -1 := by
      rw [← C_mul, ← hs]
      simp
    exact key (X ^ 2 + C s) (X ^ 2 - C s) (by monicity!) (by monicity!) (by compute_degree!)
      (by compute_degree!) (by linear_combination hC)
  · have hC : C s * C s = 2 := by
      rw [← C_mul, ← hs]
      exact map_ofNat C 2
    exact key (X ^ 2 + C s * X + 1) (X ^ 2 - C s * X + 1) (by monicity!) (by monicity!)
      (by compute_degree!) (by compute_degree!) (by linear_combination X ^ 2 * hC)
  · have hC : C s * C s = -2 := by
      rw [← C_mul, ← hs, map_neg]
      exact congrArg Neg.neg (map_ofNat C 2)
    exact key (X ^ 2 + C s * X - 1) (X ^ 2 - C s * X - 1) (by monicity!) (by monicity!)
      (by compute_degree!) (by compute_degree!) (by linear_combination X ^ 2 * hC)

end Math3.A4
```
-/

/-!
## A4 Chapter 7: The Chinese Remainder Theorem for Rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch07ChineseRemainderRings.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 7 of A4 Rings. Coprime ideals are `I ⊔ J = ⊤`, which is
`IsCoprime I J` of Mathlib. The theorem itself is `Ideal.quotientInfRingEquivPiQuotient`, and the
version for integers is `ZMod.prodEquivPi`. Lagrange interpolation is `Lagrange.interpolate`.

```text
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Math3.A4.Ch01RingsIdeals

 

namespace Math3.A4

open Function

section Coprime

variable {R : Type*} [CommRing R]

 
@[book "def:rcrt-coprime"]
def AreCoprimeIdeals (I J : Ideal R) : Prop :=
  I ⊔ J = ⊤

 
@[book "def:rcrt-coprime"]
def PairwiseCoprimeIdeals {ι : Type*} (I : ι → Ideal R) : Prop :=
  Pairwise fun i j => AreCoprimeIdeals (I i) (I j)

 
theorem areCoprimeIdeals_iff (I J : Ideal R) : AreCoprimeIdeals I J ↔ IsCoprime I J :=
  Ideal.isCoprime_iff_sup_eq.symm

 

@[book "lem:rcrt-coprime-product"]
theorem coprime_product {ι : Type*} :
    (∀ M M' : Ideal R, M.IsMaximal → M'.IsMaximal → M ≠ M' → AreCoprimeIdeals M M') ∧
      (∀ (I : Ideal R) (s : Finset ι) (J : ι → Ideal R),
        (∀ i ∈ s, AreCoprimeIdeals I (J i)) →
          AreCoprimeIdeals I (∏ i ∈ s, J i) ∧ AreCoprimeIdeals I (⨅ i ∈ s, J i)) ∧
      (∀ (I J : Ideal R) (m n : ℕ), AreCoprimeIdeals I J → AreCoprimeIdeals (I ^ m) (J ^ n)) := by
  refine ⟨fun M M' hM hM' hne => hM.coprime_of_ne hM' hne, fun I s J h => ⟨?_, ?_⟩,
    fun I J m n h => ?_⟩
  · rw [areCoprimeIdeals_iff]
    exact IsCoprime.prod_right fun i hi => (areCoprimeIdeals_iff _ _).mp (h i hi)
  · exact Ideal.sup_iInf_eq_top h
  · rw [areCoprimeIdeals_iff] at h ⊢
    exact h.pow

 

@[book "prop:rcrt-product-inter"]
theorem product_inter {ι : Type*} :
    (∀ I J : Ideal R, AreCoprimeIdeals I J → I * J = I ⊓ J) ∧
      ∀ (s : Finset ι) (I : ι → Ideal R), (s : Set ι).Pairwise (fun i j => AreCoprimeIdeals (I i)
        (I j)) → ∏ i ∈ s, I i = ⨅ i ∈ s, I i := by
  refine ⟨fun I J h => Ideal.mul_eq_inf_of_isCoprime ((areCoprimeIdeals_iff _ _).mp h),
    fun s I h => ?_⟩
  exact Ideal.prod_eq_iInf_of_pairwise_isCoprime fun i hi j hj hij =>
    (areCoprimeIdeals_iff _ _).mp (h hi hj hij)

 

@[book "thm:rcrt-crt"]
theorem crt {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hI : PairwiseCoprimeIdeals I) :
    Function.Surjective (fun x : R => fun i => Ideal.Quotient.mk (I i) x) ∧
      ∏ i, I i = ⨅ i, I i ∧ ∃ e : (R ⧸ ∏ i, I i) ≃+* ∀ i, R ⧸ I i,
        ∀ x : R, e (Ideal.Quotient.mk _ x) = fun i => Ideal.Quotient.mk (I i) x := by
  have hcop : Pairwise (IsCoprime on I) := fun i j h => (areCoprimeIdeals_iff _ _).mp (hI h)
  have hprod : ∏ i, I i = ⨅ i, I i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
      fun i _ j _ h => hcop h
  refine ⟨fun y => ?_, hprod,
    ⟨(Ideal.quotEquivOfEq hprod).trans (Ideal.quotientInfRingEquivPiQuotient I hcop),
      fun x => rfl⟩⟩
  obtain ⟨q, hq⟩ := Ideal.quotientInfToPiQuotient_surj hcop y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact ⟨x, funext fun i => by rw [← hq, Ideal.quotientInfToPiQuotient_mk']⟩

end Coprime

 

@[book "cor:rcrt-f1"]
theorem crt_int {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (Nat.Coprime on m)) :
    (∃ e : ZMod (∏ i, m i) ≃+* ∀ i, ZMod (m i), ∀ x : ℤ, e x = fun i => (x : ZMod (m i))) ∧
      (∀ a : ι → ℤ, ∃ x : ℤ, ∀ i, x ≡ a i [ZMOD m i]) ∧
      ∀ x y : ℤ, (∀ i, x ≡ y [ZMOD m i]) → ((∏ i, m i : ℕ) : ℤ) ∣ y - x := by
  have : NeZero (∏ i, m i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'⟩
  set e := ZMod.prodEquivPi m hcop
  have he : ∀ x : ℤ, e (x : ZMod (∏ i, m i)) = fun i => (x : ZMod (m i)) := by
    intro x
    funext i
    rw [ZMod.prodEquivPi_apply, map_intCast]
  refine ⟨⟨e, he⟩, fun a => ?_, fun x y h => ?_⟩
  · set z := e.symm (fun i => (a i : ZMod (m i)))
    refine ⟨(z.cast : ℤ), fun i => ?_⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    have h1 := congrFun (he (z.cast : ℤ)) i
    rw [ZMod.intCast_zmod_cast, RingEquiv.apply_symm_apply] at h1
    exact h1.symm
  · have hxy : e (x : ZMod (∏ i, m i)) = e (y : ZMod (∏ i, m i)) := by
      rw [he, he]
      funext i
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i)
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp (e.injective hxy)).dvd

section Product

 
@[book "def:rcrt-product-ring"]
abbrev ProdRing {ι : Type*} (R : ι → Type*) [∀ i, CommRing (R i)] : Type _ :=
  ∀ i, R i

variable {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)]

 
theorem prodRing_ops (x y : ProdRing R) (i : ι) :
    (x + y) i = x i + y i ∧ (x * y) i = x i * y i ∧ (0 : ProdRing R) i = 0 ∧
      (1 : ProdRing R) i = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

 

@[book "prop:rcrt-units-product"]
theorem units_product [Finite ι] :
    (∀ x : ProdRing R, IsUnit x ↔ ∀ i, IsUnit (x i)) ∧
      Nonempty ((ProdRing R)ˣ ≃* ∀ i, (R i)ˣ) ∧
      (∀ I : Ideal (ProdRing R), ∃ J : ∀ i, Ideal (R i), ∀ x, x ∈ I ↔ ∀ i, x i ∈ J i) ∧
      ∀ x : ProdRing R, IsIdempotentElem x ↔ ∀ i, IsIdempotentElem (x i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun x => Pi.isUnit_iff, ⟨MulEquiv.piUnits⟩, fun I => ?_, fun x => ?_⟩
  · refine ⟨fun i => I.map (Pi.evalRingHom R i),
      fun x => ⟨fun hx i => Ideal.mem_map_of_mem _ hx, fun h => ?_⟩⟩
    have hs : ∀ i, Pi.single i (x i) ∈ I := by
      intro i
      have hsurj : Function.Surjective (Pi.evalRingHom R i) :=
        fun r => ⟨Pi.single i r, Pi.single_eq_same i r⟩
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp (h i)
      have hxy : Pi.single i (x i) = Pi.single i 1 * y := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [← hyx]
        · simp [hj]
      rw [hxy]
      exact I.mul_mem_left _ hy
    rw [← Finset.univ_sum_single x]
    exact I.sum_mem fun i _ => hs i
  · simp only [IsIdempotentElem, funext_iff, Pi.mul_apply]

end Product

section Idempotent

universe u

variable {R : Type u} [CommRing R]

 
theorem eq_one_of_isUnit_idem {u : R} (hu : IsUnit u) (h : IsIdempotentElem u) : u = 1 :=
  hu.mul_left_cancel (by rw [h.eq, mul_one])

 

@[book "prop:rcrt-idempotent-split"]
theorem idempotent_split {e : R} (he : IsIdempotentElem e) :
    (IsIdempotentElem (1 - e) ∧ e * (1 - e) = 0) ∧
      Nonempty (R ≃+* (R ⧸ Ideal.span {1 - e}) × (R ⧸ Ideal.span {e})) ∧
      (e ≠ 0 → e ≠ 1 →
        Nontrivial (R ⧸ Ideal.span {1 - e}) ∧ Nontrivial (R ⧸ Ideal.span {e})) := by
  have h0 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have hcop : IsCoprime (Ideal.span {1 - e}) (Ideal.span {e}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have := Submodule.add_mem_sup (Ideal.mem_span_singleton_self (1 - e))
      (Ideal.mem_span_singleton_self e)
    rwa [sub_add_cancel] at this
  have hinf : Ideal.span {1 - e} ⊓ Ideal.span {e} = (⊥ : Ideal R) := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hcop,
      Ideal.span_singleton_mul_span_singleton, mul_comm, h0, Ideal.span_singleton_eq_bot]
  refine ⟨⟨he.one_sub, h0⟩, ⟨(RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq hinf.symm).trans (Ideal.quotientInfEquivQuotientProd _ _ hcop))⟩,
    fun hne0 hne1 => ⟨?_, ?_⟩⟩
  · rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    intro hu
    apply hne0
    have := eq_one_of_isUnit_idem hu he.one_sub
    rw [sub_eq_self] at this
    exact this
  · rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
    exact fun hu => hne1 (eq_one_of_isUnit_idem hu he)

 

@[book "prop:rcrt-idempotent-split"]
theorem product_iff_idempotent :
    (∃ A B : Type u, ∃ (_ : CommRing A) (_ : CommRing B), Nontrivial A ∧ Nontrivial B ∧
      Nonempty (R ≃+* A × B)) ↔ ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  constructor
  · rintro ⟨A, B, _, _, _, _, ⟨φ⟩⟩
    refine ⟨φ.symm (1, 0), ?_, ?_, ?_⟩
    · change φ.symm (1, 0) * φ.symm (1, 0) = φ.symm (1, 0)
      rw [← map_mul]
      simp
    · intro h
      have := congrArg φ h
      simp only [RingEquiv.apply_symm_apply, map_zero, Prod.mk_eq_zero] at this
      exact one_ne_zero this.1
    · intro h
      have := congrArg φ h
      simp only [RingEquiv.apply_symm_apply, map_one, Prod.mk_eq_one] at this
      exact zero_ne_one this.2
  · rintro ⟨e, he, h0, h1⟩
    obtain ⟨-, ⟨φ⟩, hnt⟩ := idempotent_split he
    obtain ⟨hA, hB⟩ := hnt h0 h1
    exact ⟨_, _, inferInstance, inferInstance, hA, hB, ⟨φ⟩⟩

end Idempotent

 

@[book "thm:rcrt-interpolation"]
theorem interpolation {F : Type*} [Field F] (n : ℕ) (a : Fin (n + 1) → F)
    (ha : Function.Injective a) (b : Fin (n + 1) → F) :
    (∃! f : Polynomial F, f.degree < (n + 1 : ℕ) ∧ ∀ i, f.eval (a i) = b i) ∧
      Lagrange.interpolate Finset.univ a b =
        ∑ i, Polynomial.C (b i) * ∏ j ∈ Finset.univ.erase i,
          Polynomial.C (a i - a j)⁻¹ * (Polynomial.X - Polynomial.C (a j)) := by
  have hinj : Set.InjOn a (Finset.univ : Finset (Fin (n + 1))) := ha.injOn
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  refine ⟨⟨Lagrange.interpolate Finset.univ a b, ⟨?_, fun i => ?_⟩, ?_⟩, ?_⟩
  · have := (Lagrange.degree_interpolate_lt b hinj :
      (Lagrange.interpolate Finset.univ a b).degree < _)
    rwa [hcard] at this
  · exact Lagrange.eval_interpolate_at_node b hinj (Finset.mem_univ i)
  · rintro f ⟨hf, hev⟩
    exact Lagrange.eq_interpolate_of_eval_eq b hinj (by rwa [hcard]) fun i _ => hev i
  · rw [Lagrange.interpolate_apply]
    rfl

end Math3.A4
```
-/

/-!
## A4 Chapter 8: Modules and Homomorphisms

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch08Modules.lean) · 38 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 8 of A4 Rings. A module is `Module R M` of Mathlib over an abelian group,
a homomorphism is `M →ₗ[R] N`, a submodule is `Submodule R M` and the quotient is `M ⧸ N`. A free
module is `Module.Free R M`, and the splitting lemma is `Function.Exact.split_tfae`.

The statements `prop:modh-hom-cyclic`, `prop:modh-operator-presentation` and
`prop:modh-quotient-order` are not stated here.

```text
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Math3.A4.Ch01RingsIdeals

 

namespace Math3.A4

open Function Matrix

section Basic

variable (R : Type*) [CommRing R]

 
@[book "def:modh-module"]
abbrev RModule (M : Type*) [AddCommGroup M] : Type _ :=
  Module R M

variable {R} {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

 
theorem module_axioms (r s : R) (m n : M) :
    r • (m + n) = r • m + r • n ∧ (r + s) • m = r • m + s • m ∧ (r * s) • m = r • s • m ∧
      (1 : R) • m = m :=
  ⟨smul_add r m n, add_smul r s m, mul_smul r s m, one_smul R m⟩

 
@[book "prop:modh-signs"]
theorem signs (r : R) (m : M) :
    (0 : R) • m = 0 ∧ r • (0 : M) = 0 ∧ (-r) • m = -(r • m) ∧ (-1 : R) • m = -m :=
  ⟨zero_smul R m, smul_zero r, neg_smul r m, neg_one_smul R m⟩

 
@[book "prop:modh-abelian-z"]
theorem abelian_z (A : Type*) [AddCommGroup A] : Nonempty (Unique (Module ℤ A)) :=
  ⟨AddCommGroup.uniqueIntModule⟩

variable (R) in
 
@[book "def:modh-homomorphism"]
abbrev ModuleHom (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Type _ :=
  M →ₗ[R] N

variable (R) in
 
@[book "def:modh-homomorphism"]
abbrev ModuleIso (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Type _ :=
  M ≃ₗ[R] N

variable (R) in
 
@[book "def:modh-submodule"]
abbrev RSubmodule (M : Type*) [AddCommGroup M] [Module R M] : Type _ :=
  Submodule R M

 

@[book "prop:modh-submodule-test"]
theorem submodule_test (S : Set M) :
    (∃ T : Submodule R M, (T : Set M) = S) ↔
      S.Nonempty ∧ ∀ (r : R), ∀ n ∈ S, ∀ n' ∈ S, r • n + n' ∈ S := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨⟨0, T.zero_mem⟩, fun r n hn n' hn' => T.add_mem (T.smul_mem r hn) hn'⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    have h0 : (0 : M) ∈ S := by simpa using h (-1) x hx x hx
    refine ⟨{ carrier := S
              add_mem' := fun {a b} ha hb => by simpa using h 1 a ha b hb
              zero_mem' := h0
              smul_mem' := fun r a ha => by simpa using h r a ha 0 h0 }, rfl⟩

 

@[book "prop:modh-kernel-image"]
theorem kernel_image (φ : M →ₗ[R] N) :
    (∀ m, m ∈ LinearMap.ker φ ↔ φ m = 0) ∧ (∀ n, n ∈ LinearMap.range φ ↔ ∃ m, φ m = n) ∧
      (Injective φ ↔ LinearMap.ker φ = ⊥) :=
  ⟨fun _ => LinearMap.mem_ker, fun _ => LinearMap.mem_range, LinearMap.ker_eq_bot.symm⟩

variable (R) in
 
@[book "def:modh-cyclic"]
def IsCyclicModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ m : M, (⊤ : Submodule R M) = Submodule.span R {m}

 
@[book "def:modh-quotient"]
abbrev QuotientModule (T : Submodule R M) : Type _ :=
  M ⧸ T

 

theorem quotient_smul (T : Submodule R M) (r : R) (m : M) :
    (Submodule.Quotient.mk (r • m) : M ⧸ T) = r • Submodule.Quotient.mk m ∧
      T.mkQ m = Submodule.Quotient.mk m := by
  rw [Submodule.Quotient.mk_smul]
  exact ⟨rfl, rfl⟩

 

@[book "thm:modh-isomorphism-theorems"]
theorem isomorphism_theorems (φ : M →ₗ[R] N) (A B T L : Submodule R M) (hTL : T ≤ L) :
    (∀ m, (φ.quotKerEquivRange (Submodule.Quotient.mk m) : N) = φ m) ∧
      Nonempty ((↥(A ⊔ B) ⧸ B.comap (A ⊔ B).subtype) ≃ₗ[R] ↥A ⧸ B.comap A.subtype) ∧
      Nonempty (((M ⧸ T) ⧸ L.map T.mkQ) ≃ₗ[R] M ⧸ L) ∧
      ∃ e : Submodule R (M ⧸ T) ≃o Set.Ici T,
        (∀ L' : Submodule R (M ⧸ T), (e L' : Submodule R M) = L'.comap T.mkQ) ∧
          ∀ L' : Set.Ici T, e.symm L' = (L' : Submodule R M).map T.mkQ := by
  refine ⟨fun m => by rw [LinearMap.quotKerEquivRange_apply_mk], ?_,
    ⟨Submodule.quotientQuotientEquivQuotient T L hTL⟩,
    ⟨Submodule.comapMkQRelIso T, fun _ => rfl, fun _ => rfl⟩⟩
  have e := (LinearMap.quotientInfEquivSupQuotient A B).symm
  rw [Submodule.comap_subtype_self, top_inf_eq] at e
  exact ⟨e⟩

 
@[book "prop:modh-hom-module"]
theorem hom_module :
    Nonempty (Module R (M →ₗ[R] N)) ∧ (∀ (φ ψ : M →ₗ[R] N) m, (φ + ψ) m = φ m + ψ m) ∧
      ∀ (r : R) (φ : M →ₗ[R] N) m, (r • φ) m = r • φ m :=
  ⟨⟨inferInstance⟩, fun φ ψ m => LinearMap.add_apply φ ψ m,
    fun r φ m => LinearMap.smul_apply r φ m⟩

 
@[book "prop:modh-hom-from-r"]
theorem hom_from_r : ∃ e : (R →ₗ[R] M) ≃ₗ[R] M, ∀ φ, e φ = φ 1 :=
  ⟨LinearMap.ringLmapEquivSelf R R M, fun _ => rfl⟩

variable (R) in
 

@[book "def:modh-direct-sum"]
abbrev DirectSumModules {k : ℕ} (M : Fin k → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] : Type _ :=
  ∀ i, M i

 
theorem directSum_apply {k : ℕ} (M : Fin k → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (x y : DirectSumModules R M) (r : R) (i : Fin k) :
    (x + y) i = x i + y i ∧ (r • x) i = r • x i :=
  ⟨rfl, rfl⟩

 

@[book "prop:modh-internal"]
theorem internal (S K : Submodule R M) (h1 : S ⊔ K = ⊤) (h2 : S ⊓ K = ⊥) :
    (∃ e : (S × K) ≃ₗ[R] M, ∀ n k, e (n, k) = (n : M) + k) ∧
      ∀ m : M, ∃ n : S, ∃ k : K, (n : M) + k = m ∧
        ∀ (n' : S) (k' : K), (n' : M) + k' = m → n' = n ∧ k' = k := by
  have hc : IsCompl S K := ⟨disjoint_iff.mpr h2, codisjoint_iff.mpr h1⟩
  exact ⟨⟨Submodule.prodEquivOfIsCompl S K hc,
    fun n k => Submodule.coe_prodEquivOfIsCompl' S K hc (n, k)⟩,
    Submodule.existsUnique_add_of_isCompl hc⟩

 

@[book "prop:modh-summand"]
theorem summand (S : Submodule R M) :
    ((∃ K : Submodule R M, IsCompl S K) ↔ ∃ p : M →ₗ[R] S, ∀ n : S, p n = n) ∧
      ∀ p : M →ₗ[R] S, (∀ n : S, p n = n) → IsCompl S (LinearMap.ker p) := by
  refine ⟨⟨fun ⟨K, h⟩ => ⟨Submodule.projectionOnto S K h,
    fun n => Submodule.projectionOnto_apply_left h n⟩,
    fun ⟨p, hp⟩ => ⟨LinearMap.ker p, LinearMap.isCompl_of_proj hp⟩⟩,
    fun p hp => LinearMap.isCompl_of_proj hp⟩

variable (R) in
 
@[book "def:modh-free"]
def IsFreeModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Set M, Nonempty (Module.Basis S R M)

 
theorem isFreeModule_iff : IsFreeModule R M ↔ Module.Free R M :=
  (Module.free_iff_set R M).symm

 

@[book "thm:modh-free-universal"]
theorem free_universal {ι : Type*} (b : Module.Basis ι R M) (n : ι → N) :
    ∃! φ : M →ₗ[R] N, ∀ i, φ (b i) = n i :=
  ⟨b.constr R n, fun i => b.constr_basis R n i,
    fun ψ hψ => b.ext fun i => by rw [hψ, b.constr_basis]⟩

 

@[book "prop:modh-quotient-of-free"]
theorem quotient_of_free {ι F : Type*} [AddCommGroup F] [Module R F] (b : Module.Basis ι R F)
    (m : ι → M) (hm : Submodule.span R (Set.range m) = ⊤) :
    Surjective (b.constr R m) ∧ Nonempty ((F ⧸ LinearMap.ker (b.constr R m)) ≃ₗ[R] M) := by
  have hs : Surjective (b.constr R m) := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range, hm]
  exact ⟨hs, ⟨(b.constr R m).quotKerEquivOfSurjective hs⟩⟩

 
@[book "prop:modh-quotient-of-free"]
theorem quotient_of_fin (n : ℕ) (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤) :
    ∃ K : Submodule R (Fin n → R), Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] M) :=
  ⟨_, (quotient_of_free (Pi.basisFun R (Fin n)) m hm).2⟩

 

@[book "prop:modh-free-matrices"]
theorem free_matrices (n m : ℕ) :
    (∃ e : Matrix (Fin n) (Fin m) R ≃ₗ[R] ((Fin m → R) →ₗ[R] (Fin n → R)),
        ∀ A v, e A v = A *ᵥ v) ∧
      (∀ (l : ℕ) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin l) R) v,
        A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v) ∧
      ∀ A : Matrix (Fin n) (Fin n) R, Bijective A.mulVec ↔ IsUnit A.det := by
  refine ⟨⟨Matrix.toLin', fun A v => Matrix.toLin'_apply A v⟩,
    fun _ A B v => Matrix.mulVec_mulVec v A B, fun A => ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  refine ⟨fun h => h.2, fun h => ⟨fun v w hvw => ?_, h⟩⟩
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp h)
  have := congrArg (A⁻¹ *ᵥ ·) hvw
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using this

end Basic

section Rank

variable {R : Type*} [CommRing R] [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]

 

@[book "thm:modh-rank"]
theorem rank_unique (m n : ℕ) :
    ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n := by
  intro e
  have := e.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

 
@[book "thm:modh-rank"]
theorem basis_card_eq {m n : ℕ} (b : Module.Basis (Fin m) R M) (b' : Module.Basis (Fin n) R M) :
    m = n := by
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis b'
  simp only [Fintype.card_fin] at h1 h2
  omega

variable (R M) in
 
@[book "def:modh-rank"]
noncomputable def freeRank : ℕ :=
  Module.finrank R M

 
theorem freeRank_eq {n : ℕ} (b : Module.Basis (Fin n) R M) : freeRank R M = n := by
  rw [freeRank, Module.finrank_eq_card_basis b, Fintype.card_fin]

end Rank

 
@[book "prop:modh-q-not-free"]
theorem q_not_free : ¬ Module.Free ℤ ℚ := by
  intro h
  obtain ⟨S, ⟨b⟩⟩ := (Module.free_iff_set ℤ ℚ).mp h
  obtain ⟨i⟩ := b.index_nonempty
  have h2 : b i = (2 : ℤ) • (b i / 2) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have := congrArg (fun x => b.repr x i) h2
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at this
  omega

section Split

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

 
@[book "def:modh-split"]
def Splits (_f : N →ₗ[R] M) (g : M →ₗ[R] P) : Prop :=
  ∃ s : P →ₗ[R] M, g ∘ₗ s = LinearMap.id

 

@[book "thm:modh-split"]
theorem split_tfae (f : N →ₗ[R] M) (g : M →ₗ[R] P) (h : Function.Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    List.TFAE [∃ s : P →ₗ[R] M, g ∘ₗ s = LinearMap.id,
      ∃ r : M →ₗ[R] N, r ∘ₗ f = LinearMap.id,
      ∃ e : (N × P) ≃ₗ[R] M, ∀ n p, e (n, 0) = f n ∧ g (e (n, p)) = p] := by
  have h3 : (∃ e : (N × P) ≃ₗ[R] M, ∀ n p, e (n, 0) = f n ∧ g (e (n, p)) = p) ↔
      ∃ e : M ≃ₗ[R] N × P, f = e.symm ∘ₗ LinearMap.inl R N P ∧
        g = LinearMap.snd R N P ∘ₗ e := by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.symm, ?_, ?_⟩
      · ext n
        simp [(he n 0).1]
      · ext m
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
          LinearEquiv.coe_coe]
        conv_lhs => rw [← e.apply_symm_apply m]
        exact (he _ _).2
    · rintro ⟨e, h1, h2⟩
      refine ⟨e.symm, fun n p => ⟨?_, ?_⟩⟩
      · rw [h1]
        simp
      · rw [h2]
        simp
  rw [h3]
  exact h.split_tfae hf hg

 

@[book "prop:modh-free-splits"]
theorem free_splits [Module.Free R P] (f : N →ₗ[R] M) (g : M →ₗ[R] P) (h : Function.Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    Splits f g ∧ Nonempty (M ≃ₗ[R] N × P) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have key := (h.split_tfae hf hg).out 1 3
  obtain ⟨e, -⟩ := key.mp ⟨s, hs⟩
  exact ⟨⟨s, hs⟩, ⟨e⟩⟩

end Split

section Cyclic

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

 
@[book "prop:modh-cyclic"]
theorem cyclic (m : M) :
    (∃ I : Ideal R, (∀ r, r ∈ I ↔ r • m = 0) ∧
      Nonempty (Submodule.span R {m} ≃ₗ[R] R ⧸ I)) ∧
      (IsCyclicModule R M → ∃ I : Ideal R, Nonempty (M ≃ₗ[R] R ⧸ I) ∧
        ∀ r, r ∈ I ↔ ∀ x : M, r • x = 0) := by
  refine ⟨⟨Ideal.torsionOf R M m, fun r => Ideal.mem_torsionOf_iff m r,
    ⟨(Ideal.quotTorsionOfEquivSpanSingleton R M m).symm⟩⟩, ?_⟩
  rintro ⟨g, hg⟩
  refine ⟨Ideal.torsionOf R M g, ⟨((Ideal.quotTorsionOfEquivSpanSingleton R M g).trans
    ((LinearEquiv.ofEq _ _ hg.symm).trans Submodule.topEquiv)).symm⟩, fun r => ?_⟩
  rw [Ideal.mem_torsionOf_iff]
  refine ⟨fun hr x => ?_, fun hr => hr g⟩
  have hx : x ∈ Submodule.span R {g} := hg ▸ Submodule.mem_top
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_comm, hr, smul_zero]

end Cyclic

section Torsion

variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

 
@[book "def:modh-torsion"]
def IsTorsionElem (m : M) : Prop :=
  ∃ r : R, r ≠ 0 ∧ r • m = 0

variable (R M) in
 
@[book "def:modh-torsion"]
def torsionSet : Set M :=
  {m | IsTorsionElem (R := R) m}

variable (R M) in
 
@[book "def:modh-torsion"]
def IsTorsionModule : Prop :=
  ∀ m : M, IsTorsionElem (R := R) m

variable (R M) in
 
@[book "def:modh-torsion"]
def IsTorsionFree : Prop :=
  ∀ m : M, IsTorsionElem (R := R) m → m = 0

 
theorem mem_torsion_iff_isTorsionElem (m : M) :
    m ∈ Submodule.torsion R M ↔ IsTorsionElem (R := R) m := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h⟩

 
@[book "prop:modh-torsion-submodule"]
theorem torsion_submodule :
    (∃ T : Submodule R M, (T : Set M) = torsionSet R M) ∧
      IsTorsionFree R (M ⧸ Submodule.torsion R M) := by
  refine ⟨⟨Submodule.torsion R M, Set.ext fun m => mem_torsion_iff_isTorsionElem m⟩,
    fun x hx => ?_⟩
  have := (mem_torsion_iff_isTorsionElem x).mpr hx
  rwa [Submodule.QuotientTorsion.torsion_eq_bot, Submodule.mem_bot] at this

end Torsion

section Presentation

variable {R : Type*} [CommRing R]

 
@[book "def:modh-presentation"]
def colSpan {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) : Submodule R (Fin n → R) :=
  LinearMap.range A.mulVecLin

 
theorem colSpan_eq {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    colSpan A = Submodule.span R (Set.range A.col) :=
  Matrix.range_mulVecLin A

 
@[book "def:modh-presentation"]
abbrev PresentedModule {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) : Type _ :=
  (Fin n → R) ⧸ colSpan A

 
@[book "def:modh-presentation"]
def IsPresentationMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop :=
  Nonempty (M ≃ₗ[R] PresentedModule A)

 
@[book "prop:modh-change-presentation"]
theorem change_presentation {n k : ℕ} (A : Matrix (Fin n) (Fin k) R)
    (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin k) (Fin k) R) (hP : IsUnit P)
    (hQ : IsUnit Q) : Nonempty (PresentedModule A ≃ₗ[R] PresentedModule (P * A * Q)) := by
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofLinearMap P.mulVecLin P⁻¹.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv P hPd, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul P hPd, Matrix.mulVecLin_one])
  have hQ' : LinearMap.range Q.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hQ)
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  change Submodule.map P.mulVecLin (LinearMap.range A.mulVecLin) =
    LinearMap.range (P * A * Q).mulVecLin
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hQ', Matrix.mulVecLin_mul,
    LinearMap.range_comp]

end Presentation

end Math3.A4
```
-/

/-!
## A4 Chapter 9: Modules over a Principal Ideal Domain

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch09PidModules.lean) · 8 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 9 of A4 Rings. A submodule of `R^n` over a principal ideal domain is
free by `Submodule.nonempty_basis_of_pid`, and a finitely generated torsion-free module is free by
`Module.free_of_finite_type_torsion_free'`. The splitting `R/(d) ≅ ⊕ R/(p_i^{e_i})` comes from the
Chinese remainder theorem `Ideal.quotientInfRingEquivPiQuotient`.

The existence of the Smith normal form with the divisibility chain, the invariant factor form of
the structure theorem, the uniqueness statements and the counts are not stated here: Mathlib does
not have the Smith normal form of a matrix with `d_1 ∣ d_2 ∣ ⋯`. These are `thm:snf-smith`,
`prop:snf-minors`, `prop:snf-stacked`, `cor:snf-quotient-of-stacked`, `thm:snf-structure`,
`prop:snf-annihilator`, `def:snf-elementary-divisors`, `thm:snf-elementary`,
`thm:snf-uniqueness`, `cor:snf-torsion-split`, `prop:snf-generators`, `cor:snf-cyclic-test`,
`cor:snf-abelian-groups` and `prop:snf-sublattice-count`.

```text
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Math3.A4.Ch08Modules

 

namespace Math3.A4

open Function

section Matrices

variable {R : Type*} [CommRing R]

 
@[book "def:snf-equivalent"]
def MatrixEquivalent {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin k) (Fin k) R), IsUnit P ∧ IsUnit Q ∧
    B = P * A * Q

 
def diagEntry {n k : ℕ} (D : Matrix (Fin n) (Fin k) R) (i : ℕ) : R :=
  if h : i < n ∧ i < k then D ⟨i, h.1⟩ ⟨i, h.2⟩ else 0

 

@[book "def:snf-smith-form"]
def IsSmithForm {n k : ℕ} (D : Matrix (Fin n) (Fin k) R) : Prop :=
  (∀ (i : Fin n) (j : Fin k), (i : ℕ) ≠ j → D i j = 0) ∧
    ∀ i : ℕ, i + 1 < min n k → diagEntry D i ∣ diagEntry D (i + 1)

open Matrix in
 

@[book "lem:snf-bezout-step"]
theorem bezout_step [IsDomain R] {a b g s t a' b' : R} (hg : g ≠ 0) (hgst : g = s * a + t * b)
    (ha : a = g * a') (hb : b = g * b') :
    (!![s, t; -b', a'] : Matrix (Fin 2) (Fin 2) R).det = 1 ∧
      (!![s, t; -b', a'] : Matrix (Fin 2) (Fin 2) R) *ᵥ ![a, b] = ![g, 0] := by
  have hdet : s * a' + t * b' = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one]
    linear_combination hgst.symm - s * ha - t * hb
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hdet
  · ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hgst]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [ha, hb]
      ring

end Matrices

section PID

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

 
@[book "thm:snf-submodule-free"]
theorem submodule_free (n : ℕ) (N : Submodule R (Fin n → R)) :
    ∃ k ≤ n, Nonempty (Module.Basis (Fin k) R N) := by
  obtain ⟨k, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (Fin n)) N
  refine ⟨k, ?_, ⟨b⟩⟩
  have h2 := Submodule.finrank_le N
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h2
  exact h2

omit [IsDomain R] [IsPrincipalIdealRing R] in
 
theorem span_range_basis_coe {V ι : Type*} [AddCommGroup V] [Module R V] (K : Submodule R V)
    (b : Module.Basis ι R K) : Submodule.span R (Set.range fun i => (b i : V)) = K := by
  have : (fun i => (b i : V)) = K.subtype ∘ b := rfl
  rw [this, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
    Submodule.range_subtype]

 

@[book "prop:snf-presentation-exists"]
theorem presentation_exists {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ) (m : Fin n → M)
    (hm : Submodule.span R (Set.range m) = ⊤) :
    (∀ N : Submodule R M, ∃ k ≤ n, ∃ g : Fin k → M, Submodule.span R (Set.range g) = N) ∧
      ∃ k ≤ n, ∃ A : Matrix (Fin n) (Fin k) R, LinearIndependent R A.col ∧
        IsPresentationMatrix A M := by
  set π := (Pi.basisFun R (Fin n)).constr R m
  have hπ : Surjective π := (quotient_of_free (Pi.basisFun R (Fin n)) m hm).1
  refine ⟨fun N => ?_, ?_⟩
  · obtain ⟨k, hk, ⟨b⟩⟩ := submodule_free n (N.comap π)
    refine ⟨k, hk, π ∘ fun i => (b i : Fin n → R), ?_⟩
    rw [Set.range_comp, Submodule.span_image, span_range_basis_coe,
      Submodule.map_comap_eq_of_surjective hπ]
  · obtain ⟨k, hk, ⟨b⟩⟩ := submodule_free n (LinearMap.ker π)
    let A : Matrix (Fin n) (Fin k) R := fun i j => (b j : Fin n → R) i
    have hcol : A.col = fun j => (b j : Fin n → R) := rfl
    have hA : colSpan A = LinearMap.ker π := by
      rw [colSpan_eq, hcol, span_range_basis_coe]
    refine ⟨k, hk, A, ?_, ⟨(π.quotKerEquivOfSurjective hπ).symm.trans
      (Submodule.quotEquivOfEq _ _ hA.symm)⟩⟩
    rw [hcol]
    exact b.linearIndependent.map' (LinearMap.ker π).subtype (Submodule.ker_subtype _)

 
@[book "cor:snf-torsion-free"]
theorem torsion_free_free {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (h : IsTorsionFree R M) : Module.Free R M := by
  have : Module.IsTorsionFree R M := ⟨fun r hr x y hxy => by
    have h0 : r • (x - y) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (h _ ⟨r, hr.ne_zero, h0⟩)⟩
  exact Module.free_of_finite_type_torsion_free'

 

@[book "def:snf-invariant-factors"]
def AreInvariantFactors (M : Type*) [AddCommGroup M] [Module R M] (s : ℕ) {t : ℕ}
    (d : Fin t → R) : Prop :=
  (∀ i, d i ≠ 0 ∧ ¬IsUnit (d i)) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
    Nonempty (M ≃ₗ[R] (Fin s → R) × ∀ i, R ⧸ Ideal.span {d i})

omit [IsDomain R] in
 

@[book "prop:snf-crt-split"]
theorem crt_split {k : ℕ} (u : Rˣ) (p : Fin k → R) (e : Fin k → ℕ) (hp : ∀ i, Irreducible (p i))
    (hpa : Pairwise fun i j => ¬Associated (p i) (p j)) (d : R) (hd : d = u * ∏ i, p i ^ e i) :
    ∃ φ : (R ⧸ Ideal.span {d}) ≃ₗ[R] ∀ i, R ⧸ Ideal.span {p i ^ e i},
      ∀ a : R, φ (Ideal.Quotient.mk _ a) = fun _ => Ideal.Quotient.mk _ a := by
  have hcop : ∀ i j, i ≠ j → IsCoprime (p i ^ e i) (p j ^ e j) := fun i j hij =>
    ((hp i).coprime_iff_not_dvd.mpr fun h => hpa hij ((hp i).associated_of_dvd (hp j) h)).pow
  have hI : Ideal.span {d} = ⨅ i, Ideal.span {p i ^ e i} := by
    rw [Ideal.iInf_span_singleton hcop, hd, Ideal.span_singleton_mul_left_unit u.isUnit]
  let φ := (Ideal.quotEquivOfEq hI).trans (Ideal.quotientInfRingEquivPiQuotient
    (fun i => Ideal.span {p i ^ e i})
    (fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hcop i j hij)))
  exact ⟨(AlgEquiv.ofRingEquiv (f := φ) fun a => rfl).toLinearEquiv, fun a => rfl⟩

end PID

end Math3.A4
```
-/

/-!
## A4 Chapter 10: Canonical Forms

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch10CanonicalForms.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 10 of A4 Rings. The module `V_T` of an operator is Mathlib's
`Module.AEval' T`, as in A2 (`Math3.A2.RcfModule`). Its submodules are the invariant subspaces by
`Module.AEval.mapSubmodule`, and its annihilator is the ideal of the minimal polynomial. The
classes of `1, x, …, x^{k-1}` in `F[x]/(d)` are the power basis `AdjoinRoot.powerBasis'`.

The presentation of `V_A` by `xI - A`, the rational and Jordan canonical forms with their
uniqueness, the similarity test, the change of field, the block counts, the Cayley-Hamilton
theorem from the invariant factors, the test for diagonalizability and the classes over a finite
field are not stated here: they need the invariant factor form of the structure theorem, which
Chapter 9 does not state. These are `thm:canf-presentation`, `def:canf-operator-presentation`,
`thm:canf-rational`, `thm:canf-similarity`, `prop:canf-field-extension`, `thm:canf-jordan`,
`prop:canf-block-count`, `thm:canf-cayley-hamilton`, `cor:canf-char-min`,
`prop:canf-diagonalizable` and `prop:canf-classes-gl2`.

```text
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.A2.Ch07Rational
import Math3.Core

 

namespace Math3.A4

open Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

 

 

@[book "def:canf-module-of-operator"]
abbrev CanfModule (T : Module.End F V) : Type _ :=
  Module.AEval' T

 
@[book "def:canf-module-of-operator"]
abbrev CanfMatrixModule {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Type _ :=
  Module.AEval' (Matrix.toLin' A)

 

@[book "prop:canf-submodules-invariant"]
theorem canf_submodules_invariant (T : Module.End F V) :
    (∀ W : Submodule F V, (∀ w ∈ W, T w ∈ W) ↔
      ∃ N : Submodule F[X] (CanfModule T), ∀ v : V, Module.AEval'.of T v ∈ N ↔ v ∈ W) ∧
    (∀ v w : V, Module.AEval'.of T w ∈ (F[X] ∙ Module.AEval'.of T v) ↔
      w ∈ Math3.A2.rcfCyclic T v) ∧
    (FiniteDimensional F V → Module.IsTorsion F[X] (CanfModule T) ∧
      Module.Finite F[X] (CanfModule T) ∧ Module.rank F[X] (CanfModule T) = 0) := by
  refine ⟨fun W => ⟨fun h => ?_, fun ⟨N, hN⟩ w hw => ?_⟩, fun v w => ?_, fun _ => ?_⟩
  · have hW : W ∈ (Algebra.lsmul F F V T).invtSubmodule :=
      (Module.End.mem_invtSubmodule _).mpr fun w hw => h w hw
    refine ⟨Module.AEval.mapSubmodule F V T ⟨W, hW⟩, fun v => ?_⟩
    rw [Module.AEval.mem_mapSubmodule_apply]
    rfl
  · have h1 := N.smul_mem (X : F[X]) ((hN w).mpr hw)
    rw [Module.AEval'.X_smul_of] at h1
    exact (hN _).mp h1
  · rw [Submodule.mem_span_singleton, Math3.A2.mem_rcfCyclic]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [Math3.A2.rcfModule_smul] at hp
      exact (Module.AEval'.of T).injective hp
    · rintro ⟨p, rfl⟩
      exact ⟨p, Math3.A2.rcfModule_smul T p v⟩
  · have hint : IsIntegral F T := Algebra.IsIntegral.isIntegral T
    have hkill : ∀ x : CanfModule T, minpoly F T • x = 0 := by
      intro x
      obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective x
      rw [Math3.A2.rcfModule_smul, minpoly.aeval, LinearMap.zero_apply, map_zero]
    refine ⟨?_, inferInstance, ?_⟩
    · intro x
      exact ⟨⟨minpoly F T, mem_nonZeroDivisors_of_ne_zero (minpoly.ne_zero hint)⟩, hkill x⟩
    · exact rank_eq_zero_iff.mpr fun x => ⟨minpoly F T, minpoly.ne_zero hint, hkill x⟩

 

@[book "prop:canf-annihilator-minpoly"]
theorem canf_annihilator_minpoly [FiniteDimensional F V] (T : Module.End F V) :
    (⊤ : Submodule F[X] (CanfModule T)).annihilator = Ideal.span {minpoly F T} ∧
    ∀ v : V, ∃ m : F[X], m.Monic ∧ aeval T m v = 0 ∧
      (∀ f : F[X], f ≠ 0 → aeval T f v = 0 → m.natDegree ≤ f.natDegree) ∧
      Ideal.torsionOf F[X] (CanfModule T) (Module.AEval'.of T v) = Ideal.span {m} := by
  have hsmul : ∀ (f : F[X]) (v : V), f • Module.AEval'.of T v = 0 ↔ aeval T f v = 0 := by
    intro f v
    rw [Math3.A2.rcfModule_smul, LinearEquiv.map_eq_zero_iff]
  refine ⟨?_, fun v => ?_⟩
  · ext f
    rw [Submodule.mem_annihilator, Ideal.mem_span_singleton,
      ← (Math3.A2.rcf_dictionary T T).2.2.1 f]
    constructor
    · intro h v
      exact (hsmul f v).mp (h _ Submodule.mem_top)
    · intro h x _
      obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective x
      exact (hsmul f v).mpr (h v)
  · set I := Ideal.torsionOf F[X] (CanfModule T) (Module.AEval'.of T v) with hIdef
    have hmem : ∀ f, f ∈ I ↔ aeval T f v = 0 := fun f => by
      rw [hIdef, Ideal.mem_torsionOf_iff, hsmul]
    obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hmin : minpoly F T ∈ I := (hmem _).mpr (by rw [minpoly.aeval, LinearMap.zero_apply])
      rw [hg, Submodule.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmin
      exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral T) hmin
    have hu : IsUnit (C (g.leadingCoeff)⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)).isUnit
    have hspan : I = Ideal.span {g * C (g.leadingCoeff)⁻¹} := by
      rw [Ideal.span_singleton_mul_right_unit hu]
      exact hg
    have hm : g * C (g.leadingCoeff)⁻¹ ∈ I := by
      rw [hspan]
      exact Ideal.mem_span_singleton_self _
    refine ⟨g * C (g.leadingCoeff)⁻¹, monic_mul_leadingCoeff_inv hg0, (hmem _).mp hm,
      fun f hf hfv => ?_, hspan⟩
    have hfI : f ∈ I := (hmem f).mpr hfv
    rw [hspan, Ideal.mem_span_singleton] at hfI
    exact natDegree_le_of_dvd hfI hf

 

 

@[book "def:canf-rational-form"]
def canfRationalForm (d : List F[X]) :
    Matrix (Σ i : Fin d.length, Fin (d.get i).natDegree)
      (Σ i : Fin d.length, Fin (d.get i).natDegree) F :=
  Matrix.blockDiagonal' fun i => Math3.A2.rcfCompanion (d.get i)

 

@[book "lem:canf-companion-basis"]
theorem canf_companion_basis (d : F[X]) (hd : d.Monic) :
    (∀ i : Fin d.natDegree,
      (AdjoinRoot.powerBasis' hd).basis i = AdjoinRoot.root d ^ (i : ℕ)) ∧
    LinearMap.toMatrix (AdjoinRoot.powerBasis' hd).basis (AdjoinRoot.powerBasis' hd).basis
      (LinearMap.mulLeft F (AdjoinRoot.root d)) = Math3.A2.rcfCompanion d := by
  have hb : ∀ i : Fin d.natDegree,
      (AdjoinRoot.powerBasis' hd).basis i = AdjoinRoot.root d ^ (i : ℕ) := fun i => by
    simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  refine ⟨hb, ?_⟩
  have hb' : ∀ i : Fin d.natDegree,
      AdjoinRoot.powerBasisAux' hd i = AdjoinRoot.root d ^ (i : ℕ) := fun i => hb i
  change LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hd) (AdjoinRoot.powerBasisAux' hd)
    (LinearMap.mulLeft F (AdjoinRoot.root d)) = _
  ext i j
  rw [LinearMap.toMatrix_apply, hb' j, LinearMap.mulLeft_apply, ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]
  simp only [Math3.A2.rcfCompanion, Matrix.of_apply]
  have hj := j.isLt
  have hi := i.isLt
  have hdeg : (d.natDegree : WithBot ℕ) = d.degree := (degree_eq_natDegree hd.ne_zero).symm
  split_ifs with h1 h2
  · have hlt : degree (X ^ ((j : ℕ) + 1) - d) < degree d := by
      refine degree_sub_lt_right ?_ hd.ne_zero ?_
      · rw [degree_X_pow, ← hdeg, h1]
      · rw [leadingCoeff_X_pow, hd.leadingCoeff]
    have hmod : X ^ ((j : ℕ) + 1) %ₘ d = X ^ ((j : ℕ) + 1) - d := by
      rw [modByMonic_eq_of_dvd_sub hd (p₂ := X ^ ((j : ℕ) + 1) - d) ⟨1, by ring⟩,
        (modByMonic_eq_self_iff hd).mpr hlt]
    rw [hmod, coeff_sub, coeff_X_pow]
    simp [show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
  · have hlt : degree (X ^ ((j : ℕ) + 1) : F[X]) < degree d := by
      rw [degree_X_pow, ← hdeg]
      exact_mod_cast (by omega : (j : ℕ) + 1 < d.natDegree)
    rw [(modByMonic_eq_self_iff hd).mpr hlt, coeff_X_pow]
    simp [h2]
  · have hlt : degree (X ^ ((j : ℕ) + 1) : F[X]) < degree d := by
      rw [degree_X_pow, ← hdeg]
      exact_mod_cast (by omega : (j : ℕ) + 1 < d.natDegree)
    rw [(modByMonic_eq_self_iff hd).mpr hlt, coeff_X_pow]
    simp [h2]

end Math3.A4
```
-/

/-!
## A4 Chapter 11: Noetherian Rings

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A4/Ch11NoetherianRings.lean) · 29 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

The statements of Chapter 11 of A4 Rings. The three conditions on a Noetherian module are
`monotone_stabilizes_iff_noetherian`, `set_has_maximal_iff_noetherian` and `isNoetherian_def`.
The Hilbert basis theorem is `Polynomial.isNoetherianRing`, the membership test for a monomial
ideal is `MvPolynomial.mem_ideal_span_monomial_image`, Dickson's lemma is the well quasi-order of
`ℕ^n`, and the Lasker-Noether theorem is `Submodule.isLasker`.

The standard monomials of a monomial ideal, the ideal of leading monomials, the irreducible
components of a variety and the primary ideals of `ℤ` are not stated here. These are
`prop:noeth-standard-basis`, `prop:noeth-leading-terms`, `prop:noeth-components` and
`prop:noeth-primary-z`.

```text
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.WellQuasiOrder
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.Core

 

namespace Math3.A4

open Polynomial

 

section Chains

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

 

@[book "def:noeth-acc"]
def SatisfiesACC : Prop :=
  ∀ f : ℕ →o Submodule R M, ∃ n, ∀ m, n ≤ m → f n = f m

 

@[book "thm:noeth-equivalent"]
theorem noeth_equivalent :
    List.TFAE [SatisfiesACC R M,
      ∀ a : Set (Submodule R M), a.Nonempty → ∃ N ∈ a, ∀ I ∈ a, ¬N < I,
      ∀ N : Submodule R M, N.FG] := by
  tfae_have 1 ↔ 3 := monotone_stabilizes_iff_noetherian.trans isNoetherian_def
  tfae_have 2 ↔ 3 := set_has_maximal_iff_noetherian.trans isNoetherian_def
  tfae_finish

 

@[book "def:noeth-noetherian-module"]
abbrev NoethModule : Prop :=
  IsNoetherian R M

 

@[book "def:noeth-noetherian-ring"]
abbrev NoethRing : Prop :=
  IsNoetherianRing R

end Chains

 

@[book "prop:noeth-pid"]
theorem noeth_pid :
    (∀ (K : Type) [Field K], IsNoetherianRing K) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R], IsNoetherianRing R) ∧
    IsNoetherianRing ℤ ∧ (∀ (F : Type) [Field F], IsNoetherianRing F[X]) ∧
    IsNoetherianRing GaussianInt ∧ ∀ n : ℕ, IsNoetherianRing (ZMod n) :=
  ⟨fun _ _ => inferInstance, fun _ _ _ _ => inferInstance, inferInstance,
    fun _ _ => inferInstance, inferInstance,
    fun n => isNoetherianRing_of_surjective ℤ (ZMod n) (Int.castRingHom (ZMod n))
      ZMod.intCast_surjective⟩

 

section Modules

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

 

@[book "prop:noeth-module-extension"]
theorem noeth_module_extension (N : Submodule R M) :
    IsNoetherian R M ↔ IsNoetherian R N ∧ IsNoetherian R (M ⧸ N) :=
  isNoetherian_iff_submodule_quotient N

 

@[book "cor:noeth-direct-sum"]
theorem noeth_direct_sum {ι : Type*} [Finite ι] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (N i)] [∀ i, IsNoetherian R (N i)] :
    IsNoetherian R (∀ i, N i) ∧ (IsNoetherianRing R → ∀ n : ℕ, IsNoetherian R (Fin n → R)) :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

end Modules

section CommModules

variable {R : Type*} [CommRing R]

 

@[book "prop:noeth-fg-module"]
theorem noeth_fg_module [IsNoetherianRing R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    IsNoetherian R M ∧ ∀ N : Submodule R M, N.FG :=
  ⟨inferInstance, fun N => IsNoetherian.noetherian N⟩

 

@[book "prop:noeth-quotient"]
theorem noeth_quotient [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (R ⧸ I) ∧
      ∀ (S : Type*) [CommRing S] (φ : R →+* S), Function.Surjective φ → IsNoetherianRing S :=
  ⟨inferInstance, fun S _ φ hφ => isNoetherianRing_of_surjective R S φ hφ⟩

 

 

def leadingSet (I : Ideal R[X]) (d : ℕ) : Set R :=
  {0} ∪ {a | ∃ f ∈ I, f.degree = d ∧ f.leadingCoeff = a}

 

theorem leadingSet_eq (I : Ideal R[X]) (d : ℕ) :
    leadingSet I d = (I.leadingCoeffNth d : Set R) := by
  ext x
  simp only [leadingSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    SetLike.mem_coe, Ideal.mem_leadingCoeffNth]
  constructor
  · rintro (rfl | ⟨f, hf, hdeg, rfl⟩)
    · exact ⟨0, I.zero_mem, by simp, leadingCoeff_zero⟩
    · exact ⟨f, hf, hdeg.le, rfl⟩
  · rintro ⟨p, hp, hdeg, rfl⟩
    by_cases hx : p.leadingCoeff = 0
    · exact Or.inl hx
    · right
      have : Nontrivial R := ⟨⟨p.leadingCoeff, 0, hx⟩⟩
      have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mp hx
      have hnat : p.natDegree ≤ d := natDegree_le_iff_degree_le.mpr hdeg
      refine ⟨p * X ^ (d - p.natDegree), I.mul_mem_right _ hp, ?_, leadingCoeff_mul_X_pow⟩
      have hq0 : p * X ^ (d - p.natDegree) ≠ 0 := by
        rw [← leadingCoeff_ne_zero, leadingCoeff_mul_X_pow]
        exact hx
      rw [degree_eq_natDegree hq0, natDegree_mul_X_pow _ hp0]
      exact_mod_cast (by omega : p.natDegree + (d - p.natDegree) = d)

 
@[book "lem:noeth-leading"]
theorem noeth_leading (I : Ideal R[X]) :
    (∀ d : ℕ, ∃ J : Ideal R, (J : Set R) = leadingSet I d) ∧
      ∀ d : ℕ, leadingSet I d ⊆ leadingSet I (d + 1) := by
  refine ⟨fun d => ⟨I.leadingCoeffNth d, (leadingSet_eq I d).symm⟩, fun d => ?_⟩
  rw [leadingSet_eq, leadingSet_eq]
  exact Ideal.leadingCoeffNth_mono I (Nat.le_succ d)

 
@[book "thm:noeth-hilbert-basis"]
theorem noeth_hilbert_basis [IsNoetherianRing R] : IsNoetherianRing R[X] :=
  Polynomial.isNoetherianRing

 

@[book "cor:noeth-polynomials"]
theorem noeth_polynomials [IsNoetherianRing R] (n : ℕ) :
    IsNoetherianRing (MvPolynomial (Fin n) R) ∧
    (∀ (F : Type) [Field F], IsNoetherianRing (MvPolynomial (Fin n) F)) ∧
    IsNoetherianRing (MvPolynomial (Fin n) ℤ) ∧
    ∀ I : Ideal (MvPolynomial (Fin n) R), IsNoetherianRing (MvPolynomial (Fin n) R ⧸ I) :=
  ⟨inferInstance, fun _ _ => inferInstance, inferInstance, fun _ => inferInstance⟩

end CommModules

 

section Monomials

variable {F : Type*} [Field F] {n : ℕ}

 

@[book "def:noeth-monomial-ideal"]
def IsMonomialIdeal (I : Ideal (MvPolynomial (Fin n) F)) : Prop :=
  ∃ S : Set (Fin n →₀ ℕ), I = Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S)

 

@[book "lem:noeth-monomial-membership"]
theorem noeth_monomial_membership (S : Set (Fin n →₀ ℕ)) :
    (∀ β : Fin n →₀ ℕ, MvPolynomial.monomial β (1 : F) ∈
        Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) ↔ ∃ α ∈ S, α ≤ β) ∧
    ∀ f : MvPolynomial (Fin n) F,
      f ∈ Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) ↔
        ∀ β ∈ f.support, MvPolynomial.monomial β (f.coeff β) ∈
          Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S) := by
  classical
  refine ⟨fun β => ?_, fun f => ?_⟩
  · rw [MvPolynomial.mem_ideal_span_monomial_image]
    simp [MvPolynomial.support_monomial]
  · rw [MvPolynomial.mem_ideal_span_monomial_image]
    refine forall₂_congr fun β hβ => ?_
    have hc : f.coeff β ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
    rw [MvPolynomial.mem_ideal_span_monomial_image]
    simp [MvPolynomial.support_monomial, hc]

 

@[book "thm:noeth-dickson"]
theorem noeth_dickson :
    (∀ S : Set (Fin n →₀ ℕ), ∃ T ⊆ S, T.Finite ∧
      Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' T) =
        Ideal.span ((fun α => MvPolynomial.monomial α (1 : F)) '' S)) ∧
    ∀ α : ℕ → (Fin n → ℕ), ∃ i j, i < j ∧ α i ≤ α j := by
  refine ⟨fun S => ?_, fun α => wellQuasiOrdered_le α⟩
  set mono : (Fin n →₀ ℕ) → MvPolynomial (Fin n) F := fun α => MvPolynomial.monomial α 1
  have hinj : Function.Injective mono := fun a b h =>
    (MvPolynomial.monomial_left_inj one_ne_zero).mp h
  have hfg : (Ideal.span (mono '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨t, hts, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  refine ⟨S ∩ mono ⁻¹' t, Set.inter_subset_left, ?_, ?_⟩
  · exact (t.finite_toSet.preimage hinj.injOn).subset Set.inter_subset_right
  · have himg : mono '' (S ∩ mono ⁻¹' t) = t := by
      ext p
      constructor
      · rintro ⟨a, ⟨-, ha⟩, rfl⟩
        exact ha
      · intro hp
        obtain ⟨a, ha, rfl⟩ := hts hp
        exact ⟨a, ⟨ha, hp⟩, rfl⟩
    rw [himg]
    exact hspan.symm

end Monomials

 

section Varieties

variable {F : Type*} [Field F] {n : ℕ}

 

@[book "def:noeth-variety"]
def zeroSet (S : Set (MvPolynomial (Fin n) F)) : Set (Fin n → F) :=
  {a | ∀ f ∈ S, MvPolynomial.eval a f = 0}

 
@[book "def:noeth-variety"]
def IsAffineVariety (V : Set (Fin n → F)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) F), V = zeroSet S

 
@[book "def:noeth-variety"]
def vanishingSet (X : Set (Fin n → F)) : Set (MvPolynomial (Fin n) F) :=
  {f | ∀ a ∈ X, MvPolynomial.eval a f = 0}

 

theorem mem_zeroSet_iff (S : Set (MvPolynomial (Fin n) F)) (a : Fin n → F) :
    a ∈ zeroSet S ↔ Ideal.span S ≤ RingHom.ker (MvPolynomial.eval a) := by
  rw [Ideal.span_le]
  rfl

 
theorem zeroSet_span (S : Set (MvPolynomial (Fin n) F)) :
    zeroSet (Ideal.span S : Set (MvPolynomial (Fin n) F)) = zeroSet S := by
  ext a
  rw [mem_zeroSet_iff, mem_zeroSet_iff, Ideal.span_eq]

 

@[book "prop:noeth-variety-operations"]
theorem noeth_variety_operations (I J : Ideal (MvPolynomial (Fin n) F)) :
    zeroSet (I : Set (MvPolynomial (Fin n) F)) ∪ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
      zeroSet ((I * J : Ideal _) : Set (MvPolynomial (Fin n) F)) ∧
    zeroSet (I : Set (MvPolynomial (Fin n) F)) ∩ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
      zeroSet ((I ⊔ J : Ideal _) : Set (MvPolynomial (Fin n) F)) ∧
    ∀ V W : Set (Fin n → F), IsAffineVariety V → IsAffineVariety W →
      IsAffineVariety (V ∪ W) ∧ IsAffineVariety (V ∩ W) := by
  have hI : ∀ (K : Ideal (MvPolynomial (Fin n) F)) (a : Fin n → F),
      a ∈ zeroSet (K : Set (MvPolynomial (Fin n) F)) ↔ K ≤ RingHom.ker (MvPolynomial.eval a) :=
    fun K a => by rw [mem_zeroSet_iff, Ideal.span_eq]
  have hunion : ∀ I J : Ideal (MvPolynomial (Fin n) F),
      zeroSet (I : Set (MvPolynomial (Fin n) F)) ∪ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
        zeroSet ((I * J : Ideal _) : Set (MvPolynomial (Fin n) F)) := by
    intro I J
    ext a
    rw [Set.mem_union, hI, hI, hI, (RingHom.ker_isPrime (MvPolynomial.eval a)).mul_le]
  have hinter : ∀ I J : Ideal (MvPolynomial (Fin n) F),
      zeroSet (I : Set (MvPolynomial (Fin n) F)) ∩ zeroSet (J : Set (MvPolynomial (Fin n) F)) =
        zeroSet ((I ⊔ J : Ideal _) : Set (MvPolynomial (Fin n) F)) := by
    intro I J
    ext a
    rw [Set.mem_inter_iff, hI, hI, hI, sup_le_iff]
  refine ⟨hunion I J, hinter I J, ?_⟩
  rintro V W ⟨S, rfl⟩ ⟨T, rfl⟩
  rw [← zeroSet_span S, ← zeroSet_span T]
  exact ⟨⟨_, hunion _ _⟩, ⟨_, hinter _ _⟩⟩

 
theorem zeroSet_vanishingSet {V : Set (Fin n → F)} (hV : IsAffineVariety V) :
    zeroSet (vanishingSet V) = V := by
  obtain ⟨S, rfl⟩ := hV
  refine Set.Subset.antisymm (fun a ha f hf => ?_) fun a ha f hf => hf a ha
  exact ha f fun b hb => hb f hf

 

@[book "prop:noeth-varieties-stop"]
theorem noeth_varieties_stop :
    (∀ V : Set (Fin n → F), IsAffineVariety V →
      ∃ G : Finset (MvPolynomial (Fin n) F), V = zeroSet (G : Set (MvPolynomial (Fin n) F))) ∧
    ∀ V : ℕ → Set (Fin n → F), (∀ k, IsAffineVariety (V k)) → Antitone V →
      ∃ k, ∀ m, k ≤ m → V m = V k := by
  refine ⟨fun V ⟨S, hS⟩ => ?_, fun V hV hanti => ?_⟩
  · have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
    obtain ⟨G, -, hG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp hfg
    refine ⟨G, ?_⟩
    rw [hS, ← zeroSet_span S, ← zeroSet_span (G : Set (MvPolynomial (Fin n) F))]
    exact congrArg (fun K : Ideal _ => zeroSet (K : Set (MvPolynomial (Fin n) F))) hG
  · let f : ℕ →o Ideal (MvPolynomial (Fin n) F) :=
      ⟨fun k => Ideal.span (vanishingSet (V k)), fun i j hij =>
        Ideal.span_mono fun g hg a ha => hg a (hanti hij ha)⟩
    obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
    refine ⟨k, fun m hm => ?_⟩
    rw [← zeroSet_vanishingSet (hV m), ← zeroSet_vanishingSet (hV k), ← zeroSet_span,
      ← zeroSet_span (vanishingSet (V k))]
    exact congrArg (fun K : Ideal _ => zeroSet (K : Set (MvPolynomial (Fin n) F))) (hk m hm).symm

end Varieties

 

section Primary

variable {R : Type*} [CommRing R]

 

@[book "prop:noeth-factorization-exists"]
theorem noeth_factorization_exists [IsDomain R] [IsNoetherianRing R] (a : R) (ha : a ≠ 0)
    (hu : ¬IsUnit a) :
    ∃ f : Multiset R, f ≠ 0 ∧ (∀ b ∈ f, Irreducible b) ∧ f.prod = a := by
  obtain ⟨f, hf, u, hfu⟩ := WfDvdMonoid.exists_factors a ha
  rcases Multiset.empty_or_exists_mem f with rfl | ⟨b, hb⟩
  · rw [Multiset.prod_zero, one_mul] at hfu
    exact absurd (hfu ▸ u.isUnit) hu
  · obtain ⟨g, rfl⟩ := Multiset.exists_cons_of_mem hb
    refine ⟨(b * u) ::ₘ g, Multiset.cons_ne_zero, fun c hc => ?_, ?_⟩
    · rcases Multiset.mem_cons.mp hc with rfl | hc
      · exact (irreducible_mul_isUnit u.isUnit).mpr (hf b (Multiset.mem_cons_self b g))
      · exact hf c (Multiset.mem_cons_of_mem hc)
    · rw [Multiset.prod_cons, ← hfu, Multiset.prod_cons]
      ring

 

@[book "prop:noeth-maximal-ideal"]
theorem noeth_maximal_ideal [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ M : Ideal R, M.IsMaximal ∧ I ≤ M :=
  Ideal.exists_le_maximal I hI

 

@[book "def:noeth-primary"]
def IsPrimaryIdeal (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ a b : R, a * b ∈ Q → a ∉ Q → ∃ n : ℕ, 1 ≤ n ∧ b ^ n ∈ Q

 
theorem isPrimaryIdeal_iff (Q : Ideal R) : IsPrimaryIdeal Q ↔ Q.IsPrimary := by
  rw [Ideal.isPrimary_iff]
  refine and_congr_right fun hQ => ⟨fun h x y hxy => ?_, fun h a b hab ha => ?_⟩
  · by_cases hx : x ∈ Q
    · exact Or.inl hx
    · obtain ⟨n, -, hn⟩ := h x y hxy hx
      exact Or.inr (Ideal.mem_radical_iff.mpr ⟨n, hn⟩)
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ((h hab).resolve_left ha)
    refine ⟨n, Nat.one_le_iff_ne_zero.mpr fun h0 => hQ ?_, hn⟩
    rw [h0, pow_zero] at hn
    exact (Ideal.eq_top_iff_one Q).mpr hn

 

@[book "prop:noeth-primary-radical"]
theorem noeth_primary_radical {Q : Ideal R} (hQ : IsPrimaryIdeal Q) :
    Q.radical.IsPrime ∧ Q ≤ Q.radical ∧
      ∀ P : Ideal R, P.IsPrime → Q ≤ P → Q.radical ≤ P :=
  ⟨Ideal.isPrime_radical ((isPrimaryIdeal_iff Q).mp hQ), Ideal.le_radical,
    fun _ hP h => (Ideal.radical_mono h).trans hP.radical.le⟩

 

@[book "thm:noeth-lasker-noether"]
theorem noeth_lasker_noether [IsNoetherianRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    ∃ s : Finset (Ideal R), s.Nonempty ∧ s.inf id = I ∧ ∀ Q ∈ s, IsPrimaryIdeal Q := by
  obtain ⟨s, hs, hprim⟩ := Submodule.isLasker R R I
  refine ⟨s, ?_, hs, fun Q hQ => (isPrimaryIdeal_iff Q).mpr (hprim hQ)⟩
  rcases s.eq_empty_or_nonempty with rfl | h
  · exact absurd (hs.symm.trans Finset.inf_empty) hI
  · exact h

end Primary

 

section Artinian

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

 

@[book "def:noeth-artinian"]
def SatisfiesDCC : Prop :=
  ∀ N : ℕ → Submodule R M, Antitone N → ∃ n, ∀ m, n ≤ m → N m = N n

 

@[book "def:noeth-artinian"]
abbrev ArtinianRingBook : Prop :=
  SatisfiesDCC R R

 
theorem satisfiesDCC_iff : SatisfiesDCC R M ↔ IsArtinian R M := by
  rw [← monotone_stabilizes_iff_artinian]
  constructor
  · intro h f
    obtain ⟨n, hn⟩ := h (fun k => OrderDual.ofDual (f k)) fun i j hij => f.monotone hij
    exact ⟨n, fun m hm => (hn m hm).symm⟩
  · intro h N hN
    obtain ⟨n, hn⟩ := h ⟨fun k => OrderDual.toDual (N k), fun i j hij => hN hij⟩
    exact ⟨n, fun m hm => (hn m hm).symm⟩

 
@[book "prop:noeth-artinian-domain"]
theorem noeth_artinian_domain [IsDomain R] (h : ArtinianRingBook R) : IsField R := by
  have : IsArtinianRing R := (satisfiesDCC_iff R R).mp h
  exact IsArtinianRing.isField_of_isDomain R

 

@[book "prop:noeth-artinian-examples"]
theorem noeth_artinian_examples :
    (∀ (S : Type) [CommRing S] [Finite S], IsArtinianRing S ∧ IsNoetherianRing S) ∧
    (∀ (F S : Type) [Field F] [CommRing S] [Algebra F S] [FiniteDimensional F S],
      IsArtinianRing S ∧ IsNoetherianRing S) ∧
    ∀ (F : Type) [Field F] (f : F[X]), f ≠ 0 →
      IsArtinianRing (F[X] ⧸ Ideal.span {f}) ∧ IsNoetherianRing (F[X] ⧸ Ideal.span {f}) := by
  have hfin : ∀ (F S : Type) [Field F] [CommRing S] [Algebra F S] [FiniteDimensional F S],
      IsArtinianRing S ∧ IsNoetherianRing S := by
    intro F S _ _ _ _
    exact ⟨IsArtinianRing.of_finite F S, isNoetherian_of_tower F inferInstance⟩
  refine ⟨fun S _ _ => ⟨isArtinian_of_finite, inferInstance⟩, hfin, fun F _ f hf => ?_⟩
  have hu : IsUnit (C (f.leadingCoeff)⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf)).isUnit
  have hspan : Ideal.span {f * C (f.leadingCoeff)⁻¹} = Ideal.span {f} :=
    Ideal.span_singleton_mul_right_unit hu f
  have hmon : (f * C (f.leadingCoeff)⁻¹).Monic := monic_mul_leadingCoeff_inv hf
  have : Module.Finite F (F[X] ⧸ Ideal.span {f * C (f.leadingCoeff)⁻¹}) := hmon.finite_quotient
  have : Module.Finite F (F[X] ⧸ Ideal.span {f}) :=
    Module.Finite.equiv (Ideal.quotientEquivAlgOfEq F hspan).toLinearEquiv
  exact hfin F _

end Artinian

end Math3.A4
```
-/
