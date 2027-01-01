/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Mathlib.GroupTheory.SemidirectProduct
import Math3.A3.Ch12SmallGroups

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:cls-order-nine"]
def ClsOrderNine : Prop :=
  ∀ (G : Type) [Group G], Nat.card G = 9 → (∀ g : G, orderOf g ≠ 9) →
    ∀ a b : G, a * b = b * a

 


 
def cls21MulAut (c : (ZMod 7)ˣ) : MulAut (Multiplicative (ZMod 7)) where
  toFun x := Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd)
  invFun x := Multiplicative.ofAdd ((↑c⁻¹ : ZMod 7) * x.toAdd)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_mul' x y := by simp [mul_add, ofAdd_add]

theorem cls21MulAut_apply (c : (ZMod 7)ˣ) (x : Multiplicative (ZMod 7)) :
    cls21MulAut c x = Multiplicative.ofAdd ((c : ZMod 7) * x.toAdd) :=
  rfl

theorem cls21MulAut_mul (c d : (ZMod 7)ˣ) :
    cls21MulAut (c * d) = cls21MulAut c * cls21MulAut d := by
  ext x
  simp [cls21MulAut_apply, mul_assoc]

 
def cls21Twist (k : (ZMod 7)ˣ) (hk : k ^ 3 = 1) :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 7)) where
  toFun j := cls21MulAut (k ^ j.toAdd.val)
  map_one' := by
    ext x
    simp [cls21MulAut_apply]
  map_mul' i j := by
    rw [← cls21MulAut_mul, ← pow_add, toAdd_mul, ZMod.val_add]
    congr 1
    conv_rhs => rw [← Nat.mod_add_div (i.toAdd.val + j.toAdd.val) 3]
    rw [pow_add, pow_mul, hk, one_pow, mul_one]

 
def cls21Two : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

 
def cls21Four : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by norm_num)

theorem cls21Two_pow_three : cls21Two ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Two, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

theorem cls21Four_pow_three : cls21Four ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, cls21Four, ZMod.coe_unitOfCoprime, Units.val_one]
  decide

 
abbrev Cls21Group : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Two cls21Two_pow_three] Multiplicative (ZMod 3)

 
abbrev Cls21Group' : Type :=
  Multiplicative (ZMod 7) ⋊[cls21Twist cls21Four cls21Four_pow_three] Multiplicative (ZMod 3)

 

@[book "exr:cls-order-21"]
def ClsOrder21 : Prop :=
  (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 2 → orderOf u = 3) ∧
    (∀ (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)),
      cls21Twist cls21Two cls21Two_pow_three j x =
        Multiplicative.ofAdd (2 ^ j.toAdd.val * x.toAdd)) ∧
    (∃ a b : Cls21Group, a * b ≠ b * a) ∧
    (∀ g : Cls21Group, g.right ≠ 1 → orderOf g = 3) ∧
    orderProfile Cls21Group 1 = 1 ∧ orderProfile Cls21Group 3 = 14 ∧
    orderProfile Cls21Group 7 = 6 ∧
    (∀ d, d ≠ 1 → d ≠ 3 → d ≠ 7 → orderProfile Cls21Group d = 0) ∧
    ∃ e : Cls21Group' ≃* Cls21Group, ∀ g, e g = ⟨g.left, g.right ^ 2⟩

 


 

@[book "exr:cls-two-p"]
def ClsTwoP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G], p ≠ 2 → Nat.card G = 2 * p →
    (∃! x : G, orderOf x = 2) → IsCyclic G

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 
@[book "exr:cls-order-nine"]
theorem clsOrderNine : ClsOrderNine := by
  intro G _ hG _
  have h : Nat.card G = 3 ^ 2 := hG.trans (by norm_num)
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm

theorem cls21Twist_two_apply (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)) :
    cls21Twist cls21Two cls21Two_pow_three j x =
      Multiplicative.ofAdd (2 ^ j.toAdd.val * x.toAdd) := by
  change cls21MulAut _ x = _
  rw [cls21MulAut_apply, Units.val_pow_eq_pow_val, cls21Two, ZMod.coe_unitOfCoprime]
  norm_num

theorem cls21Twist_four_apply (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)) :
    cls21Twist cls21Four cls21Four_pow_three j x =
      Multiplicative.ofAdd (4 ^ j.toAdd.val * x.toAdd) := by
  change cls21MulAut _ x = _
  rw [cls21MulAut_apply, Units.val_pow_eq_pow_val, cls21Four, ZMod.coe_unitOfCoprime]
  norm_num

 
def cls21Ord (a : ZMod 7) (j : ZMod 3) : ℕ := if j = 0 then (if a = 0 then 1 else 7) else 3

theorem cls21_pow_three (g : Cls21Group) (hg : g.right ≠ 1) : g ^ 3 = 1 := by
  obtain ⟨a, j⟩ := g
  have hj : j.toAdd ≠ 0 := fun h => hg (toAdd_eq_zero.mp h)
  have key : ∀ (a' : ZMod 7) (j' : ZMod 3), j' ≠ 0 →
      a' + 2 ^ j'.val * (a' + 2 ^ j'.val * a') = 0 ∧ j' + (j' + j') = 0 := by
    decide
  rw [pow_three]
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_left, SemidirectProduct.one_left, cls21Twist_two_apply,
      toAdd_mul, toAdd_ofAdd, toAdd_one]
    exact (key a.toAdd j.toAdd hj).1
  · apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_right, SemidirectProduct.one_right, toAdd_mul, toAdd_one]
    exact (key 0 j.toAdd hj).2

theorem cls21_orderOf (g : Cls21Group) : orderOf g = cls21Ord g.left.toAdd g.right.toAdd := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h2 : g.right = 1
  · have hr : g.right.toAdd = 0 := toAdd_eq_zero.mpr h2
    have hg : g = SemidirectProduct.inl g.left := by
      ext
      · rfl
      · exact h2
    by_cases h1 : g.left = 1
    · have hl : g.left.toAdd = 0 := toAdd_eq_zero.mpr h1
      simp only [cls21Ord, hl, hr, ↓reduceIte]
      rw [hg, h1, map_one, orderOf_one]
    · have hl : g.left.toAdd ≠ 0 := fun h => h1 (toAdd_eq_zero.mp h)
      simp only [cls21Ord, hl, hr, ↓reduceIte]
      rw [hg, orderOf_injective _ SemidirectProduct.inl_injective]
      apply orderOf_eq_prime _ h1
      have h := pow_card_eq_one (x := g.left)
      rwa [show Fintype.card (Multiplicative (ZMod 7)) = 7 by simp] at h
  · have hr : g.right.toAdd ≠ 0 := fun h => h2 (toAdd_eq_zero.mp h)
    simp only [cls21Ord, hr, ↓reduceIte]
    refine orderOf_eq_prime (cls21_pow_three g h2) fun h => h2 ?_
    rw [h, SemidirectProduct.one_right]

theorem cls21_orderProfile (d : ℕ) :
    orderProfile Cls21Group d = Nat.card {p : ZMod 7 × ZMod 3 // cls21Ord p.1 p.2 = d} := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    (SemidirectProduct.equivProd.trans (Equiv.prodCongr Multiplicative.toAdd
      Multiplicative.toAdd)) fun g => ?_)
  rw [cls21_orderOf]
  rfl

 

@[book "exr:cls-order-21"]
theorem clsOrder21 : ClsOrder21 := by
  refine ⟨fun u hu => ?_, cls21Twist_two_apply, ?_, fun g hg => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply orderOf_eq_prime
    · ext
      rw [Units.val_pow_eq_pow_val, hu, Units.val_one]
      decide
    · intro h
      rw [h, Units.val_one] at hu
      exact absurd hu (by decide)
  · refine ⟨⟨1, Multiplicative.ofAdd 1⟩, ⟨Multiplicative.ofAdd 1, 1⟩, fun h => ?_⟩
    have h' := congrArg (fun g : Cls21Group => g.left.toAdd) h
    simp only [SemidirectProduct.mul_left, cls21Twist_two_apply, toAdd_mul, toAdd_ofAdd,
      toAdd_one, map_one] at h'
    revert h'
    decide
  · have hr : g.right.toAdd ≠ 0 := fun h => hg (toAdd_eq_zero.mp h)
    simp only [cls21_orderOf, cls21Ord, hr, ↓reduceIte]
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · rw [cls21_orderProfile, Nat.card_eq_fintype_card]
    decide
  · intro d h1 h3 h7
    rw [cls21_orderProfile]
    have : IsEmpty {p : ZMod 7 × ZMod 3 // cls21Ord p.1 p.2 = d} :=
      ⟨fun ⟨p, hp⟩ => by unfold cls21Ord at hp; split_ifs at hp <;> omega⟩
    exact Nat.card_of_isEmpty
  · have hsq : ∀ j : Multiplicative (ZMod 3), (j ^ 2) ^ 2 = j := by
      intro j
      rw [← ofAdd_toAdd j]
      generalize j.toAdd = j'
      rw [← ofAdd_nsmul, ← ofAdd_nsmul]
      congr 1
      revert j'
      decide
    have htw : ∀ (j : Multiplicative (ZMod 3)) (x : Multiplicative (ZMod 7)),
        cls21Twist cls21Four cls21Four_pow_three j x =
          cls21Twist cls21Two cls21Two_pow_three (j ^ 2) x := by
      intro j x
      rw [cls21Twist_four_apply, cls21Twist_two_apply, toAdd_pow]
      congr 1
      generalize j.toAdd = j'
      generalize x.toAdd = x'
      revert j' x'
      decide
    refine ⟨{ toFun := fun g => ⟨g.left, g.right ^ 2⟩
              invFun := fun g => ⟨g.left, g.right ^ 2⟩
              left_inv := fun g => by simp only [hsq]
              right_inv := fun g => by simp only [hsq]
              map_mul' := fun g h => ?_ }, fun g => rfl⟩
    ext
    · simp only [SemidirectProduct.mul_left, htw]
    · simp only [SemidirectProduct.mul_right, mul_pow]

 

@[book "exr:cls-two-p"]
theorem clsTwoP : ClsTwoP := by
  intro p hp G _ hp2 hG ⟨x, hx, hu⟩
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact Nat.mul_ne_zero two_ne_zero hp.out.ne_zero)
  have hc : ∀ g : G, g * x = x * g := by
    intro g
    have h1 : orderOf (g * x * g⁻¹) = 2 := by
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, hx]
    exact mul_inv_eq_iff_eq_mul.mp (hu _ h1)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG]; exact dvd_mul_left p 2)
  have hco : (orderOf y).Coprime (orderOf x) := by
    rw [hy, hx]
    exact (Nat.coprime_primes hp.out Nat.prime_two).mpr hp2
  have hord : orderOf (y * x) = p * 2 := by
    rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hc y) hco, hy, hx]
  exact isCyclic_of_orderOf_eq_card (y * x) (by rw [hord, hG, mul_comm])

end Math3.Solutions.A3

end
