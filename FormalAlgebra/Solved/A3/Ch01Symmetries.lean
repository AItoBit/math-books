/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch01Symmetries
import Mathlib.Tactic.Ring

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:grp-order-of-power"]
def GrpOrderOfPower : Prop :=
  ∀ (G : Type) [Group G], (∀ g : G, orderOf g = 18 →
      orderOf (g ^ 4) = 9 ∧ orderOf (g ^ 6) = 3 ∧ orderOf (g ^ 9) = 2 ∧ orderOf (g ^ 10) = 9) ∧
    (∀ g : G, orderOf g⁻¹ = orderOf g) ∧ ∀ g h : G, orderOf (h * g * h⁻¹) = orderOf g

 


 

@[book "exr:grp-exponent-two"]
def GrpExponentTwo : Prop :=
  (∀ (G : Type) [Group G], (∀ g : G, g ^ 2 = 1) → IsAbelian G) ∧
    Nat.card KleinFour = 4 ∧ ∀ g : KleinFour, g ^ 2 = 1

 


 

@[book "exr:grp-square-of-product"]
def GrpSquareOfProduct : Prop :=
  ∀ (G : Type) [Group G], IsAbelian G ↔ ∀ a b : G, (a * b) ^ 2 = a ^ 2 * b ^ 2

 


 

@[book "exr:grp-dihedral-reflections"]
def GrpDihedralReflections : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ k : ZMod n, orderOf (DihedralGroup.r k * DihedralGroup.sr 0 : Dihedral n) = 2) ∧
      ∀ a b : ZMod n, (DihedralGroup.r a * DihedralGroup.sr 0) *
        (DihedralGroup.r b * DihedralGroup.sr 0) = (DihedralGroup.r (a - b) : Dihedral n)

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:grp-order-of-power"]
theorem grpOrderOfPower : GrpOrderOfPower := by
  intro G _
  refine ⟨fun g hg => ?_, orderOf_inv, fun g h => MulEquiv.orderOf_eq (MulAut.conj h) g⟩
  have hfin : IsOfFinOrder g := orderOf_pos_iff.1 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(order_of_power hfin _).1, hg] <;> decide

 

@[book "exr:grp-exponent-two"]
theorem grpExponentTwo : GrpExponentTwo := by
  have := isKleinFour_kleinFour
  refine ⟨fun G _ h a b => ?_, IsKleinFour.card_four, fun g => ?_⟩
  · have hinv : ∀ x : G, x⁻¹ = x := fun x =>
      inv_eq_of_mul_eq_one_right (by rw [← sq]; exact h x)
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv, hinv]
  · rw [sq]
    calc g * g = g * g⁻¹ := by rw [IsKleinFour.inv_eq_self]
      _ = 1 := mul_inv_cancel g

 

@[book "exr:grp-square-of-product"]
theorem grpSquareOfProduct : GrpSquareOfProduct := by
  intro G _
  constructor
  · intro h a b
    rw [sq, sq, sq]
    calc a * b * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [h b a]
      _ = a * a * (b * b) := by simp only [mul_assoc]
  · intro h a b
    have h1 := h a b
    rw [sq, sq, sq] at h1
    have h2 : a * (b * a * b) = a * (a * b * b) := by simpa only [mul_assoc] using h1
    exact (mul_right_cancel (mul_left_cancel h2)).symm

 

@[book "exr:grp-dihedral-reflections"]
theorem grpDihedralReflections : GrpDihedralReflections := by
  intro n _
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · rw [DihedralGroup.r_mul_sr]
    exact DihedralGroup.orderOf_sr _
  · rw [DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr]
    congr 1
    ring

end Math3.Solutions.A3

end
