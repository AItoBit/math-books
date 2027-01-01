import Math3.A3

/-!
# Groups — formal edition

Groups describe transformations that can be composed and undone. Start with symmetries of familiar objects, then use subgroups, quotients and actions to organize the structure of larger groups.

Editorial reading guide by AItoBit Mathematics Series. Formal source by Duc-Tam Nguyen and contributors, Math 3.0, Apache 2.0. The chapter code below is a reading copy with comments removed. Follow each source link for the complete original file and its notices. Coverage follows the pinned formal corpus. Exercises outside that corpus remain to be audited.
-/

/-!
## A3 Chapter 1: Symmetries and Groups

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch01Symmetries.lean) · 29 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 1 of the volume A3 Groups. A group of the
book is a type with `Group G` in Mathlib, and an abelian group is a type with `CommGroup G`.
The book words each notion with elements. This file gives the book form where Mathlib has no
name for it, and otherwise uses the names of Mathlib: `orderOf` for the order of an element,
`Nat.card` for the order of a group, `Equiv.Perm` for the symmetric group, `DihedralGroup` for
the dihedral group, `GL` for the general linear group, `(ZMod n)ˣ` for the group of units
modulo `n` and `G ≃* H` for an isomorphism.

The dihedral group of Mathlib is given by its elements `r i` and `sr i` with `i : ZMod n`, not as
the symmetries of a polygon. The book element `r` is `r 1`, and `s` is `sr 0`.

The lemma `lem:grp-three-points` on maps of the plane that fix three points is not tied: it is
a fact of plane geometry, and the book uses it only to count the symmetries of a polygon.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Finite.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Math3.Core

 

namespace Math3.A3

open Equiv

 
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

 

@[book "def:grp-symmetry"]
def IsSymmetry (F : Set Plane) (g : Plane ≃ᵢ Plane) : Prop :=
  g '' F = F

 

@[book "def:grp-binary-operation"]
abbrev BinaryOperation (G : Type*) : Type _ :=
  G → G → G

 

@[book "def:grp-group"]
def GroupAxioms (G : Type*) [Mul G] : Prop :=
  (∀ a b c : G, a * b * c = a * (b * c)) ∧
    ∃ e : G, (∀ a : G, e * a = a ∧ a * e = a) ∧ ∀ a : G, ∃ b : G, a * b = e ∧ b * a = e

 
theorem groupAxioms_of_group (G : Type*) [Group G] : GroupAxioms G :=
  ⟨mul_assoc, 1, fun a => ⟨one_mul a, mul_one a⟩, fun a => ⟨a⁻¹, mul_inv_cancel a,
    inv_mul_cancel a⟩⟩

 
@[book "def:grp-abelian"]
def IsAbelian (G : Type*) [Mul G] : Prop :=
  ∀ a b : G, a * b = b * a

 
theorem isAbelian_of_commGroup (G : Type*) [CommGroup G] : IsAbelian G :=
  mul_comm

 

@[book "def:grp-group-order"]
noncomputable abbrev groupOrder (G : Type*) : ℕ :=
  Nat.card G

 

@[book "def:grp-cayley-table"]
def cayleyTable {G : Type*} [Mul G] {n : ℕ} (g : Fin n → G) : Matrix (Fin n) (Fin n) G :=
  fun i j => g i * g j

section Group

variable {G : Type*} [Group G]

 

@[book "prop:grp-unique-identity"]
theorem unique_identity :
    (∀ e : G, (∀ a : G, e * a = a ∧ a * e = a) → e = 1) ∧
      ∀ a b : G, a * b = 1 → b * a = 1 → b = a⁻¹ := by
  refine ⟨fun e he => ?_, fun a b hab _ => (inv_eq_of_mul_eq_one_right hab).symm⟩
  simpa using (he 1).2

 

@[book "prop:grp-cancellation"]
theorem cancellation (a b c : G) :
    (a * b = a * c → b = c) ∧ (b * a = c * a → b = c) ∧
      (∃! x : G, a * x = b) ∧ (∃! y : G, y * a = b) := by
  refine ⟨mul_left_cancel, mul_right_cancel, ⟨a⁻¹ * b, by simp, fun x hx => ?_⟩,
    ⟨b * a⁻¹, by simp, fun y hy => ?_⟩⟩
  · rw [← hx, inv_mul_cancel_left]
  · rw [← hy, mul_inv_cancel_right]

 
@[book "prop:grp-inverse-of-product"]
theorem inverse_of_product (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ ∧ a⁻¹⁻¹ = a :=
  ⟨mul_inv_rev a b, inv_inv a⟩

end Group

 

inductive Bracketing (G : Type*) where
   
  | atom : G → Bracketing G
   
  | mul : Bracketing G → Bracketing G → Bracketing G

namespace Bracketing

variable {G : Type*}

 
def eval [Mul G] : Bracketing G → G
  | atom a => a
  | mul x y => eval x * eval y

 
def factors : Bracketing G → List G
  | atom a => [a]
  | mul x y => factors x ++ factors y

 
def first : Bracketing G → G
  | atom a => a
  | mul x _ => first x

theorem factors_eq_cons (t : Bracketing G) : t.factors = t.first :: t.factors.tail := by
  induction t with
  | atom a => rfl
  | mul x y hx _ => simp only [factors, first]; rw [hx]; rfl

end Bracketing

 
def standardProduct {G : Type*} [Mul G] : G → List G → G
  | a, [] => a
  | a, b :: l => a * standardProduct b l

theorem standardProduct_append {G : Type*} [Semigroup G] (a b : G) (l m : List G) :
    standardProduct a l * standardProduct b m = standardProduct a (l ++ b :: m) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp only [standardProduct, List.cons_append, mul_assoc, ih]

 

@[book "prop:grp-general-associativity"]
theorem general_associativity {G : Type*} [Semigroup G] (t : Bracketing G) :
    t.eval = standardProduct t.first t.factors.tail := by
  induction t with
  | atom a => rfl
  | mul x y hx hy =>
    simp only [Bracketing.eval, Bracketing.first, Bracketing.factors]
    rw [hx, hy, standardProduct_append, x.factors_eq_cons, y.factors_eq_cons]
    rfl

 

@[book "def:grp-units-mod-n"]
abbrev UnitsMod (n : ℕ) : Type :=
  (ZMod n)ˣ

 
theorem isUnit_iff_coprime (n : ℕ) (a : ℕ) : IsUnit (a : ZMod n) ↔ a.Coprime n :=
  ZMod.isUnit_iff_coprime a n

 

@[book "prop:grp-units-group"]
theorem units_group (n : ℕ) [NeZero n] :
    IsAbelian (UnitsMod n) ∧ Nat.card (UnitsMod n) = n.totient :=
  ⟨mul_comm, by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]⟩

 

@[book "def:grp-general-linear"]
abbrev GeneralLinear (n : ℕ) (F : Type*) [Field F] : Type _ :=
  GL (Fin n) F

 

@[book "def:grp-klein-four"]
abbrev KleinFour : Type :=
  Multiplicative (ZMod 2 × ZMod 2)

 
theorem isKleinFour_kleinFour : IsKleinFour KleinFour :=
  inferInstance

 

@[book "def:grp-dihedral"]
abbrev Dihedral (n : ℕ) : Type :=
  DihedralGroup n

open DihedralGroup in
 

@[book "thm:grp-dihedral-elements"]
theorem dihedral_elements (n : ℕ) :
    Nat.card (Dihedral n) = 2 * n ∧
      ∀ g : Dihedral n, ∃ k : ZMod n, g = r k ∨ g = r k * sr 0 := by
  refine ⟨nat_card, fun g => ?_⟩
  cases g with
  | r i => exact ⟨i, Or.inl rfl⟩
  | sr i => exact ⟨-i, Or.inr (by rw [r_mul_sr, zero_sub, neg_neg])⟩

open DihedralGroup in
 

@[book "prop:grp-dihedral-relations"]
theorem dihedral_relations (n : ℕ) :
    (r 1 : Dihedral n) ^ n = 1 ∧ (sr 0 : Dihedral n) ^ 2 = 1 ∧
      sr 0 * r 1 * sr 0 = (r 1 : Dihedral n)⁻¹ ∧
      (∀ k : ZMod n, (sr 0 : Dihedral n) * r k = r (-k) * sr 0) ∧
      ∀ k : ZMod n, ((r k : Dihedral n) * sr 0)⁻¹ = r k * sr 0 := by
  refine ⟨r_one_pow_n, by rw [sq, sr_mul_self], ?_, fun k => ?_, fun k => ?_⟩
  · rw [sr_mul_r, sr_mul_sr, inv_r]
    simp
  · rw [sr_mul_r, r_mul_sr]
    simp
  · rw [r_mul_sr]
    exact inv_eq_of_mul_eq_one_right (sr_mul_self _)

 

@[book "def:grp-symmetric-group"]
abbrev SymmetricGroup (X : Type*) : Type _ :=
  Perm X

 
@[book "prop:grp-symmetric-order"]
theorem symmetric_order (n : ℕ) : Nat.card (SymmetricGroup (Fin n)) = n.factorial := by
  rw [Nat.card_perm, Nat.card_fin]

section Order

variable {G : Type*} [Group G]

 

@[book "prop:grp-exponent-laws"]
theorem exponent_laws (g h : G) (m n : ℤ) :
    g ^ m * g ^ n = g ^ (m + n) ∧ (g ^ m) ^ n = g ^ (m * n) ∧ (g ^ n)⁻¹ = g ^ (-n) ∧
      (g * h = h * g → (g * h) ^ n = g ^ n * h ^ n) :=
  ⟨(zpow_add g m n).symm, (zpow_mul g m n).symm, (zpow_neg g n).symm,
    fun hgh => Commute.mul_zpow hgh n⟩

 

@[book "def:grp-order-of-element"]
noncomputable abbrev ord (g : G) : ℕ :=
  orderOf g

 
theorem ord_pos_iff (g : G) : 0 < ord g ↔ IsOfFinOrder g :=
  orderOf_pos_iff

 

@[book "prop:grp-order-divides"]
theorem order_divides (g : G) (k a b : ℤ) :
    (g ^ k = 1 ↔ (orderOf g : ℤ) ∣ k) ∧ (g ^ a = g ^ b ↔ a ≡ b [ZMOD orderOf g]) :=
  ⟨orderOf_dvd_iff_zpow_eq_one.symm, zpow_eq_zpow_iff_modEq⟩

 

@[book "prop:grp-finite-order"]
theorem finite_order [Finite G] (g : G) : IsOfFinOrder g ∧ orderOf g ≤ Nat.card G :=
  ⟨isOfFinOrder_of_finite g, orderOf_le_card⟩

 

theorem order_of_power {g : G} (hg : IsOfFinOrder g) (k : ℕ) :
    orderOf (g ^ k) = orderOf g / Nat.gcd (orderOf g) k ∧
      (orderOf (g ^ k) = orderOf g ↔ Nat.Coprime (orderOf g) k) := by
  have h := hg.orderOf_pow g k
  refine ⟨h, ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · have hpos := hg.orderOf_pos
    rw [h] at hk
    have hd : Nat.gcd (orderOf g) k ∣ orderOf g := Nat.gcd_dvd_left _ _
    have hdpos : 0 < Nat.gcd (orderOf g) k := Nat.gcd_pos_of_pos_left _ hpos
    have := Nat.div_mul_cancel hd
    rw [hk] at this
    exact (Nat.eq_of_mul_eq_mul_left hpos (by rw [this, mul_one])).symm
  · rw [h, hk.gcd_eq_one, Nat.div_one]

 

@[book "prop:grp-order-of-power"]
theorem order_of_zpower {g : G} (hg : IsOfFinOrder g) (k : ℤ) :
    orderOf (g ^ k) = orderOf g / Nat.gcd (orderOf g) k.natAbs ∧
      (orderOf (g ^ k) = orderOf g ↔ Nat.Coprime (orderOf g) k.natAbs) := by
  rw [← orderOf_pow_natAbs]
  exact order_of_power hg k.natAbs

end Order

 

@[book "prop:grp-permutation-order"]
theorem permutation_order {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    orderOf σ = σ.cycleType.lcm :=
  (Perm.lcm_cycleType σ).symm

 

@[book "def:grp-isomorphism"]
abbrev Isomorphism (G H : Type*) [Group G] [Group H] : Type _ :=
  G ≃* H

section Iso

variable {G H : Type*} [Group G] [Group H]

 

@[book "prop:grp-isomorphism-basics"]
theorem isomorphism_basics (φ : Isomorphism G H) :
    φ 1 = 1 ∧ (∀ g : G, φ g⁻¹ = (φ g)⁻¹) ∧ (∀ (g : G) (n : ℤ), φ (g ^ n) = φ g ^ n) ∧
      ∀ h : H, φ (φ.symm h) = h :=
  ⟨map_one φ, map_inv φ, map_zpow φ, φ.apply_symm_apply⟩

 

@[book "prop:grp-isomorphism-invariants"]
theorem isomorphism_invariants (φ : Isomorphism G H) (n : ℕ) :
    Nat.card G = Nat.card H ∧ (IsAbelian G ↔ IsAbelian H) ∧
      Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n} := by
  refine ⟨Nat.card_congr φ.toEquiv, ⟨fun hG a b => ?_, fun hH a b => ?_⟩, ?_⟩
  · apply φ.symm.injective
    rw [map_mul, map_mul, hG]
  · apply φ.injective
    rw [map_mul, map_mul, hH]
  · exact Nat.card_congr (φ.toEquiv.subtypeEquiv fun g => by
      rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq])

end Iso

end Math3.A3
```
-/

/-!
## A3 Chapter 2: Subgroups and Cosets

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch02SubgroupsCosets.lean) · 30 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 2 of the volume A3 Groups. A subgroup of
the book is a set with three closure rules. Mathlib bundles it as `Subgroup G`, and the module
proves that the two agree. Otherwise it uses the names of Mathlib: `Subgroup.closure` for the
subgroup generated by a set, `Subgroup.zpowers` for a cyclic subgroup, `IsCyclic` for a cyclic
group, `a • (H : Set G)` for a left coset, `Subgroup.index` for the index, `Subgroup.relIndex`
for the index `[H : K]` of `K` in `H`, and `QuaternionGroup 2` for the quaternion group `Q₈`.

Two statements of the chapter are not tied. The proposition `prop:cos-a4-no-six` is a fact about
the twelve elements of `A₄`, and the product formula `prop:cos-product-formula` counts the
products `hk` by their fibres, which needs more counting than the chapter does.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Order.Preorder.Finite
import Math3.A3.Ch01Symmetries

 

namespace Math3.A3

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

 

@[book "def:cos-subgroup"]
def IsSubgroup (H : Set G) : Prop :=
  1 ∈ H ∧ (∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) ∧ ∀ a ∈ H, a⁻¹ ∈ H

 
theorem isSubgroup_iff (H : Set G) : IsSubgroup H ↔ ∃ K : Subgroup G, (K : Set G) = H := by
  constructor
  · rintro ⟨h1, hmul, hinv⟩
    let K : Subgroup G :=
      { carrier := H, one_mem' := h1, mul_mem' := fun ha hb => hmul _ ha _ hb,
        inv_mem' := fun ha => hinv _ ha }
    exact ⟨K, rfl⟩
  · rintro ⟨K, rfl⟩
    exact ⟨K.one_mem, fun a ha b hb => K.mul_mem ha hb, fun a ha => K.inv_mem ha⟩

 

@[book "prop:cos-subgroup-test"]
theorem subgroup_test (H : Set G) :
    IsSubgroup H ↔ H.Nonempty ∧ ∀ a ∈ H, ∀ b ∈ H, a * b⁻¹ ∈ H := by
  constructor
  · rintro ⟨h1, hmul, hinv⟩
    exact ⟨⟨1, h1⟩, fun a ha b hb => hmul a ha _ (hinv b hb)⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    have h1 : (1 : G) ∈ H := by simpa using h x hx x hx
    have hinv : ∀ a ∈ H, a⁻¹ ∈ H := fun a ha => by simpa using h 1 h1 a ha
    refine ⟨h1, fun a ha b hb => ?_, hinv⟩
    simpa using h a ha b⁻¹ (hinv b hb)

 
theorem pow_succ_mem_of_mul_closed {H : Set G} (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) {a : G}
    (ha : a ∈ H) (n : ℕ) : a ^ (n + 1) ∈ H := by
  induction n with
  | zero => simpa using ha
  | succ n ih => rw [pow_succ]; exact hmul _ ih _ ha

 

@[book "prop:cos-finite-subgroup"]
theorem finite_subgroup_test {H : Set G} (hfin : H.Finite) (hne : H.Nonempty) :
    IsSubgroup H ↔ ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
  refine ⟨fun h => h.2.1, fun hmul => ?_⟩
  have hinv : ∀ a ∈ H, a⁻¹ ∈ H := by
    intro a ha
    obtain ⟨m, n, hmn, he⟩ := hfin.exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => a ^ (n + 1)) (pow_succ_mem_of_mul_closed hmul ha)
    have hk : a ^ (n - m) = 1 := by
      have : a ^ (m + 1) * a ^ (n - m) = a ^ (m + 1) := by
        rw [← pow_add, show m + 1 + (n - m) = n + 1 by omega]
        exact he.symm
      exact mul_eq_left.mp this
    have hinv' : a⁻¹ = a ^ (2 * (n - m) - 2 + 1) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      rw [← pow_succ, show 2 * (n - m) - 2 + 1 + 1 = (n - m) * 2 by omega, pow_mul, hk,
        one_pow]
    rw [hinv']
    exact pow_succ_mem_of_mul_closed hmul ha _
  obtain ⟨x, hx⟩ := hne
  have h1 : (1 : G) ∈ H := by simpa using hmul x hx _ (hinv x hx)
  exact ⟨h1, hmul, hinv⟩

 

@[book "prop:cos-intersection"]
theorem intersection_subgroups {ι : Type*} [Nonempty ι] (H : ι → Set G)
    (hH : ∀ i, IsSubgroup (H i)) : IsSubgroup (⋂ i, H i) := by
  refine ⟨Set.mem_iInter.2 fun i => (hH i).1, fun a ha b hb => ?_, fun a ha => ?_⟩
  · rw [Set.mem_iInter] at ha hb ⊢
    exact fun i => (hH i).2.1 a (ha i) b (hb i)
  · rw [Set.mem_iInter] at ha ⊢
    exact fun i => (hH i).2.2 a (ha i)

 

@[book "def:cos-generated"]
abbrev generated (S : Set G) : Subgroup G :=
  closure S

 
theorem generated_eq_sInf (S : Set G) : generated S = sInf {K : Subgroup G | S ⊆ K} :=
  rfl

 

@[book "prop:cos-words"]
theorem mem_generated_iff_words (S : Set G) (x : G) :
    x ∈ generated S ↔ ∃ l : List G, (∀ y ∈ l, y ∈ S ∨ y⁻¹ ∈ S) ∧ l.prod = x := by
  constructor
  · intro hx
    rw [← mem_toSubmonoid, closure_toSubmonoid] at hx
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    exact ⟨l, fun y hy => hl y hy, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    refine (closure S).list_prod_mem fun y hy => ?_
    rcases hl y hy with h | h
    · exact subset_closure h
    · simpa using (closure S).inv_mem (subset_closure h)

 

@[book "def:cos-cyclic"]
abbrev cyclicSubgroup (g : G) : Subgroup G :=
  zpowers g

 

@[book "def:cos-cyclic"]
abbrev IsCyclicGroup (G : Type*) [Group G] : Prop :=
  IsCyclic G

 
theorem isCyclicGroup_iff : IsCyclicGroup G ↔ ∃ g : G, cyclicSubgroup g = ⊤ :=
  isCyclic_iff_exists_zpowers_eq_top

 

@[book "prop:cos-cyclic-order"]
theorem cyclic_order (g : G) :
    Nat.card (cyclicSubgroup g) = orderOf g ∧
      (¬IsOfFinOrder g → Function.Injective (fun k : ℤ => g ^ k) ∧ Infinite (cyclicSubgroup g))
    := by
  refine ⟨Nat.card_zpowers g, fun hg => ?_⟩
  have hinj := injective_zpow_iff_not_isOfFinOrder.2 hg
  refine ⟨hinj, Infinite.of_injective (fun k : ℤ => (⟨g ^ k, k, rfl⟩ : zpowers g)) ?_⟩
  intro a b hab
  exact hinj (congrArg Subtype.val hab)

 

@[book "thm:cos-subgroups-of-z"]
theorem subgroups_of_int (H : AddSubgroup ℤ) :
    ∃! n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨⟨a, ha⟩, hgen⟩ := H.isAddCyclic
  have hH : H = AddSubgroup.zmultiples a := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    · obtain ⟨k, rfl⟩ := hx
      exact H.zsmul_mem ha k
  refine ⟨a.natAbs, hH.trans (Int.zmultiples_natAbs a).symm,
    fun m (hm : H = AddSubgroup.zmultiples (m : ℤ)) => ?_⟩
  have h1 : (m : ℤ) ∈ AddSubgroup.zmultiples (a.natAbs : ℤ) := by
    rw [Int.zmultiples_natAbs, ← hH, hm]
    exact AddSubgroup.mem_zmultiples _
  have h2 : (a.natAbs : ℤ) ∈ AddSubgroup.zmultiples (m : ℤ) := by
    rw [← hm, hH, ← Int.zmultiples_natAbs]
    exact AddSubgroup.mem_zmultiples _
  rw [Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at h1 h2
  exact Nat.dvd_antisymm h2 h1

 

@[book "thm:cos-cyclic-subgroups"]
theorem cyclic_subgroups [Finite G] {g : G} (hg : zpowers g = ⊤) :
    (∀ H : Subgroup G, IsCyclic H ∧ Nat.card H ∣ Nat.card G) ∧
      ∀ d, d ∣ Nat.card G → ∀ H : Subgroup G,
        Nat.card H = d ↔ H = zpowers (g ^ (Nat.card G / d)) := by
  have hcyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, hg⟩
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
  refine ⟨fun H => ⟨inferInstance, card_subgroup_dvd_card H⟩, fun d hd H => ?_⟩
  have hcard : Nat.card (zpowers (g ^ (Nat.card G / d))) = d := by
    rw [Nat.card_zpowers, ← hord]
    exact orderOf_pow_orderOf_div (by rw [hord]; exact Nat.card_pos.ne') (hord ▸ hd)
  constructor
  · intro hH
    exact (IsCyclic.subgroup_eq_iff_card_eq).2 (hH.trans hcard.symm)
  · rintro rfl
    exact hcard

 

@[book "cor:cos-generators"]
theorem cyclic_generators [Finite G] {g : G} (hg : zpowers g = ⊤) (k : ℕ) :
    zpowers (g ^ k) = ⊤ ↔ (Nat.card G).Coprime k := by
  have hord : orderOf g = Nat.card G := orderOf_eq_card_of_zpowers_eq_top hg
  have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
  rw [← card_eq_iff_eq_top, Nat.card_zpowers, ← hord]
  exact (order_of_power hfin k).2

 

@[book "cor:cos-generators"]
theorem card_generators [Fintype G] [IsCyclic G] :
    (Finset.univ.filter fun x : G => orderOf x = Fintype.card G).card =
      (Fintype.card G).totient := by
  classical
  exact IsCyclic.card_orderOf_eq_totient dvd_rfl

 

@[book "prop:cos-phi-sum"]
theorem phi_sum (n : ℕ) : ∑ d ∈ n.divisors, d.totient = n :=
  Nat.sum_totient n

 

@[book "def:cos-cayley-graph"]
def cayleyGraph (S : Set G) : Digraph G where
  Adj x y := ∃ s ∈ S, y = x * s

 

theorem cayley_eqvGen_iff (S : Set G) (x y : G) :
    Relation.EqvGen (cayleyGraph S).Adj x y ↔ x⁻¹ * y ∈ generated S := by
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨s, hs, rfl⟩ := hab
      simpa using subset_closure hs
    | refl a => simp
    | symm a b _ ih => simpa using (closure S).inv_mem ih
    | trans a b c _ _ ih1 ih2 =>
      simpa [mul_assoc] using (closure S).mul_mem ih1 ih2
  · intro h
    have key : ∀ z ∈ generated S, ∀ w : G, Relation.EqvGen (cayleyGraph S).Adj w (w * z) := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem s hs => exact fun w => Relation.EqvGen.rel _ _ ⟨s, hs, rfl⟩
      | one => exact fun w => by simpa using Relation.EqvGen.refl w
      | mul a b _ _ ha hb =>
        exact fun w => (ha w).trans _ _ _ (by simpa [mul_assoc] using hb (w * a))
      | inv a _ ha =>
        exact fun w => by simpa using (ha (w * a⁻¹)).symm
    simpa using key _ h x

 

@[book "prop:cos-cayley-connected"]
theorem cayley_connected (S : Set G) :
    (∀ x y : G, Relation.EqvGen (cayleyGraph S).Adj x y) ↔ generated S = ⊤ := by
  simp_rw [cayley_eqvGen_iff]
  constructor
  · intro h
    rw [eq_top_iff]
    intro y _
    simpa using h 1 y
  · intro h x y
    rw [h]
    exact mem_top _

 

@[book "def:cos-quaternion"]
abbrev Quaternion8 : Type :=
  QuaternionGroup 2

 
theorem card_quaternion8 : Nat.card Quaternion8 = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

 

@[book "def:cos-left-coset"]
abbrev leftCoset (g : G) (H : Subgroup G) : Set G :=
  g • (H : Set G)

 

@[book "def:cos-left-coset"]
abbrev rightCoset (H : Subgroup G) (g : G) : Set G :=
  MulOpposite.op g • (H : Set G)

 

@[book "prop:cos-cosets-partition"]
theorem cosets_partition (H : Subgroup G) :
    Equivalence (fun a b : G => a⁻¹ * b ∈ H) ∧ (∀ a : G, {b | a⁻¹ * b ∈ H} = leftCoset a H) ∧
      (∀ a : G, a ∈ leftCoset a H) ∧
      (∀ a b : G, leftCoset a H = leftCoset b H ∨ Disjoint (leftCoset a H) (leftCoset b H)) ∧
      ∀ a b : G, (leftCoset a H = leftCoset b H ↔ a⁻¹ * b ∈ H) ∧ (b ∈ leftCoset a H ↔ a⁻¹ * b ∈ H)
    := by
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a b => ⟨leftCoset_eq_iff H,
    mem_leftCoset_iff a⟩⟩
  · simp_rw [← QuotientGroup.leftRel_apply]
    exact (QuotientGroup.leftRel H).iseqv
  · ext b
    exact (mem_leftCoset_iff a).symm
  · rw [mem_leftCoset_iff, inv_mul_cancel]
    exact H.one_mem
  · by_cases h : a⁻¹ * b ∈ H
    · exact Or.inl ((leftCoset_eq_iff H).2 h)
    · refine Or.inr (Set.disjoint_left.2 fun x hxa hxb => h ?_)
      rw [mem_leftCoset_iff] at hxa hxb
      simpa [mul_assoc] using H.mul_mem hxa (H.inv_mem hxb)

 

@[book "prop:cos-coset-size"]
theorem coset_size (H : Subgroup G) (g : G) :
    Function.Bijective
        (fun h : H => (⟨g * h, Set.smul_mem_smul_set h.2⟩ : leftCoset g H)) ∧
      Nat.card (leftCoset g H) = Nat.card H := by
  have hbij : Function.Bijective
      (fun h : H => (⟨g * h, Set.smul_mem_smul_set h.2⟩ : leftCoset g H)) := by
    refine ⟨fun a b hab => ?_, fun ⟨x, hx⟩ => ?_⟩
    · exact Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
    · obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.1 hx
      exact ⟨⟨h, hh⟩, Subtype.ext rfl⟩
  exact ⟨hbij, (Nat.card_congr (Equiv.ofBijective _ hbij)).symm⟩

 

@[book "def:cos-index"]
noncomputable abbrev index (H : Subgroup G) : ℕ :=
  H.index

 

@[book "thm:cos-lagrange"]
theorem lagrange (H : Subgroup G) :
    Nat.card G = index H * Nat.card H ∧ Nat.card H ∣ Nat.card G ∧ index H ∣ Nat.card G :=
  ⟨H.index_mul_card.symm, card_subgroup_dvd_card H, H.index_dvd_card⟩

 

@[book "cor:cos-order-divides"]
theorem order_dvd_card (g : G) : orderOf g ∣ Nat.card G ∧ g ^ Nat.card G = 1 :=
  ⟨orderOf_dvd_natCard g, pow_card_eq_one'⟩

 

@[book "cor:cos-prime-order"]
theorem prime_order {p : ℕ} [hp : Fact p.Prime] (h : Nat.card G = p) :
    IsCyclic G ∧ (∀ g : G, g ≠ 1 → zpowers g = ⊤) ∧
      Nonempty (G ≃* Multiplicative (ZMod p)) := by
  refine ⟨isCyclic_of_prime_card h, fun g hg => zpowers_eq_top_of_prime_card h hg, ?_⟩
  exact ⟨mulEquivOfPrimeCardEq h (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card])⟩

 

@[book "cor:cos-euler"]
theorem euler (a n : ℕ) :
    (a.Coprime n → a ^ n.totient ≡ 1 [MOD n]) ∧
      ∀ p : ℕ, p.Prime → ¬p ∣ a → a ^ (p - 1) ≡ 1 [MOD p] := by
  refine ⟨Nat.ModEq.pow_totient, fun p hp hpa => ?_⟩
  rw [← Nat.totient_prime hp]
  exact Nat.ModEq.pow_totient (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa))

 

@[book "lem:cos-index-two-squares"]
theorem index_two_squares {H : Subgroup G} (h : index H = 2) (g : G) : g ^ 2 ∈ H :=
  H.sq_mem_of_index_two h g

 

@[book "prop:cos-index-tower"]
theorem index_tower {H K : Subgroup G} (hKH : K ≤ H) :
    index K = index H * K.relIndex H :=
  (relIndex_mul_index hKH).symm.trans (mul_comm _ _)

 

@[book "def:cos-subgroup-lattice"]
abbrev SubgroupLattice (G : Type*) [Group G] : Type _ :=
  Subgroup G

 
theorem subgroupLattice_le_iff (H K : SubgroupLattice G) : H ≤ K ↔ (H : Set G) ⊆ K :=
  Iff.rfl

end Math3.A3
```
-/

/-!
## A3 Chapter 3: Homomorphisms and Quotients

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch03HomomorphismsQuotients.lean) · 31 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 3 of the volume A3 Groups. It uses the
names of Mathlib: `G →* H` for a homomorphism, `MonoidHom.ker` and `MonoidHom.range` for the
kernel and the image, `MulAut G` for the automorphism group, `MulAut.conj` for conjugation,
`Subgroup.center` for the center, `Subgroup.Normal` for a normal subgroup, `G ⧸ N` for the
quotient group, `QuotientGroup.lift` for the map out of a quotient, `commutator G` for the
commutator subgroup and `Group.Abelianization G` for the abelianization.

A normal subgroup of the book is a subgroup with `gNg⁻¹ = N` for every `g`. The module proves
that this agrees with `Subgroup.Normal`. In Mathlib the automorphisms of the additive group
`ℤ/n` form the group `MulAut (Multiplicative (ZMod n))`, and the module states the
isomorphism of `prop:hom-aut-cyclic` with this group.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Math3.A3.Ch02SubgroupsCosets

 

namespace Math3.A3

open scoped Pointwise commutatorElement

variable {G G₁ G₂ : Type*} [Group G] [Group G₁] [Group G₂]

 

@[book "def:hom-homomorphism"]
abbrev Homomorphism (G G₁ : Type*) [Group G] [Group G₁] : Type _ :=
  G →* G₁

 
theorem exists_homomorphism_iff (f : G → G₁) :
    (∃ φ : Homomorphism G G₁, ⇑φ = f) ↔ ∀ a b, f (a * b) = f a * f b := by
  constructor
  · rintro ⟨φ, rfl⟩ a b
    exact map_mul φ a b
  · intro h
    exact ⟨MonoidHom.mk' f h, rfl⟩

 

@[book "prop:hom-basic"]
theorem hom_basic (φ : G →* G₁) :
    φ 1 = 1 ∧ (∀ g, φ g⁻¹ = (φ g)⁻¹) ∧ (∀ (g : G) (k : ℤ), φ (g ^ k) = φ g ^ k) ∧
      (∀ g, orderOf (φ g) ∣ orderOf g) ∧ ∀ ψ : G₁ →* G₂, ∃ χ : G →* G₂, ⇑χ = ψ ∘ φ :=
  ⟨map_one φ, map_inv φ, map_zpow φ, orderOf_map_dvd φ, fun ψ => ⟨ψ.comp φ, rfl⟩⟩

 

@[book "def:hom-kernel"]
abbrev kernel (φ : G →* G₁) : Subgroup G :=
  φ.ker

 

@[book "def:hom-kernel"]
abbrev imageHom (φ : G →* G₁) : Subgroup G₁ :=
  φ.range

 

@[book "prop:hom-kernel-image"]
theorem kernel_image (φ : G →* G₁) :
    IsSubgroup {g : G | φ g = 1} ∧ IsSubgroup (Set.range φ) := by
  rw [isSubgroup_iff, isSubgroup_iff]
  refine ⟨⟨kernel φ, ?_⟩, ⟨imageHom φ, φ.coe_range⟩⟩
  ext g
  exact MonoidHom.mem_ker

 

@[book "prop:hom-injective-kernel"]
theorem injective_kernel (φ : G →* G₁) :
    (∀ a b, φ a = φ b ↔ a⁻¹ * b ∈ φ.ker) ∧ (∀ a, φ ⁻¹' {φ a} = a • (φ.ker : Set G)) ∧
      (Function.Injective φ ↔ φ.ker = ⊥) := by
  have h1 : ∀ a b, φ a = φ b ↔ a⁻¹ * b ∈ φ.ker := by
    intro a b
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
  refine ⟨h1, fun a => ?_, (MonoidHom.ker_eq_bot_iff φ).symm⟩
  ext b
  rw [mem_leftCoset_iff, SetLike.mem_coe, ← h1, Set.mem_preimage, Set.mem_singleton_iff]
  exact eq_comm

 

@[book "def:hom-automorphism"]
abbrev Automorphism (G : Type*) [Group G] : Type _ :=
  MulAut G

 
theorem automorphism_mul_apply (σ τ : Automorphism G) (x : G) : (σ * τ) x = σ (τ x) :=
  rfl

 

@[book "prop:hom-aut-cyclic"]
theorem aut_cyclic (n : ℕ) :
    ∃ e : UnitsMod n ≃* MulAut (Multiplicative (ZMod n)), ∀ (k : UnitsMod n) (x : ZMod n),
      e k (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((k : ZMod n) * x) := by
  refine ⟨((MulAutMultiplicative (G := ZMod n)).trans
    (AddEquiv.toMultiplicative (ZMod.AddAutEquivUnits n))).symm, fun k x => ?_⟩
  rfl

 

@[book "def:hom-conjugation"]
abbrev conjugation (g : G) : MulAut G :=
  MulAut.conj g

 
theorem conjugation_apply (g x : G) : conjugation g x = g * x * g⁻¹ :=
  MulAut.conj_apply g x

 

@[book "def:hom-conjugation"]
def AreConjugate (x y : G) : Prop :=
  ∃ g : G, y = g * x * g⁻¹

 
theorem areConjugate_iff_isConj (x y : G) : AreConjugate x y ↔ IsConj x y := by
  rw [isConj_iff]
  exact exists_congr fun g => eq_comm

 

@[book "def:hom-center"]
abbrev center (G : Type*) [Group G] : Subgroup G :=
  Subgroup.center G

 
theorem mem_center_iff' (z : G) : z ∈ center G ↔ ∀ g, z * g = g * z := by
  rw [Subgroup.mem_center_iff]
  exact forall_congr' fun g => eq_comm

 

@[book "def:hom-normal"]
def IsNormal (N : Subgroup G) : Prop :=
  ∀ g : G, (fun n => g * n * g⁻¹) '' (N : Set G) = N

 
theorem isNormal_iff (N : Subgroup G) : IsNormal N ↔ N.Normal := by
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    rw [← SetLike.mem_coe, ← h g]
    exact ⟨n, hn, rfl⟩
  · intro hN g
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hN.conj_mem n hn g
    · intro hx
      exact ⟨g⁻¹ * x * g, by simpa using hN.conj_mem x hx g⁻¹, by simp [mul_assoc]⟩

 

@[book "prop:hom-normal-test"]
theorem normal_test (N : Subgroup G) :
    ((∀ g : G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ↔ IsNormal N) ∧
      (IsNormal N ↔ ∀ g : G, g • (N : Set G) = MulOpposite.op g • (N : Set G)) ∧
      ((∀ g : G, g • (N : Set G) = MulOpposite.op g • (N : Set G)) ↔
        ∀ g : G, ∃ g' : G, g • (N : Set G) = MulOpposite.op g' • (N : Set G)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isNormal_iff]
    exact ⟨fun h => ⟨fun n hn g => h g n hn⟩, fun h g n hn => h.conj_mem n hn g⟩
  · rw [isNormal_iff]
    exact normal_iff_eq_cosets N
  · refine ⟨fun h g => ⟨g, h g⟩, fun h g => ?_⟩
    obtain ⟨g', hg'⟩ := h g
    have hg : g ∈ MulOpposite.op g' • (N : Set G) := by
      rw [← hg', mem_leftCoset_iff, inv_mul_cancel]
      exact N.one_mem
    rw [mem_rightCoset_iff] at hg
    rw [hg', (rightCoset_eq_iff N).2 hg]

 

@[book "prop:hom-kernel-normal"]
theorem kernel_normal (φ : G →* G₁) : φ.ker.Normal :=
  inferInstance

 
@[book "prop:hom-index-two"]
theorem index_two_normal {N : Subgroup G} (h : N.index = 2) : N.Normal :=
  Subgroup.normal_of_index_eq_two h

 

@[book "prop:hom-quotient-group"]
theorem coset_mul_well_defined_iff (N : Subgroup G) :
    (∀ a a' b b' : G, a • (N : Set G) = a' • (N : Set G) → b • (N : Set G) = b' • (N : Set G) →
        (a * b) • (N : Set G) = (a' * b') • (N : Set G)) ↔ N.Normal := by
  simp_rw [leftCoset_eq_iff]
  constructor
  · intro h
    refine ⟨fun n hn g => ?_⟩
    have := h 1 n g⁻¹ g⁻¹ (by simpa using hn) (by simp)
    simpa [mul_assoc] using this
  · intro hN a a' b b' ha hb
    have h2 := N.mul_mem (hN.conj_mem _ ha b⁻¹) hb
    simpa [mul_assoc] using h2

 

@[book "prop:hom-quotient-group"]
theorem quotient_group (N : Subgroup G) [N.Normal] :
    ((1 : G) : G ⧸ N) = 1 ∧ (∀ a b : G, ((a * b : G) : G ⧸ N) = a * b) ∧
      (∀ a : G, ((a⁻¹ : G) : G ⧸ N) = (a : G ⧸ N)⁻¹) ∧ Nat.card (G ⧸ N) = N.index ∧
      Nat.card G = Nat.card (G ⧸ N) * Nat.card N :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, rfl, N.card_eq_card_quotient_mul_card_subgroup⟩

 

@[book "def:hom-quotient-group"]
abbrev QuotGroup (N : Subgroup G) : Type _ :=
  G ⧸ N

 

@[book "def:hom-quotient-group"]
abbrev quotientMap (N : Subgroup G) [N.Normal] : G →* QuotGroup N :=
  QuotientGroup.mk' N

 
theorem quotientMap_apply (N : Subgroup G) [N.Normal] (a : G) :
    quotientMap N a = (a : G ⧸ N) :=
  rfl

 

@[book "prop:hom-universal"]
theorem universal (N : Subgroup G) [N.Normal] (φ : G →* G₁) (hN : N ≤ φ.ker) :
    (∃! ψ : G ⧸ N →* G₁, ∀ a : G, ψ a = φ a) ∧
      (QuotientGroup.lift N φ hN).range = φ.range ∧
      (QuotientGroup.lift N φ hN).ker = φ.ker.map (QuotientGroup.mk' N) := by
  refine ⟨⟨QuotientGroup.lift N φ hN, fun a => rfl, fun ψ hψ => ?_⟩, ?_, ?_⟩
  · exact MonoidHom.ext fun x => QuotientGroup.induction_on x fun a => hψ a
  · ext y
    rw [MonoidHom.mem_range, MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  · rw [QuotientGroup.ker_lift]

 

@[book "thm:hom-first-isomorphism"]
theorem first_isomorphism (φ : G →* G₁) :
    ∃ e : G ⧸ φ.ker ≃* φ.range, ∀ a : G, (e a : G₁) = φ a :=
  ⟨QuotientGroup.quotientKerEquivRange φ, fun _ => rfl⟩

 

@[book "thm:hom-second-isomorphism"]
theorem second_isomorphism (H N : Subgroup G) [N.Normal] :
    ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * N ∧ (N.subgroupOf (H ⊔ N)).Normal ∧
      (N.subgroupOf H).Normal ∧
      Nonempty ((H ⊔ N : Subgroup G) ⧸ N.subgroupOf (H ⊔ N) ≃* H ⧸ N.subgroupOf H) :=
  ⟨Subgroup.mul_normal H N, inferInstance, inferInstance,
    ⟨(QuotientGroup.quotientInfEquivProdNormalQuotient H N).symm⟩⟩

 

@[book "thm:hom-third-isomorphism"]
theorem third_isomorphism (K N : Subgroup G) [K.Normal] [N.Normal] (h : K ≤ N) :
    (N.map (QuotientGroup.mk' K)).Normal ∧
      Nonempty ((G ⧸ K) ⧸ N.map (QuotientGroup.mk' K) ≃* G ⧸ N) :=
  ⟨inferInstance, ⟨QuotientGroup.quotientQuotientEquivQuotient K N h⟩⟩

 

@[book "thm:hom-correspondence"]
theorem correspondence (N : Subgroup G) [N.Normal] :
    (∃ e : Subgroup (G ⧸ N) ≃o Set.Ici N,
        ∀ L, (e L : Subgroup G) = L.comap (QuotientGroup.mk' N)) ∧
      (∀ H : Subgroup G, N ≤ H → (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H) ∧
      (∀ L : Subgroup (G ⧸ N), (L.comap (QuotientGroup.mk' N)).map (QuotientGroup.mk' N) = L) ∧
      (∀ H : Subgroup G, N ≤ H → (H.map (QuotientGroup.mk' N)).index = H.index) ∧
      ∀ H : Subgroup G, N ≤ H → (H.Normal ↔ (H.map (QuotientGroup.mk' N)).Normal) := by
  have hcm : ∀ H : Subgroup G, N ≤ H →
      (H.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = H := fun H hH => by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hH]
  refine ⟨⟨QuotientGroup.comapMk'OrderIso N, fun L => rfl⟩, hcm,
    fun L => Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) L,
    fun H hH => H.index_map_eq (QuotientGroup.mk'_surjective N) (by rwa [QuotientGroup.ker_mk']),
    fun H hH => ⟨fun h => h.map _ (QuotientGroup.mk'_surjective N), fun h => ?_⟩⟩
  have h2 := h.comap (QuotientGroup.mk' N)
  rwa [hcm H hH] at h2

 

@[book "def:hom-commutator-subgroup"]
abbrev commutatorOf (a b : G) : G :=
  ⁅a, b⁆

 
theorem commutatorOf_eq (a b : G) : commutatorOf a b = a * b * a⁻¹ * b⁻¹ :=
  commutatorElement_def a b

 

@[book "def:hom-commutator-subgroup"]
abbrev commutatorSubgroup (G : Type*) [Group G] : Subgroup G :=
  commutator G

 
theorem commutatorSubgroup_eq_closure :
    commutatorSubgroup G = Subgroup.closure {g | ∃ a b : G, ⁅a, b⁆ = g} :=
  commutator_eq_closure G

 

@[book "def:hom-commutator-subgroup"]
abbrev AbelianizationOf (G : Type*) [Group G] : Type _ :=
  Group.Abelianization G

 
theorem abelianizationOf_eq : AbelianizationOf G = (G ⧸ commutator G) :=
  rfl

 

@[book "prop:hom-abelianization"]
theorem abelianization_normal :
    (commutator G).Normal ∧ IsMulCommutative (G ⧸ commutator G) :=
  ⟨inferInstance, Subgroup.Normal.quotient_commutative_iff_commutator_le.2 le_rfl⟩

 

@[book "prop:hom-abelianization"]
theorem quotient_abelian_iff (N : Subgroup G) [N.Normal] :
    IsMulCommutative (G ⧸ N) ↔ commutator G ≤ N :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le

 

@[book "prop:hom-abelianization"]
theorem abelianization_universal {A : Type*} [Group A] [IsMulCommutative A] (φ : G →* A) :
    ∃! ψ : Group.Abelianization G →* A, ψ.comp Group.Abelianization.of = φ :=
  ⟨Group.Abelianization.lift φ, MonoidHom.ext fun x => Group.Abelianization.lift_apply_of φ x,
    fun ψ hψ => MonoidHom.ext fun _ =>
      Group.Abelianization.lift_unique φ ψ fun y => DFunLike.congr_fun hψ y⟩

end Math3.A3
```
-/

/-!
## A3 Chapter 4: Group Actions

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch04GroupActions.lean) · 30 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 4 of the volume A3 Groups. It uses the
names of Mathlib: `MulAction G X` for an action, `MulAction.toPermHom` for the homomorphism to
the symmetric group, `MulAction.orbit` and `MulAction.stabilizer` for orbits and stabilizers,
`MulAction.fixedBy` and `MulAction.fixedPoints` for fixed points, `MulAction.IsPretransitive`
for a transitive action, `Subgroup.normalCore` for the kernel of the action on the cosets,
`conjugatesOf` for a conjugacy class, `Subgroup.centralizer` and `Subgroup.normalizer` for the
centralizer and the normalizer, and `IsPGroup` for a `p`-group.

A `p`-group of the book is a finite group of order `p^k`. In Mathlib `IsPGroup p G` asks that the
order of each element is a power of `p`. The module proves that the two agree for a finite group,
and this is `cor:act-p-group-orders`.

The second part of `prop:act-class-size`, on the number of conjugates of a subgroup, is not
stated: Mathlib has no lemma for it outside Sylow theory, and the proof needs the action of `G`
on its subgroups.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.ClassEquation
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PGroup
import Math3.A3.Ch03HomomorphismsQuotients

 

namespace Math3.A3

variable {G X : Type*} [Group G]

 

@[book "def:act-action"]
abbrev Action (G X : Type*) [Group G] : Type _ :=
  MulAction G X

 
theorem action_laws [MulAction G X] :
    (∀ x : X, (1 : G) • x = x) ∧ ∀ (g h : G) (x : X), g • h • x = (g * h) • x :=
  ⟨one_smul G, fun g h x => smul_smul g h x⟩

 

@[book "prop:act-action-hom"]
theorem action_hom [MulAction G X] (g : G) :
    Function.Bijective (fun x : X => g • x) ∧
      (MulAction.toPermHom G X g)⁻¹ = MulAction.toPermHom G X g⁻¹ ∧
      ∀ x : X, MulAction.toPermHom G X g x = g • x :=
  ⟨MulAction.bijective g, (map_inv _ g).symm, fun _ => rfl⟩

 

abbrev actionOfHom (ρ : G →* Equiv.Perm X) : MulAction G X :=
  MulAction.compHom X ρ

 
@[book "prop:act-action-hom"]
theorem actionOfHom_smul (ρ : G →* Equiv.Perm X) (g : G) (x : X) :
    letI := actionOfHom ρ
    g • x = ρ g x :=
  rfl

 

@[book "def:act-faithful"]
abbrev actionKernel (G X : Type*) [Group G] [MulAction G X] : Subgroup G :=
  (MulAction.toPermHom G X).ker

 
theorem mem_actionKernel_iff [MulAction G X] (g : G) :
    g ∈ actionKernel G X ↔ ∀ x : X, g • x = x := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  exact Iff.rfl

 

theorem faithful_iff [MulAction G X] : FaithfulSMul G X ↔ actionKernel G X = ⊥ := by
  rw [MonoidHom.ker_eq_bot_iff]
  refine ⟨fun _ => MulAction.toPerm_injective, fun h => ⟨fun {g₁ g₂} hg => h ?_⟩⟩
  exact Equiv.ext hg

 

@[book "def:act-orbit"]
abbrev orbit (G : Type*) [Group G] [MulAction G X] (x : X) : Set X :=
  MulAction.orbit G x

 
theorem mem_orbit_iff' [MulAction G X] (x y : X) : y ∈ orbit G x ↔ ∃ g : G, g • x = y :=
  MulAction.mem_orbit_iff

 

@[book "prop:act-orbits-partition"]
theorem orbits_partition [MulAction G X] :
    Equivalence (fun x y : X => ∃ g : G, g • x = y) ∧
      (∀ x y : X, (∃ g : G, g • x = y) ↔ y ∈ orbit G x) ∧
      ∀ x : X, ∃! O, O ∈ Set.range (fun y : X => orbit G y) ∧ x ∈ O := by
  refine ⟨⟨fun x => ⟨1, one_smul G x⟩, fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, inv_smul_smul]⟩,
    fun ⟨g, h⟩ ⟨k, h'⟩ => ⟨k * g, by rw [mul_smul, h, h']⟩⟩,
    fun x y => MulAction.mem_orbit_iff.symm, fun x => ?_⟩
  refine ⟨orbit G x, ⟨⟨x, rfl⟩, MulAction.mem_orbit_self x⟩, ?_⟩
  rintro O ⟨⟨y, rfl⟩, hx⟩
  exact (MulAction.orbit_eq_iff.2 hx).symm

 

@[book "def:act-stabilizer"]
abbrev stabilizer (G : Type*) [Group G] [MulAction G X] (x : X) : Subgroup G :=
  MulAction.stabilizer G x

 
theorem mem_stabilizer_iff' [MulAction G X] (x : X) (g : G) :
    g ∈ stabilizer G x ↔ g • x = x :=
  MulAction.mem_stabilizer_iff

 

@[book "prop:act-stabilizer-subgroup"]
theorem stabilizer_subgroup [MulAction G X] (x : X) (g : G) :
    IsSubgroup {h : G | h • x = x} ∧
      stabilizer G (g • x) = (stabilizer G x).map (MulAut.conj g).toMonoidHom :=
  ⟨(isSubgroup_iff _).2 ⟨stabilizer G x, rfl⟩, MulAction.stabilizer_smul_eq_stabilizer_map_conj g x⟩

 

@[book "def:act-fixed-points"]
abbrev fixedSet (X : Type*) [MulAction G X] (g : G) : Set X :=
  MulAction.fixedBy X g

 

@[book "def:act-fixed-points"]
abbrev fixedSetAll (G X : Type*) [Group G] [MulAction G X] : Set X :=
  MulAction.fixedPoints G X

 

@[book "def:act-fixed-points"]
abbrev IsTransitive (G X : Type*) [Group G] [MulAction G X] : Prop :=
  MulAction.IsPretransitive G X

 
theorem fixed_points_iff [MulAction G X] (g : G) (x : X) :
    (x ∈ fixedSet X g ↔ g • x = x) ∧ (x ∈ fixedSetAll G X ↔ ∀ h : G, h • x = x) ∧
      (IsTransitive G X ↔ ∀ x y : X, ∃ h : G, h • x = y) :=
  ⟨MulAction.mem_fixedBy, MulAction.mem_fixedPoints, ⟨fun h => h.exists_smul_eq, fun h => ⟨h⟩⟩⟩

 

@[book "thm:act-orbit-stabilizer"]
theorem orbit_stabilizer [MulAction G X] (x : X) :
    (∃ e : G ⧸ stabilizer G x ≃ orbit G x, ∀ g : G, (e g : X) = g • x) ∧
      (stabilizer G x).index = Nat.card (orbit G x) ∧
      Nat.card G = Nat.card (orbit G x) * Nat.card (stabilizer G x) :=
  ⟨⟨(MulAction.orbitEquivQuotientStabilizer G x).symm, fun _ => rfl⟩,
    (MulAction.index_stabilizer G x).trans (Nat.card_coe_set_eq _).symm,
    (Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)).symm.trans (Nat.card_prod _ _)⟩

 

@[book "cor:act-orbit-divides"]
theorem orbit_card_dvd [MulAction G X] (x : X) : Nat.card (orbit G x) ∣ Nat.card G :=
  Dvd.intro _ (orbit_stabilizer x).2.2.symm

 

@[book "thm:act-cayley"]
theorem cayley : Nonempty (G ≃* (MulAction.toPermHom G G).range) :=
  ⟨Equiv.Perm.subgroupOfMulAction G G⟩

 

@[book "thm:act-cayley"]
theorem cayley_fin [Finite G] : ∃ f : G →* Equiv.Perm (Fin (Nat.card G)), Function.Injective f :=
  ⟨(Equiv.permCongrHom (Finite.equivFin G)).toMonoidHom.comp (MulAction.toPermHom G G),
    (Equiv.permCongrHom (Finite.equivFin G)).injective.comp MulAction.toPerm_injective⟩

 

@[book "prop:act-coset-action"]
theorem coset_action (H : Subgroup G) [H.FiniteIndex] :
    H.normalCore = (MulAction.toPermHom G (G ⧸ H)).ker ∧
      H.normalCore = ⨅ a : G, H.map (MulAut.conj a).toMonoidHom ∧
      H.normalCore.Normal ∧ H.normalCore ≤ H ∧ H.normalCore.index ∣ H.index.factorial := by
  refine ⟨H.normalCore_eq_ker, ?_, inferInstance, H.normalCore_le,
    H.index_normalCore_dvd_factorial_index⟩
  ext x
  rw [Subgroup.mem_iInf]
  constructor
  · intro h a
    have h' : ∀ b : G, b * x * b⁻¹ ∈ H := h
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    simpa using h' a⁻¹
  · intro h
    change ∀ b : G, b * x * b⁻¹ ∈ H
    intro b
    have hb := h b⁻¹
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv] at hb
    exact hb

 

@[book "cor:act-smallest-prime-index"]
theorem smallest_prime_index_normal (H : Subgroup G) {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card G) (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q)
    (hH : H.index = p) : H.Normal := by
  have h1 : Nat.card G ≠ 1 := fun h => hp.one_lt.ne' (Nat.dvd_one.1 (h ▸ hdvd))
  have hmf : p = (Nat.card G).minFac :=
    le_antisymm (hmin _ (Nat.minFac_prime h1) (Nat.minFac_dvd _))
      (Nat.minFac_le_of_dvd hp.two_le hdvd)
  exact Subgroup.normal_of_index_eq_minFac_card (hH.trans hmf)

 

@[book "def:act-conjugacy-class"]
abbrev conjClass (x : G) : Set G :=
  conjugatesOf x

 
theorem mem_conjClass_iff (x y : G) : y ∈ conjClass x ↔ ∃ g : G, g * x * g⁻¹ = y :=
  isConj_iff

 

@[book "def:act-centralizer"]
abbrev centralizerOf (x : G) : Subgroup G :=
  Subgroup.centralizer {x}

 
theorem mem_centralizerOf_iff (x g : G) : g ∈ centralizerOf x ↔ g * x = x * g :=
  Subgroup.mem_centralizer_singleton_iff

 

@[book "def:act-centralizer"]
abbrev normalizerOf (H : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (H : Set G)

 
theorem mem_normalizerOf_iff (H : Subgroup G) (g : G) :
    g ∈ normalizerOf H ↔ H.map (MulAut.conj g).toMonoidHom = H :=
  Subgroup.mem_normalizer_iff_map_conj_eq

 

@[book "prop:act-class-size"]
theorem class_size (x : G) :
    Nat.card (conjClass x) = (centralizerOf x).index ∧ Nat.card (conjClass x) ∣ Nat.card G := by
  have h : Nat.card (conjClass x) = (centralizerOf x).index :=
    (Nat.card_coe_set_eq _).trans (Subgroup.index_centralizer_eq_ncard x).symm
  exact ⟨h, h ▸ (centralizerOf x).index_dvd_card⟩

 

@[book "thm:act-class-equation"]
theorem class_equation [Finite G] :
    Nat.card (Subgroup.center G) + ∑ᶠ c ∈ ConjClasses.noncenter G, Nat.card c.carrier =
        Nat.card G ∧
      ∀ c ∈ ConjClasses.noncenter G, 1 < Nat.card c.carrier ∧ Nat.card c.carrier ∣ Nat.card G := by
  refine ⟨Group.nat_card_center_add_sum_card_noncenter_eq_card (G := G), fun c hc => ⟨?_, ?_⟩⟩
  · rw [Nat.card_coe_set_eq]
    exact Set.one_lt_ncard_iff_nontrivial.2 hc
  · obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    have hx : (ConjClasses.mk x).carrier = conjClass x := by
      ext y
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact isConj_comm
    rw [hx]
    exact (class_size x).2

 
@[book "def:act-p-group"]
def IsPGroupOfCard (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ ∃ k : ℕ, Nat.card G = p ^ k

 

@[book "cor:act-p-group-orders"]
theorem isPGroupOfCard_iff {p : ℕ} [Fact p.Prime] [Finite G] :
    IsPGroupOfCard p G ↔ ∀ g : G, ∃ k : ℕ, orderOf g = p ^ k := by
  rw [IsPGroupOfCard, ← IsPGroup.iff_orderOf, IsPGroup.iff_card]
  exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩

 

@[book "prop:act-fixed-points-mod-p"]
theorem fixed_points_mod_p {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    [MulAction P X] [Finite X] : Nat.card X ≡ Nat.card (fixedSetAll P X) [MOD p] :=
  hP.card_modEq_card_fixedPoints X

 

@[book "prop:act-p-group-center"]
theorem p_group_center {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] (hP : IsPGroup p P)
    [Nontrivial P] [Finite P] : Nontrivial (Subgroup.center P) :=
  hP.center_nontrivial

 

@[book "cor:act-order-p-squared"]
theorem order_p_squared_abelian {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    IsAbelian G :=
  (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm

 

@[book "thm:act-burnside"]
theorem burnside [MulAction G X] [Finite G] [Finite X] :
    ∑ᶠ g : G, Nat.card (fixedSet X g) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Nat.card G := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype X
  rw [finsum_eq_sum_of_fintype]
  simp only [Nat.card_eq_fintype_card]
  convert MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

 

@[book "thm:act-cauchy"]
theorem cauchy [Finite G] (p : ℕ) [Fact p.Prime] (h : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p :=
  exists_prime_orderOf_dvd_card' p h

end Math3.A3
```
-/

/-!
## A3 Chapter 5: The Sylow Theorems

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch05Sylow.lean) · 14 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 5 of the volume A3 Groups. It uses the
names of Mathlib: `Sylow p G` for the Sylow `p`-subgroups of `G`, `Sylow.card_eq_multiplicity`
for their order, `Sylow.exists_subgroup_card_pow_prime` and `IsPGroup.exists_le_sylow` for
existence, `MulAction.exists_smul_eq` for the conjugacy of two Sylow subgroups,
`card_sylow_modEq_one` and `Sylow.card_eq_index_normalizer` for the third theorem,
`Sylow.normalizer_sup_eq_top` for the Frattini argument, `Sylow.normalizer_normalizer` for the
normalizer of a normalizer, and `Matrix.card_GL_field` for the order of `GL_n(F_p)`.

In Mathlib a Sylow `p`-subgroup is a maximal `p`-subgroup. For a finite group of order `p^k m`
with `p ∤ m` the module proves that these are the subgroups of order `p^k`, which is the
definition of the book.

Two results are not stated. The count `|U_n(F_p)| = p^{n(n-1)/2}` in `prop:syl-unitriangular`
needs a bijection between the unitriangular matrices and their entries above the diagonal, and
`prop:syl-not-simple` is a case analysis over the orders below 60. The module defines the
unitriangular group and proves that it is a subgroup of `GL_n(F)`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Math3.A3.Ch04GroupActions

 

namespace Math3.A3

open scoped Pointwise

variable {G : Type*} [Group G]

 
theorem factorization_eq_of_eq_pow_mul {p k m n : ℕ} (hp : p.Prime) (hn : n = p ^ k * m)
    (hpm : ¬p ∣ m) : n.factorization p = k := by
  have hm : m ≠ 0 := by
    rintro rfl
    exact hpm (dvd_zero p)
  rw [hn, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpm,
    add_zero]

 

@[book "def:syl-sylow-subgroup"]
abbrev SylowSubgroup (p : ℕ) (G : Type*) [Group G] : Type _ :=
  Sylow p G

 
theorem card_sylow [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) (P : Sylow p G) : Nat.card (P : Subgroup G) = p ^ k := by
  have h := P.card_eq_multiplicity
  rw [factorization_eq_of_eq_pow_mul Fact.out hG hpm] at h
  exact h

 

theorem exists_sylow_of_card [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ}
    (hG : Nat.card G = p ^ k * m) (hpm : ¬p ∣ m) (H : Subgroup G) (hH : Nat.card H = p ^ k) :
    ∃ P : Sylow p G, (P : Subgroup G) = H :=
  ⟨Sylow.ofCard H (by rw [hH, factorization_eq_of_eq_pow_mul Fact.out hG hpm]), rfl⟩

 

@[book "def:syl-number"]
noncomputable abbrev sylowNumber (p : ℕ) (G : Type*) [Group G] : ℕ :=
  Nat.card (Sylow p G)

 

@[book "lem:syl-binomial-mod-p"]
theorem binomial_mod_p {p : ℕ} [Fact p.Prime] (k m : ℕ) :
    (p ^ k * m).choose (p ^ k) ≡ m [MOD p] := by
  induction k with
  | zero =>
    change (p ^ 0 * m).choose (p ^ 0) % p = m % p
    rw [pow_zero, one_mul, Nat.choose_one_right]
  | succ k ih =>
    have hp : 0 < p := (Fact.out : p.Prime).pos
    have h1 : p ^ (k + 1) * m % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self p k.succ_ne_zero) m)
    have h2 : p ^ (k + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p k.succ_ne_zero)
    have h3 : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp]
    have h4 : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ', Nat.mul_div_cancel_left _ hp]
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
    rw [h1, h2, h3, h4, Nat.choose_zero_right, one_mul]
    exact ih

 

@[book "thm:syl-first"]
theorem sylow_first [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) : ∃ H : Subgroup G, Nat.card H = p ^ k := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  exact ⟨P, card_sylow hG hpm P⟩

 

@[book "thm:syl-second"]
theorem sylow_second [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) {Q : Subgroup G}
    (hQ : IsPGroup p Q) : ∃ g : G, Q ≤ ((g • P : Sylow p G) : Subgroup G) := by
  obtain ⟨R, hR⟩ := hQ.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P R
  exact ⟨g, by rw [hg]; exact hR⟩

 
@[book "thm:syl-second"]
theorem sylow_conjugate [Finite G] {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    ∃ g : G, g • P = Q :=
  MulAction.exists_smul_eq G P Q

 

@[book "thm:syl-third"]
theorem sylow_third [Finite G] {p : ℕ} [Fact p.Prime] {k m : ℕ} (hG : Nat.card G = p ^ k * m)
    (hpm : ¬p ∣ m) (P : Sylow p G) :
    sylowNumber p G = (Subgroup.normalizer (P : Set G)).index ∧ sylowNumber p G ∣ m ∧
      sylowNumber p G ≡ 1 [MOD p] := by
  have hi : (P : Subgroup G).index = m := by
    have h := (P : Subgroup G).card_mul_index
    rw [card_sylow hG hpm P, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos k) h
  refine ⟨P.card_eq_index_normalizer, ?_, card_sylow_modEq_one p G⟩
  rw [← hi]
  exact P.card_dvd_index

 

@[book "cor:syl-normal-iff-unique"]
theorem sylow_normal_iff_unique [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    sylowNumber p G = 1 ↔ (P : Subgroup G).Normal := by
  constructor
  · intro h
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
    exact P.normal_of_subsingleton
  · intro h
    have := P.unique_of_normal h
    exact Nat.card_unique

 

@[book "prop:syl-order-pq-cyclic"]
theorem order_pq_cyclic {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p < q)
    (hdvd : ¬p ∣ q - 1) (hG : Nat.card G = p * q) : IsCyclic G := by
  have : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hG]; exact (Nat.mul_pos hp.out.pos hq.out.pos).ne')
  have hne : p ≠ q := hpq.ne
  have hnp : ¬p ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h)
  have hnq : ¬q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp h).symm
  have hGp : Nat.card G = p ^ 1 * q := by rw [hG, pow_one]
  have hGq : Nat.card G = q ^ 1 * p := by rw [hG, pow_one, mul_comm]
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  obtain ⟨_, hP2, hP3⟩ := sylow_third hGp hnp P
  obtain ⟨_, hQ2, hQ3⟩ := sylow_third hGq hnq Q
  have hnQ : sylowNumber q G = 1 := by
    rcases (Nat.dvd_prime hp.out).mp hQ2 with h | h
    · exact h
    · rw [h, Nat.ModEq, Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.out.one_lt] at hQ3
      exact absurd hQ3 hp.out.one_lt.ne'
  have hnP : sylowNumber p G = 1 := by
    rcases (Nat.dvd_prime hq.out).mp hP2 with h | h
    · exact h
    · rw [h] at hP3
      exact absurd ((Nat.modEq_iff_dvd' hq.out.one_lt.le).mp hP3.symm) hdvd
  have hPn := (sylow_normal_iff_unique P).mp hnP
  have hQn := (sylow_normal_iff_unique Q).mp hnQ
  have hcop : p.Coprime q := (Nat.coprime_primes hp.out hq.out).mpr hne
  have hdis : Disjoint (P : Subgroup G) Q := P.isPGroup.disjoint_of_coprime Q.isPGroup hcop
  have hcP : Nat.card (P : Subgroup G) = p := by rw [card_sylow hGp hnp P, pow_one]
  have hcQ : Nat.card (Q : Subgroup G) = q := by rw [card_sylow hGq hnq Q, pow_one]
  obtain ⟨x, hx⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card (α := (P : Subgroup G)) hcP)
  obtain ⟨y, hy⟩ :=
    isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_of_prime_card (α := (Q : Subgroup G)) hcQ)
  have hx' : orderOf (x : G) = p := by rw [Subgroup.orderOf_coe, hx, hcP]
  have hy' : orderOf (y : G) = q := by rw [Subgroup.orderOf_coe, hy, hcQ]
  have hc : Commute (x : G) y :=
    Subgroup.commute_of_normal_of_disjoint _ _ hPn hQn hdis _ _ x.2 y.2
  refine isCyclic_of_orderOf_eq_card ((x : G) * y) ?_
  rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx', hy']; exact hcop), hx', hy', hG]

 

@[book "prop:syl-gl-order"]
theorem card_GL (p n : ℕ) [Fact p.Prime] :
    Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

 

def IsUnitriangular {n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) : Prop :=
  A.BlockTriangular id ∧ ∀ i, A i i = 1

 
theorem diag_mul_of_blockTriangular {n : ℕ} {F : Type*} [Field F]
    {A B : Matrix (Fin n) (Fin n) F} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id)
    (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

 

@[book "def:syl-unitriangular"]
def unitriangular (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) where
  carrier := {A | IsUnitriangular (A : Matrix (Fin n) (Fin n) F)}
  mul_mem' {A B} hA hB := by
    refine ⟨hA.1.mul hB.1, fun i => ?_⟩
    rw [Units.val_mul, diag_mul_of_blockTriangular hA.1 hB.1, hA.2, hB.2, one_mul]
  one_mem' := ⟨Matrix.blockTriangular_one, fun i => Matrix.one_apply_eq i⟩
  inv_mem' {A} hA := by
    have hT : ((A⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).BlockTriangular id := by
      rw [Matrix.coe_units_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular hA.1
    refine ⟨hT, fun i => ?_⟩
    have h := diag_mul_of_blockTriangular hT hA.1 i
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_eq, hA.2, mul_one] at h
    exact h.symm

 

@[book "prop:syl-frattini"]
theorem frattini [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) [H.Normal] (P : Sylow p H) :
    (H : Set G) * (Subgroup.normalizer ((P : Subgroup H).map H.subtype : Set G) : Set G) =
      Set.univ := by
  rw [← Subgroup.normal_mul, sup_comm, Sylow.normalizer_sup_eq_top P, Subgroup.coe_top]

 

@[book "prop:syl-normalizer-self"]
theorem normalizer_normalizer_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Subgroup.normalizer (Subgroup.normalizer (P : Set G) : Set G) =
      Subgroup.normalizer (P : Set G) :=
  P.normalizer_normalizer

end Math3.A3
```
-/

/-!
## A3 Chapter 6: Symmetric and Alternating Groups

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch06SymmetricAlternating.lean) · 23 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 6 of the volume A3 Groups. It uses the
names of Mathlib: `List.formPerm` for a cycle, `Equiv.Perm.cycleFactorsFinset` for the cycle
decomposition, `Equiv.Perm.partition` for the cycle type, `Equiv.Perm.IsSwap` for a
transposition, `Equiv.Perm.sign` for the sign, `alternatingGroup` for `A_n`, `IsSimpleGroup`
for a simple group, `alternatingGroup.isSimpleGroup` for the simplicity of `A_n`, and
`Subgroup.closure_mul_image_eq` for Schreier's lemma.

Two results are not stated: `prop:alt-fifteen-puzzle` and `prop:alt-rubik-parity` are about
the moves of two puzzles, and the module has no model of the puzzles.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Math3.A3.Ch05Sylow

 

namespace Math3.A3

open Equiv Equiv.Perm Finset
open scoped Pointwise

section Cycles

variable {α : Type*} [DecidableEq α]

 

@[book "def:alt-cycle"]
def cycle (l : List α) : Perm α :=
  l.formPerm

 
theorem cycle_isCycle {l : List α} (hl : l.Nodup) (hn : 2 ≤ l.length) : (cycle l).IsCycle :=
  List.isCycle_formPerm hl hn

 
theorem support_cycle [Fintype α] {l : List α} (hl : l.Nodup) (hn : 2 ≤ l.length) :
    (cycle l).support = l.toFinset := by
  refine List.support_formPerm_of_nodup l hl ?_
  rintro x rfl
  simp at hn

variable [Fintype α]

 

@[book "thm:alt-cycle-decomposition"]
theorem cycle_decomposition (σ : Perm α) :
    (∀ c ∈ σ.cycleFactorsFinset, c.IsCycle ∧ ∀ a ∈ c.support, c a = σ a) ∧
      (σ.cycleFactorsFinset : Set (Perm α)).Pairwise Disjoint ∧
      σ.cycleFactorsFinset.noncommProd id (cycleFactorsFinset_mem_commute σ) = σ :=
  ⟨fun _ hc => mem_cycleFactorsFinset_iff.mp hc, cycleFactorsFinset_pairwise_disjoint σ,
    cycleFactorsFinset_noncommProd σ⟩

 

@[book "thm:alt-cycle-decomposition"]
theorem cycle_decomposition_unique {σ : Perm α} {s : Finset (Perm α)} (hs : ∀ c ∈ s, c.IsCycle)
    (hd : (s : Set (Perm α)).Pairwise Disjoint)
    (hp : s.noncommProd id (hd.mono' fun _ _ => Disjoint.commute) = σ) :
    s = σ.cycleFactorsFinset :=
  (cycleFactorsFinset_eq_finset.mpr ⟨hs, hd, hp⟩).symm

 

@[book "def:alt-cycle-type"]
abbrev cycleTypePartition (σ : Perm α) : (Fintype.card α).Partition :=
  σ.partition

 

@[book "thm:alt-conjugacy"]
theorem isConj_iff_cycleTypePartition {σ τ : Perm α} :
    IsConj σ τ ↔ cycleTypePartition σ = cycleTypePartition τ :=
  partition_eq_of_isConj

 

@[book "prop:alt-class-size"]
theorem perm_class_size (σ : Perm α) :
    Nat.card {τ : Perm α | IsConj σ τ} *
        ((Fintype.card α - σ.cycleType.sum).factorial * σ.cycleType.prod *
          ∏ n ∈ σ.cycleType.toFinset, (σ.cycleType.count n).factorial) =
      (Fintype.card α).factorial ∧
    Nat.card (Subgroup.centralizer {σ}) =
      (Fintype.card α - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ n ∈ σ.cycleType.toFinset, (σ.cycleType.count n).factorial :=
  ⟨card_isConj_mul_eq σ, nat_card_centralizer σ⟩

end Cycles

section Sign

variable {α : Type*} [DecidableEq α] [Fintype α]

 

@[book "def:alt-transposition"]
abbrev IsTransposition (σ : Perm α) : Prop :=
  σ.IsSwap

omit [Fintype α] in
 

@[book "prop:alt-transpositions-generate"]
theorem transpositions_generate [Finite α] :
    Subgroup.closure {σ : Perm α | IsTransposition σ} = ⊤ ∧
      ∀ n : ℕ, Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) = ⊤ :=
  ⟨closure_isSwap, mclosure_swap_castSucc_succ⟩

 

@[book "prop:alt-sign-hom"]
theorem sign_hom (σ τ : Perm α) :
    sign (σ * τ) = sign σ * sign τ ∧ (∀ {a b : α}, a ≠ b → sign (swap a b) = -1) ∧
      (∀ l : List (Perm α), (∀ g ∈ l, g.IsSwap) → sign l.prod = (-1) ^ l.length) ∧
      ∀ c : Perm α, c.IsCycle → sign c = (-1) ^ (#c.support - 1) := by
  refine ⟨Perm.sign_mul σ τ, fun h => sign_swap h, fun l hl => sign_prod_list_swap hl, ?_⟩
  intro c hc
  obtain ⟨k, hk⟩ : ∃ k, #c.support = k + 1 :=
    ⟨#c.support - 1, by have := hc.two_le_card_support; omega⟩
  rw [hc.sign, hk, Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_neg]

variable (α) in
 

@[book "def:alt-alternating-group"]
abbrev altGroup : Subgroup (Perm α) :=
  alternatingGroup α

 
theorem mem_altGroup_iff {σ : Perm α} : σ ∈ altGroup α ↔ sign σ = 1 :=
  mem_alternatingGroup

 
@[book "prop:alt-three-cycles-generate"]
theorem three_cycles_generate :
    Subgroup.closure {σ : Perm α | σ.IsThreeCycle} = altGroup α :=
  closure_three_cycles_eq_alternating

 

@[book "prop:alt-class-split"]
theorem class_split_of_odd {σ g : Perm α} (hg : g ∈ Subgroup.centralizer {σ})
    (hodd : sign g = -1) {τ : Perm α} (hτ : IsConj σ τ) :
    ∃ a ∈ altGroup α, a * σ * a⁻¹ = τ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hτ
  have hc : Commute g σ := Subgroup.mem_centralizer_singleton_iff.mp hg
  rcases Int.units_eq_one_or (sign c) with h | h
  · exact ⟨c, h, rfl⟩
  · refine ⟨c * g, ?_, ?_⟩
    · rw [mem_altGroup_iff, Perm.sign_mul, h, hodd, neg_one_mul, neg_neg]
    · calc c * g * σ * (c * g)⁻¹ = c * (g * σ) * g⁻¹ * c⁻¹ := by group
        _ = c * σ * c⁻¹ := by rw [hc.eq]; group

 

def centralizerEquivOfLe {σ : Perm α} (hσ : σ ∈ altGroup α)
    (h : Subgroup.centralizer {σ} ≤ altGroup α) :
    Subgroup.centralizer {(⟨σ, hσ⟩ : altGroup α)} ≃ Subgroup.centralizer {σ} where
  toFun x := ⟨x.1.1, Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp x.2))⟩
  invFun y := ⟨⟨y.1, h y.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
    (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

 

@[book "prop:alt-class-split"]
theorem class_split_of_le [Nontrivial α] {σ : Perm α} (hσ : σ ∈ altGroup α)
    (h : Subgroup.centralizer {σ} ≤ altGroup α) :
    2 * (conjugatesOf (⟨σ, hσ⟩ : altGroup α)).ncard = (conjugatesOf σ).ncard := by
  have e1 := Subgroup.card_mul_index (Subgroup.centralizer {σ})
  have e2 := Subgroup.card_mul_index (Subgroup.centralizer {(⟨σ, hσ⟩ : altGroup α)})
  have e3 := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_congr (centralizerEquivOfLe hσ h)] at e2
  rw [← Subgroup.index_centralizer_eq_ncard, ← Subgroup.index_centralizer_eq_ncard]
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos : 0 < Nat.card (Subgroup.centralizer {σ}))
  rw [e1, ← e3, ← e2]
  ring

end Sign

section Simple

 

@[book "def:alt-simple-group"]
abbrev IsSimple (G : Type*) [Group G] : Prop :=
  IsSimpleGroup G

 
@[book "thm:alt-a5-simple"]
theorem a5_simple : IsSimple (alternatingGroup (Fin 5)) :=
  alternatingGroup.isSimpleGroup (by simp)

variable {α : Type*} [DecidableEq α] [Fintype α]

 

@[book "lem:alt-three-cycles-conjugate"]
theorem three_cycles_conjugate (h5 : 5 ≤ Nat.card α) {σ τ : alternatingGroup α}
    (hσ : (σ : Perm α).IsThreeCycle) (hτ : (τ : Perm α).IsThreeCycle) : IsConj σ τ :=
  alternatingGroup.isThreeCycle_isConj h5 hσ hτ

 
@[book "thm:alt-an-simple"]
theorem an_simple (h5 : 5 ≤ Nat.card α) : IsSimple (alternatingGroup α) :=
  alternatingGroup.isSimpleGroup h5

 

@[book "cor:alt-normal-sn"]
theorem normal_subgroups_perm (h5 : 5 ≤ Nat.card α) (N : Subgroup (Perm α)) [N.Normal] :
    N = ⊥ ∨ N = alternatingGroup α ∨ N = ⊤ := by
  rcases N.bot_or_nontrivial with hN | hN
  · exact Or.inl hN
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hdvd : N.index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := α)]
    exact Subgroup.index_dvd_of_le (alternatingGroup_le_of_normal h5 hN)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inr (Or.inr (Subgroup.index_eq_one.mp h1))
  · exact Or.inr (Or.inl (eq_alternatingGroup_of_index_eq_two h2))

end Simple

section SchreierSims

variable {G X : Type*} [Group G] [MulAction G X]

 

@[book "def:alt-stabilizer-chain"]
def stabilizerChain : Subgroup G → List X → Subgroup G
  | H, [] => H
  | H, b :: bs => stabilizerChain (H ⊓ MulAction.stabilizer G b) bs

 

@[book "def:alt-stabilizer-chain"]
noncomputable def basicOrbitSizes : Subgroup G → List X → List ℕ
  | _, [] => []
  | H, b :: bs =>
    (MulAction.orbit H b).ncard :: basicOrbitSizes (H ⊓ MulAction.stabilizer G b) bs

 
def subgroupOfEquivInf (H K : Subgroup G) : K.subgroupOf H ≃ (H ⊓ K : Subgroup G) where
  toFun x := ⟨x.1.1, Subgroup.mem_inf.mpr ⟨x.1.2, Subgroup.mem_subgroupOf.mp x.2⟩⟩
  invFun y := ⟨⟨y.1, (Subgroup.mem_inf.mp y.2).1⟩,
    Subgroup.mem_subgroupOf.mpr (Subgroup.mem_inf.mp y.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

 

theorem card_eq_prod_basicOrbitSizes (H : Subgroup G) (bs : List X) :
    Nat.card H = (basicOrbitSizes H bs).prod * Nat.card (stabilizerChain H bs) := by
  induction bs generalizing H with
  | nil => simp [basicOrbitSizes, stabilizerChain]
  | cons b bs ih =>
    rw [basicOrbitSizes, stabilizerChain, List.prod_cons, mul_assoc, ← ih,
      ← Subgroup.card_mul_index (MulAction.stabilizer H b), MulAction.index_stabilizer,
      ← MulAction.stabilizer_subgroupOf, Nat.card_congr (subgroupOfEquivInf H _), mul_comm]

 

@[book "prop:alt-chain-order"]
theorem card_eq_prod_of_base (H : Subgroup G) (bs : List X) (hbase : stabilizerChain H bs = ⊥) :
    Nat.card H = (basicOrbitSizes H bs).prod := by
  rw [card_eq_prod_basicOrbitSizes H bs, hbase, Subgroup.card_bot, mul_one]

 

@[book "lem:alt-schreier"]
theorem schreier_lemma {H : Subgroup G} {R S : Set G} (hR : Subgroup.IsComplement H R)
    (hR1 : (1 : G) ∈ R) (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure ((R * S).image fun g => g * (hR.toRightFun g : G)⁻¹) = H :=
  Subgroup.closure_mul_image_eq hR hR1 hS

end SchreierSims

end Math3.A3
```
-/

/-!
## A3 Chapter 7: Products

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch07Products.lean) · 18 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 7 of the volume A3 Groups. It uses the
names of Mathlib: `G × H` for the direct product, `Prod.orderOf` for the order of a pair,
`AddGroup.isAddCyclic_prod_iff` and `ZMod.chineseRemainder` for products of cyclic groups,
`Subgroup.IsComplement'` for complements, `SemidirectProduct` (written `N ⋊[φ] H`) for the
semidirect product, `SemidirectProduct.mulEquivSubgroup` for a group with a complement,
`SemidirectProduct.congr` for isomorphic twists, `QuaternionGroup 2` for `Q_8`, and
`Subgroup.exists_right_complement'_of_coprime` for the Schur-Zassenhaus theorem.

Four results are not stated: `prop:sdp-hexagon` and `prop:sdp-dihedral` need an explicit
isomorphism with the dihedral group, `prop:sdp-order-pq` is a classification up to isomorphism,
and of `prop:sdp-hyperoctahedral-order` the module proves only the order `|Z/2 ≀ S_n| = 2^n n!`,
not the link with the matrices that keep the cube.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Math3.A3.Ch06SymmetricAlternating

 

namespace Math3.A3

open scoped Pointwise

section Direct

 

@[book "def:sdp-direct-product"]
abbrev DirectProduct (G H : Type*) [Group G] [Group H] : Type _ :=
  G × H

 

@[book "prop:sdp-order-lcm"]
theorem orderOf_pair {G H : Type*} [Group G] [Group H] (g : G) (h : H) :
    orderOf (g, h) = Nat.lcm (orderOf g) (orderOf h) :=
  Prod.orderOf (g, h)

 

@[book "thm:sdp-crt"]
theorem zmod_prod_isAddCyclic_iff (m n : ℕ) :
    (IsAddCyclic (ZMod m × ZMod n) ↔ m.Coprime n) ∧
      (m.Coprime n → Nonempty (ZMod (m * n) ≃+ ZMod m × ZMod n)) := by
  refine ⟨?_, fun h => ⟨(ZMod.chineseRemainder h).toAddEquiv⟩⟩
  rw [AddGroup.isAddCyclic_prod_iff, Nat.card_zmod, Nat.card_zmod]
  exact ⟨fun h => h.2.2, fun h => ⟨inferInstance, inferInstance, h⟩⟩

 

@[book "cor:sdp-units-crt"]
theorem units_zmod_mul {m n : ℕ} (h : m.Coprime n) :
    Nonempty ((ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ) ∧
      Nat.totient (m * n) = Nat.totient m * Nat.totient n :=
  ⟨⟨(Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits⟩,
    Nat.totient_mul h⟩

variable {G : Type*} [Group G]

 

@[book "def:sdp-internal-direct"]
def IsInternalDirect (H K : Subgroup G) : Prop :=
  H.Normal ∧ K.Normal ∧ H ⊓ K = ⊥ ∧ (H : Set G) * (K : Set G) = Set.univ

 

@[book "lem:sdp-commute"]
theorem commute_of_normal_of_inf_eq_bot {H K : Subgroup G} [hH : H.Normal] [hK : K.Normal]
    (hHK : H ⊓ K = ⊥) {h k : G} (hh : h ∈ H) (hk : k ∈ K) : Commute h k :=
  Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.mpr hHK) h k hh hk

 

@[book "thm:sdp-internal-direct"]
theorem internal_direct {H K : Subgroup G} (h : IsInternalDirect H K) :
    (∃ f : H × K ≃* G, ∀ x, f x = x.1 * x.2) ∧ ∀ g : G, ∃! x : H × K, (x.1 : G) * x.2 = g := by
  obtain ⟨hH, hK, hd, hm⟩ := h
  have hc : Subgroup.IsComplement' H K :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr hd) hm
  have hb := (Subgroup.isComplement_iff_bijective H K).mp hc
  refine ⟨⟨MulEquiv.ofBijective (MonoidHom.noncommCoprod H.subtype K.subtype fun a b =>
    Subgroup.commute_of_normal_of_disjoint H K hH hK (disjoint_iff.mpr hd) a b a.2 b.2) hb,
    fun _ => rfl⟩, fun g => hb.existsUnique g⟩

end Direct

section Semidirect

variable {G : Type*} [Group G]

 

@[book "def:sdp-complement"]
def IsComplementOf (N H : Subgroup G) : Prop :=
  N ⊓ H = ⊥ ∧ (N : Set G) * (H : Set G) = Set.univ

 
theorem IsComplementOf.isComplement' {N H : Subgroup G} (h : IsComplementOf N H) :
    Subgroup.IsComplement' N H :=
  Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr h.1) h.2

 

@[book "def:sdp-semidirect"]
abbrev Semidirect (N H : Type*) [Group N] [Group H] (φ : H →* MulAut N) : Type _ :=
  N ⋊[φ] H

variable {N H : Type*} [Group N] [Group H]

 

@[book "thm:sdp-semidirect-group"]
theorem semidirect_group (φ : H →* MulAut N) :
    (∀ x : N ⋊[φ] H, x⁻¹.left = φ x.right⁻¹ x.left⁻¹ ∧ x⁻¹.right = x.right⁻¹) ∧
      Function.Injective (SemidirectProduct.inl : N →* N ⋊[φ] H) ∧
      Function.Injective (SemidirectProduct.inr : H →* N ⋊[φ] H) ∧
      (SemidirectProduct.inl : N →* N ⋊[φ] H).range.Normal ∧
      Subgroup.IsComplement' (SemidirectProduct.inl : N →* N ⋊[φ] H).range
        (SemidirectProduct.inr : H →* N ⋊[φ] H).range ∧
      ∀ (h : H) (n : N), SemidirectProduct.inr h * SemidirectProduct.inl n *
        SemidirectProduct.inr h⁻¹ = (SemidirectProduct.inl (φ h n) : N ⋊[φ] H) := by
  refine ⟨fun x => ⟨SemidirectProduct.inv_left x, SemidirectProduct.inv_right x⟩,
    SemidirectProduct.inl_injective, SemidirectProduct.inr_injective, ?_, ?_,
    fun h n => (SemidirectProduct.inl_aut h n).symm⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [Subgroup.disjoint_def]
      rintro x ⟨n, rfl⟩ ⟨h, hh⟩
      have h1 : h = 1 := by simpa using congrArg SemidirectProduct.right hh
      rw [← hh, h1, map_one]
    · exact Set.eq_univ_iff_forall.mpr fun x => ⟨_, ⟨x.left, rfl⟩, _, ⟨x.right, rfl⟩,
        SemidirectProduct.inl_left_mul_inr_right x⟩

 

@[book "thm:sdp-internal-semidirect"]
theorem internal_semidirect {N H : Subgroup G} [N.Normal] (h : Subgroup.IsComplement' N H) :
    ∃ φ : H →* MulAut N, (∀ (k : H) (n : N), (φ k n : G) = k * n * k⁻¹) ∧
      ∃ f : N ⋊[φ] H ≃* G, ∀ x, f x = x.left * x.right :=
  ⟨_, fun _ _ => rfl, SemidirectProduct.mulEquivSubgroup h, fun _ => rfl⟩

 

@[book "prop:sdp-isomorphic-twists"]
theorem isomorphic_twists {φ ψ : H →* MulAut N} (α : H ≃* H) (β : N ≃* N)
    (h : ∀ k : H, (φ k).trans β = β.trans (ψ (α k))) :
    ∃ F : N ⋊[φ] H ≃* N ⋊[ψ] H, ∀ x, F x = ⟨β x.left, α x.right⟩ :=
  ⟨SemidirectProduct.congr β α h, fun _ => rfl⟩

end Semidirect

section Extensions

variable {G : Type*} [Group G]

 

@[book "def:sdp-split"]
def IsSplitExtension (N : Subgroup G) : Prop :=
  N.Normal ∧ ∃ H : Subgroup G, IsComplementOf N H

 
theorem quaternion_sq_eq_one :
    ∀ g : QuaternionGroup 2, g ^ 2 = 1 → g = 1 ∨ g = QuaternionGroup.a 2 := by
  decide

 

@[book "prop:sdp-q8-non-split"]
theorem quaternion_mem_of_ne_bot {H : Subgroup (QuaternionGroup 2)} (hH : H ≠ ⊥) :
    QuaternionGroup.a 2 ∈ H := by
  have hcard : Nat.card H ∣ 2 ^ 3 := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at this
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcard
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hH (Subgroup.eq_bot_of_card_eq H hk)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 (hk ▸ dvd_pow_self 2 hk0)
  have h1 : g ^ 2 = 1 := by rw [← pow_orderOf_eq_one g, hg]
  have hne : g ≠ 1 := by
    rintro rfl
    exact absurd (orderOf_one.symm.trans hg) (by decide)
  have h2 : (g : QuaternionGroup 2) ^ 2 = 1 := by rw [← Subgroup.coe_pow, h1, Subgroup.coe_one]
  rcases quaternion_sq_eq_one _ h2 with h3 | h3
  · exact absurd (Subtype.ext h3) hne
  · exact h3 ▸ g.2

 

@[book "prop:sdp-q8-non-split"]
theorem quaternion_inf_ne_bot {N H : Subgroup (QuaternionGroup 2)} (hN : N ≠ ⊥) (hH : H ≠ ⊥) :
    N ⊓ H ≠ ⊥ := by
  intro h
  have hmem : QuaternionGroup.a 2 ∈ N ⊓ H :=
    Subgroup.mem_inf.mpr ⟨quaternion_mem_of_ne_bot hN, quaternion_mem_of_ne_bot hH⟩
  rw [h, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

 

@[book "thm:sdp-schur-zassenhaus"]
theorem schur_zassenhaus {N : Subgroup G} [N.Normal] (hN : (Nat.card N).Coprime N.index) :
    ∃ H : Subgroup G, Subgroup.IsComplement' N H :=
  Subgroup.exists_right_complement'_of_coprime hN

end Extensions

section Wreath

 
def shuffle (n : ℕ) (G : Type*) [Group G] : Equiv.Perm (Fin n) →* MulAut (Fin n → G) where
  toFun σ :=
    { toFun := fun t i => t (σ⁻¹ i)
      invFun := fun t i => t (σ i)
      left_inv := fun t => by
        funext i
        simp
      right_inv := fun t => by
        funext i
        simp
      map_mul' := fun _ _ => rfl }
  map_one' := by
    ext t i
    rfl
  map_mul' := fun _ _ => by
    ext t i
    rfl

 

@[book "def:sdp-wreath"]
abbrev Wreath (G : Type*) [Group G] (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) : Type _ :=
  (Fin n → G) ⋊[(shuffle n G).comp H.subtype] H

 
theorem card_wreath (G : Type*) [Group G] (n : ℕ) (H : Subgroup (Equiv.Perm (Fin n))) :
    Nat.card (Wreath G n H) = Nat.card G ^ n * Nat.card H := by
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_fin]

 
theorem card_hyperoctahedral (n : ℕ) :
    Nat.card (Wreath (Multiplicative (ZMod 2)) n ⊤) = 2 ^ n * n.factorial := by
  rw [card_wreath, Subgroup.card_top, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

end Wreath

end Math3.A3
```
-/

/-!
## A3 Chapter 8: Finitely Generated Abelian Groups

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch08AbelianGroups.lean) · 22 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 8 of the volume A3 Groups. It uses the
names of Mathlib: `AddGroup.FG` for finitely generated groups, `AddCommGroup.torsion` for the
torsion subgroup, `IsAddTorsionFree` for torsion-free groups, `Module.Free ℤ` and
`Module.finrank ℤ` for free abelian groups and their rank, `Module.Basis.is_basis_iff_det` for
bases of `ℤ^n`, `Submodule.natAbs_det_basis_change` for the index of a lattice,
`AddCommGroup.equiv_free_prod_directSum_zmod` and `AddCommGroup.equiv_directSum_zmod_of_finite`
for the structure theorem, `Monoid.exponent` for the exponent, `isCyclic_subgroup_units` for
finite subgroups of a field, and `ZMod.isCyclic_units_iff` for the cyclic groups `U(n)`.

Mathlib states the structure theorem with the elementary divisors, the prime powers `p_i^{a_i}`.
It does not have the invariant factors `d_1 ∣ ... ∣ d_t`, the Smith form with its divisibility
chain, or the uniqueness of the elementary divisors. So the module ties `thm:fab-structure` to
the existence in the form with elementary divisors, defines the Smith form, and does not state
`thm:fab-smith`, `prop:fab-smith-minors`, `thm:fab-uniqueness`, `def:fab-invariant-factors` or
`def:fab-elementary-divisors`. It also does not state `lem:fab-change-presentation`, a change of
presentation by unimodular matrices, or `prop:fab-count-p-power`, a count of groups up to
isomorphism. Of `cor:fab-torsion-free` it proves part 2, and of `prop:fab-index-det` the case
`det A ≠ 0`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Math3.A3.Ch07Products

 

namespace Math3.A3

section Generation

variable (G : Type*) [AddCommGroup G]

 

@[book "def:fab-finitely-generated"]
abbrev IsFinitelyGenerated : Prop :=
  AddGroup.FG G

 

@[book "prop:fab-quotient-of-zn"]
theorem fg_iff_quotient :
    AddGroup.FG G ↔ ∃ (n : ℕ) (K : AddSubgroup (Fin n → ℤ)), Nonempty (((Fin n → ℤ) ⧸ K) ≃+ G) := by
  constructor
  · intro h
    obtain ⟨n, f, hf⟩ := AddSubgroup.fg_iff_exists_fin_addMonoidHom.mp (AddGroup.fg_def.mp h)
    exact ⟨n, f.ker,
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective f (AddMonoidHom.range_eq_top.mp hf)⟩⟩
  · rintro ⟨n, K, ⟨e⟩⟩
    have : AddGroup.FG (Fin n → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddGroup.fg_of_surjective (f := e.toAddMonoidHom.comp (QuotientAddGroup.mk' K))
      (e.surjective.comp (QuotientAddGroup.mk'_surjective K))

 

@[book "def:fab-torsion"]
abbrev torsion : AddSubgroup G :=
  AddCommGroup.torsion G

 

@[book "prop:fab-torsion-quotient"]
theorem torsion_quotient : IsAddTorsionFree (G ⧸ torsion G) :=
  inferInstance

end Generation

section Free

 

@[book "def:fab-free-abelian"]
abbrev IsFreeAbelian (F : Type*) [AddCommGroup F] : Prop :=
  Module.Free ℤ F ∧ Module.Finite ℤ F

 

@[book "prop:fab-unimodular"]
theorem rows_basis_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (LinearIndependent ℤ B.row ∧ Submodule.span ℤ (Set.range B.row) = ⊤) ↔
      B.det = 1 ∨ B.det = -1 := by
  rw [Module.Basis.is_basis_iff_det (Pi.basisFun ℤ (Fin n)), Module.Basis.det_apply,
    Module.Basis.coePiBasisFun.toMatrix_eq_transpose, ← Int.isUnit_iff]
  exact iff_of_eq (congrArg IsUnit (Matrix.det_transpose B))

 
@[book "thm:fab-rank-invariant"]
theorem rank_invariant {m n : ℕ} (e : (Fin m → ℤ) ≃+ (Fin n → ℤ)) : m = n := by
  simpa using e.toIntLinearEquiv.finrank_eq

 

@[book "def:fab-rank"]
noncomputable abbrev rank (F : Type*) [AddCommGroup F] : ℕ :=
  Module.finrank ℤ F

 

@[book "thm:fab-subgroup-free"]
theorem subgroup_free {n : ℕ} (H : Submodule ℤ (Fin n → ℤ)) :
    Module.Free ℤ H ∧ Module.finrank ℤ H ≤ n :=
  ⟨Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) H).2,
    (Submodule.finrank_le H).trans_eq (Module.finrank_fin_fun ℤ)⟩

 

@[book "cor:fab-subgroup-fg"]
theorem subgroup_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G] (H : AddSubgroup G) :
    AddGroup.FG H := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ H.toIntSubmodule)

 

@[book "prop:fab-index-det"]
theorem card_quotient_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ Submodule.span ℤ (Set.range A.row)) = A.det.natAbs := by
  have hli := A.linearIndependent_rows_of_det_ne_zero hA
  have hc : Subtype.val ∘ Module.Basis.span hli = A.row :=
    funext (Module.Basis.coe_span_apply hli)
  rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) _ (Module.Basis.span hli), hc,
    Module.Basis.det_apply, Module.Basis.coePiBasisFun.toMatrix_eq_transpose]
  exact congrArg Int.natAbs (Matrix.det_transpose A)

end Free

section Structure

 

@[book "thm:fab-structure"]
theorem structure_theorem (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) :=
  AddCommGroup.equiv_free_prod_directSum_zmod G

 

@[book "cor:fab-torsion-free"]
theorem free_of_torsionFree (G : Type*) [AddCommGroup G] [AddGroup.FG G] [IsAddTorsionFree G] :
    Module.Free ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : HasUniqueDiv G :=
    ⟨fun _ hn a b h => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h⟩
  infer_instance

 

@[book "def:fab-smith-form"]
def IsSmithForm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ j → D i j = 0) ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = j → 0 ≤ D i j) ∧
    ∀ (i i' : Fin m) (j j' : Fin n), (i : ℕ) = j → (i' : ℕ) = j' → (i' : ℕ) = i + 1 →
      D i j ∣ D i' j'

 

@[book "cor:fab-elementary"]
theorem elementary_divisors (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) :=
  AddCommGroup.equiv_directSum_zmod_of_finite G

end Structure

section Applications

 

@[book "def:fab-exponent"]
noncomputable abbrev exponent (G : Type*) [Monoid G] : ℕ :=
  Monoid.exponent G

 

@[book "prop:fab-exponent-element"]
theorem exponent_element (G : Type*) [CommGroup G] [Finite G] :
    (∃ g : G, orderOf g = Monoid.exponent G) ∧ (IsCyclic G ↔ Monoid.exponent G = Nat.card G) :=
  ⟨Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite,
    IsCyclic.iff_exponent_eq_card⟩

 

@[book "prop:fab-field-cyclic"]
theorem field_units_cyclic (F : Type*) [Field F] (H : Subgroup Fˣ) [Finite H] :
    IsCyclic H ∧ ∀ (p : ℕ) [Fact p.Prime], IsCyclic (ZMod p)ˣ :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

 

@[book "prop:fab-units-structure"]
theorem units_prime_pow :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ, 1 ≤ k →
      IsCyclic (ZMod (p ^ k))ˣ ∧ Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1)) ∧
      ∀ k : ℕ, IsCyclic (ZMod (2 ^ k))ˣ ↔ k ≤ 2 := by
  refine ⟨fun p hp hp2 k hk => ⟨ZMod.isCyclic_units_of_prime_pow p hp hp2 k, ?_⟩,
    ZMod.isCyclic_units_two_pow_iff⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk]

 

@[book "lem:fab-one-plus-p"]
theorem one_add_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    (1 + p : ℤ) ^ (p ^ j) ≡ 1 + (p : ℤ) ^ (j + 1) [ZMOD (p : ℤ) ^ (j + 2)] := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hdvd : (p : ℤ) * p * p ∣ (p : ℤ) ^ p := by
    have h : (p : ℤ) * p * p = (p : ℤ) ^ 3 := by ring
    rw [h]
    exact pow_dvd_pow _ h3
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ℤ)) (v := (p : ℤ)) hp
    dvd_rfl hdvd 1 j
  rw [mul_one] at hy
  rw [hy, Int.modEq_iff_dvd]
  exact ⟨-y, by ring⟩

 

@[book "cor:fab-units-cyclic"]
theorem units_cyclic_iff (n : ℕ) :
    IsCyclic (ZMod n)ˣ ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m) :=
  ZMod.isCyclic_units_iff n

end Applications

end Math3.A3
```
-/

/-!
## A3 Chapter 9: Composition Series and the Jordan-Hölder Theorem

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch09CompositionSeries.lean) · 11 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 9 of the volume A3 Groups. Mathlib has the
Jordan-Hölder theorem only for abstract lattices (`JordanHolderLattice`), and it has no instance
for the subgroups of a group. So the module defines a subnormal series of a group, its factors,
composition series, equivalent series and refinements by itself.

A subnormal series is a sequence `G_0 ⊇ G_1 ⊇ ...` of subgroups with `G_0 = G` and `G_n = {e}`,
indexed by all of `ℕ`, in which each `G_{i+1}` is a normal subgroup of `G_i`. The terms after
`G_n` are all `{e}`, so the factors after the length are trivial groups.

The module proves the characterization of simple factors by maximal normal subgroups, unique
factorization in the form of the book, and the series of normal subgroups of a `p`-group. It does
not state `thm:jh-jordan-holder`, `lem:jh-zassenhaus`, `thm:jh-schreier`,
`cor:jh-any-group`, `prop:jh-existence`, `prop:jh-z-no-series`, `prop:jh-normal-factors` or
`cor:jh-product-factors`, which need the transfer of a series along a subgroup or a quotient.
Of `prop:jh-p-group-series` it proves the series, and not the remark on the composition factors.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Math3.A3.Ch08AbelianGroups

 

namespace Math3.A3

 

@[book "def:jh-subnormal-series"]
structure SubnormalSeries (G : Type*) [Group G] where
   
  length : ℕ
   
  term : ℕ → Subgroup G
   
  term_zero : term 0 = ⊤
   
  term_length : term length = ⊥
   
  term_succ_le : ∀ i, term (i + 1) ≤ term i
   
  normal : ∀ i, ((term (i + 1)).subgroupOf (term i)).Normal

namespace SubnormalSeries

variable {G : Type*} [Group G]

 
@[book "def:jh-factors"]
def factor (s : SubnormalSeries G) (i : ℕ) : Type _ :=
  s.term i ⧸ (s.term (i + 1)).subgroupOf (s.term i)

 
@[book "def:jh-factors"]
instance instGroupFactor (s : SubnormalSeries G) (i : ℕ) : Group (s.factor i) :=
  @QuotientGroup.Quotient.group _ _ _ (s.normal i)

 

@[book "def:jh-composition-series"]
def IsComposition (s : SubnormalSeries G) : Prop :=
  ∀ i < s.length, IsSimpleGroup (s.factor i)

 

@[book "def:jh-equivalent-series"]
def Equivalent (s t : SubnormalSeries G) : Prop :=
  s.length = t.length ∧ ∃ σ : Equiv.Perm (Fin s.length),
    ∀ i : Fin s.length, Nonempty (s.factor i ≃* t.factor (σ i))

 

@[book "def:jh-refinement"]
def IsRefinement (t s : SubnormalSeries G) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ f s.length ≤ t.length ∧ ∀ i ≤ s.length, t.term (f i) = s.term i

end SubnormalSeries

section Maximal

variable {G : Type*} [Group G]

 

def IsMaximalNormal (N : Subgroup G) : Prop :=
  N ≠ ⊤ ∧ ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤

 

@[book "lem:jh-maximal-simple"]
theorem quotient_isSimpleGroup_iff (N : Subgroup G) [N.Normal] (hN : N ≠ ⊤) :
    IsSimpleGroup (G ⧸ N) ↔ ∀ M : Subgroup G, M.Normal → N ≤ M → M = N ∨ M = ⊤ := by
  constructor
  · intro h M hM hNM
    have hmap : (M.map (QuotientGroup.mk' N)).Normal :=
      hM.map _ (QuotientGroup.mk'_surjective N)
    rcases h.eq_bot_or_eq_top_of_normal (M.map (QuotientGroup.mk' N)) with h1 | h1
    · left
      refine le_antisymm (fun x hx => ?_) hNM
      have hx' : (x : G ⧸ N) ∈ M.map (QuotientGroup.mk' N) := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
      rw [h1, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hx'
      exact hx'
    · right
      rw [eq_top_iff]
      intro x _
      have hx : (x : G ⧸ N) ∈ M.map (QuotientGroup.mk' N) := by
        rw [h1]
        exact Subgroup.mem_top _
      obtain ⟨y, hy, hxy⟩ := Subgroup.mem_map.mp hx
      have hxy' : (y : G ⧸ N) = x := hxy
      have hyx : y⁻¹ * x ∈ N := QuotientGroup.eq.mp hxy'
      simpa using M.mul_mem hy (hNM hyx)
  · intro h
    have hnt : Nontrivial (G ⧸ N) := by rwa [QuotientGroup.nontrivial_iff]
    refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := fun H hH => ?_ }
    have hle : N ≤ H.comap (QuotientGroup.mk' N) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact H.one_mem
    rcases h _ (hH.comap _) hle with h1 | h1
    · left
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx : x ∈ H.comap (QuotientGroup.mk' N) := hq
      rw [h1] at hx
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx)
    · right
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      have hx : x ∈ H.comap (QuotientGroup.mk' N) := by
        rw [h1]
        exact Subgroup.mem_top x
      exact hx

 

@[book "lem:jh-maximal-simple"]
theorem quotient_isSimpleGroup_iff_isMaximalNormal (N : Subgroup G) [N.Normal] :
    IsSimpleGroup (G ⧸ N) ↔ IsMaximalNormal N := by
  constructor
  · intro h
    have hN : N ≠ ⊤ := QuotientGroup.nontrivial_iff.mp h.toNontrivial
    exact ⟨hN, (quotient_isSimpleGroup_iff N hN).mp h⟩
  · intro h
    exact (quotient_isSimpleGroup_iff N h.1).mpr h.2

end Maximal

 

@[book "cor:jh-fta"]
theorem unique_factorization {l l' : List ℕ} (hl : ∀ p ∈ l, p.Prime) (hl' : ∀ p ∈ l', p.Prime)
    (h : l.prod = l'.prod) : l.Perm l' :=
  (Nat.primeFactorsList_unique h hl).trans (Nat.primeFactorsList_unique rfl hl').symm

section PGroup

variable {G : Type*} [Group G]

 

private theorem p_group_chain [Finite G] {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ H : Subgroup G, H.Normal → H.index = p ^ m →
      ∃ s : ℕ → Subgroup G, s 0 = ⊤ ∧ Antitone s ∧ (∀ i, (s i).Normal) ∧
        (∀ i, m ≤ i → s i = H) ∧ ∀ i ≤ m, (s i).index = p ^ i := by
  induction m with
  | zero =>
    intro H hHn hH
    refine ⟨fun _ => H, Subgroup.index_eq_one.mp (by rw [hH, pow_zero]), fun _ _ _ => le_rfl,
      fun _ => hHn, fun _ _ => rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hH
  | succ m ih =>
    intro H hHn hH
    have hQ : Nat.card (G ⧸ H) = p ^ (m + 1) := by rw [← Subgroup.index_eq_card, hH]
    have hnil : Group.IsNilpotent (G ⧸ H) := (IsPGroup.of_card hQ).isNilpotent
    have hdvd : p ∣ Nat.card (G ⧸ H) := by
      rw [hQ]
      exact dvd_pow_self p m.succ_ne_zero
    obtain ⟨L, hLcard, hLn⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hdvd
    have hKi : (L.comap (QuotientGroup.mk' H)).index = p ^ m := by
      have h1 := L.card_mul_index
      rw [hLcard, hQ, pow_succ'] at h1
      rw [L.index_comap_of_surjective (QuotientGroup.mk'_surjective H)]
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos h1
    have hHK : H ≤ L.comap (QuotientGroup.mk' H) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact L.one_mem
    obtain ⟨s, hs0, hsa, hsn, hsm, hsi⟩ := ih _ (hLn.comap _) hKi
    refine ⟨fun i => if i ≤ m then s i else H, by simp [hs0], ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j ≤ m
      · have hi : i ≤ m := hij.trans hj
        simp only [hj, hi, ↓reduceIte]
        exact hsa hij
      · by_cases hi : i ≤ m
        · simp only [hj, hi, ↓reduceIte]
          exact hHK.trans ((hsm m le_rfl).ge.trans (hsa hi))
        · simp only [hj, hi, ↓reduceIte, le_refl]
    · intro i
      by_cases hi : i ≤ m
      · simp only [hi, ↓reduceIte]
        exact hsn i
      · simp only [hi, ↓reduceIte]
        exact hHn
    · intro i hi
      have hi' : ¬i ≤ m := by omega
      simp only [hi', ↓reduceIte]
    · intro i hi
      by_cases hi' : i ≤ m
      · simp only [hi', ↓reduceIte]
        exact hsi i hi'
      · simp only [hi', ↓reduceIte]
        obtain rfl : i = m + 1 := by omega
        exact hH

 

@[book "prop:jh-p-group-series"]
theorem p_group_series [Finite G] {p n : ℕ} [Fact p.Prime] (h : Nat.card G = p ^ n) :
    ∃ s : ℕ → Subgroup G, s 0 = ⊤ ∧ s n = ⊥ ∧ Antitone s ∧ (∀ i, (s i).Normal) ∧
      ∀ i ≤ n, Nat.card (s i) = p ^ (n - i) := by
  obtain ⟨s, hs0, hsa, hsn, hsm, hsi⟩ :=
    p_group_chain n (⊥ : Subgroup G) inferInstance (by rw [Subgroup.index_bot, h])
  refine ⟨s, hs0, hsm n le_rfl, hsa, hsn, fun i hi => ?_⟩
  have h1 := (s i).card_mul_index
  rw [hsi i hi, h, ← Nat.sub_add_cancel hi, pow_add] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos i) h1

end PGroup

end Math3.A3
```
-/

/-!
## A3 Chapter 10: Solvable and Nilpotent Groups

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch10SolvableNilpotent.lean) · 25 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 10 of the volume A3 Groups. It uses the
names of Mathlib: `Group.IsSolvable` for solvable groups, `Subgroup.derivedSeries` for the derived
series, `Group.IsNilpotent` for nilpotent groups, `Subgroup.IsDescendingCentralSeries` for central
series, `Subgroup.lowerCentralSeries` and `Subgroup.upperCentralSeries` for the two central
series, `Group.nilpotencyClass` for the class, and `NormalizerCondition` for the condition that
normalizers grow.

Mathlib defines a solvable group by its derived series. The module proves that this agrees with
the definition of the book by a subnormal series with abelian factors (`isSolvable_iff_series`).
The lower central series of Mathlib starts at index `0`, so `γ_{i+1}` of the book is
`Subgroup.lowerCentralSeries ⊤ i`.

The module does not state `prop:solv-composition`, which needs the composition series of
Chapter 9, `cor:solv-pq`, a case analysis with the Sylow theorems, or the theorems of Burnside
(`thm:solv-burnside`) and of Feit and Thompson (`thm:solv-feit-thompson`), which are not in
Mathlib.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Math3.A3.Ch09CompositionSeries

 

namespace Math3.A3

section Solvable

variable (G : Type*) [Group G]

 

@[book "def:solv-solvable"]
abbrev IsSolvableGroup : Prop :=
  Group.IsSolvable G

 

@[book "def:solv-derived-series"]
abbrev derived (i : ℕ) : Subgroup G :=
  Subgroup.derivedSeries G i

variable {G}

 

@[book "lem:solv-derived-normal"]
theorem derived_map_mulEquiv (φ : G ≃* G) (i : ℕ) :
    (Subgroup.derivedSeries G i).map φ.toMonoidHom = Subgroup.derivedSeries G i :=
  Subgroup.map_derivedSeries_eq (f := φ.toMonoidHom) φ.surjective i

 
@[book "lem:solv-derived-normal"]
theorem derived_normal (i : ℕ) : (Subgroup.derivedSeries G i).Normal :=
  inferInstance

 
theorem quotient_comm_iff (H K : Subgroup G) [(K.subgroupOf H).Normal] :
    (∀ x y : H ⧸ K.subgroupOf H, x * y = y * x) ↔ ⁅H, H⁆ ≤ K := by
  constructor
  · intro h
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have hab := h (QuotientGroup.mk ⟨a, ha⟩) (QuotientGroup.mk ⟨b, hb⟩)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
      Subgroup.mem_subgroupOf] at hab
    convert hab using 1
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]
  · intro h x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq_iff_div_mem,
      Subgroup.mem_subgroupOf]
    have hc := Subgroup.commutator_le.mp h a a.2 b b.2
    convert hc using 1
    simp [commutatorElement_def, div_eq_mul_inv, mul_assoc]

 

@[book "prop:solv-derived-criterion"]
theorem derived_le_term (s : SubnormalSeries G) (hs : ∀ i (x y : s.factor i), x * y = y * x) :
    ∀ i, Subgroup.derivedSeries G i ≤ s.term i
  | 0 => by rw [Subgroup.derivedSeries_zero, s.term_zero]
  | i + 1 => by
    have := s.normal i
    rw [Subgroup.derivedSeries_succ]
    exact (Subgroup.commutator_mono (derived_le_term s hs i) (derived_le_term s hs i)).trans
      ((quotient_comm_iff _ _).mp (hs i))

 

@[book "prop:solv-derived-criterion"]
theorem isSolvable_iff_series :
    Group.IsSolvable G ↔ ∃ s : SubnormalSeries G, ∀ i (x y : s.factor i), x * y = y * x := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp h
    refine ⟨{ length := n
              term := Subgroup.derivedSeries G
              term_zero := Subgroup.derivedSeries_zero G
              term_length := hn
              term_succ_le := fun i => Subgroup.derivedSeries_antitone G (Nat.le_succ i)
              normal := fun i => inferInstance }, fun i => ?_⟩
    exact (quotient_comm_iff _ _).mpr (Subgroup.derivedSeries_succ G i).le
  · rintro ⟨s, hs⟩
    exact (Group.isSolvable_def G).mpr
      ⟨s.length, le_bot_iff.mp ((derived_le_term s hs s.length).trans s.term_length.le)⟩

 
theorem perm_not_solvable {n : ℕ} (hn : 5 ≤ n) : ¬Group.IsSolvable (Equiv.Perm (Fin n)) := by
  apply Equiv.Perm.not_isSolvable (Fin n)
  rw [Cardinal.mk_fin]
  exact_mod_cast hn

 

@[book "thm:solv-sn"]
theorem solv_sn (n : ℕ) :
    (Group.IsSolvable (Equiv.Perm (Fin n)) ↔ n ≤ 4) ∧
    (5 ≤ n → commutator (Equiv.Perm (Fin n)) = alternatingGroup (Fin n) ∧
      ⁅alternatingGroup (Fin n), alternatingGroup (Fin n)⁆ = alternatingGroup (Fin n)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h5 => ?_⟩
  · by_contra hn
    exact perm_not_solvable (by omega) h
  · have : Group.IsSolvable (alternatingGroup (Fin n)) :=
      alternatingGroup.isSolvable (by simpa using h)
    exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin n)).subtype Equiv.Perm.sign
      fun x hx => ⟨⟨x, hx⟩, rfl⟩
  · have h5' : 5 ≤ Nat.card (Fin n) := by simpa using h5
    exact ⟨alternatingGroup.commutator_perm_eq h5', commutator_alternatingGroup_eq_self h5'⟩

 

@[book "thm:solv-closure"]
theorem solvable_closure (H N : Subgroup G) [N.Normal] :
    (Group.IsSolvable G → Group.IsSolvable H) ∧
      (Group.IsSolvable G → Group.IsSolvable (G ⧸ N)) ∧
        (Group.IsSolvable N → Group.IsSolvable (G ⧸ N) → Group.IsSolvable G) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance,
    fun _ _ => Group.isSolvable_of_subgroup_quotient N⟩

 

@[book "cor:solv-product"]
theorem prod_solvable_iff (H K : Type*) [Group H] [Group K] :
    Group.IsSolvable (H × K) ↔ Group.IsSolvable H ∧ Group.IsSolvable K := by
  constructor
  · intro _
    exact ⟨Group.isSolvable_of_surjective (f := MonoidHom.fst H K) fun x => ⟨(x, 1), rfl⟩,
      Group.isSolvable_of_surjective (f := MonoidHom.snd H K) fun x => ⟨(1, x), rfl⟩⟩
  · rintro ⟨_, _⟩
    infer_instance

 

@[book "cor:solv-product"]
theorem semidirect_solvable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
    [Group.IsSolvable N] [Group.IsSolvable H] : Group.IsSolvable (N ⋊[φ] H) :=
  Group.isSolvable_of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.range_inl_eq_ker_rightHom.ge

 

@[book "lem:solv-simple"]
theorem simple_solvable_prime_card [IsSimpleGroup G] [Group.IsSolvable G] :
    (Nat.card G).Prime := by
  have hc : ∀ a b : G, a * b = b * a := IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance
  have : IsMulCommutative G := ⟨⟨hc⟩⟩
  exact Group.is_simple_iff_prime_card.mp inferInstance

end Solvable

section Nilpotent

variable (G : Type*) [Group G]

 

@[book "def:solv-central-series"]
def IsCentralSeries (H : ℕ → Subgroup G) (n : ℕ) : Prop :=
  Subgroup.IsDescendingCentralSeries H ∧ H n = ⊥

 

@[book "def:solv-nilpotent"]
abbrev IsNilpotentGroup : Prop :=
  Group.IsNilpotent G

 

@[book "def:solv-lower-central"]
abbrev lowerCentral (i : ℕ) : Subgroup G :=
  Subgroup.lowerCentralSeries ⊤ i

 

@[book "def:solv-upper-central"]
abbrev upperCentral (i : ℕ) : Subgroup G :=
  Subgroup.upperCentralSeries G i

 

@[book "def:solv-class"]
noncomputable abbrev nilpotencyClass : ℕ :=
  Group.nilpotencyClass G

variable {G}

 
theorem isNilpotent_iff_centralSeries :
    Group.IsNilpotent G ↔ ∃ (H : ℕ → Subgroup G) (n : ℕ), IsCentralSeries G H n := by
  rw [Subgroup.nilpotent_iff_finite_descending_central_series]
  constructor
  · rintro ⟨n, H, hH, hn⟩
    exact ⟨H, n, hH, hn⟩
  · rintro ⟨H, n, hH, hn⟩
    exact ⟨n, H, hH, hn⟩

 
@[book "prop:solv-nilpotent-solvable"]
theorem nilpotent_solvable [Group.IsNilpotent G] : Group.IsSolvable G :=
  inferInstance

 

@[book "prop:solv-lower-upper"]
theorem lower_le_central {H : ℕ → Subgroup G} (hH : Subgroup.IsDescendingCentralSeries H)
    (i : ℕ) : Subgroup.lowerCentralSeries ⊤ i ≤ H i :=
  Subgroup.descending_central_series_ge_lower H hH i

 

@[book "prop:solv-lower-upper"]
theorem central_le_upper {H : ℕ → Subgroup G} {n : ℕ} (hH : IsCentralSeries G H n) (i : ℕ) :
    H (n - i) ≤ Subgroup.upperCentralSeries G i :=
  Subgroup.ascending_central_series_le_upper _
    (Subgroup.is_ascending_rev_series_of_is_descending (hn := hH.2) (hdesc := hH.1)) i

 

@[book "prop:solv-lower-upper"]
theorem lower_eq_bot_iff_upper_eq_top (c : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup G) c = ⊥ ↔ Subgroup.upperCentralSeries G c = ⊤ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top

 
@[book "prop:solv-p-group-nilpotent"]
theorem p_group_nilpotent [Finite G] {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) :
    Group.IsNilpotent G :=
  h.isNilpotent

 

@[book "prop:solv-normalizers-grow"]
theorem normalizer_grows [Group.IsNilpotent G] (H : Subgroup G) (hH : H ≠ ⊤) :
    H < Subgroup.normalizer (H : Set G) :=
  Group.normalizerCondition_of_isNilpotent H (lt_top_iff_ne_top.mpr hH)

 

@[book "thm:solv-finite-nilpotent"]
theorem finite_nilpotent_tfae [Finite G] :
    List.TFAE
      [Group.IsNilpotent G, NormalizerCondition G, ∀ H : Subgroup G, IsCoatom H → H.Normal,
        ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p G), (P : Subgroup G).Normal,
        Nonempty
          ((∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, (P : Subgroup G)) ≃* G)] :=
  Group.isNilpotent_of_finite_tfae

 

@[book "cor:solv-coprime-commute"]
theorem coprime_commute [Group.IsNilpotent G] {x y : G} (h : (orderOf x).Coprime (orderOf y)) :
    Commute x y :=
  Group.IsNilpotent.commute_of_orderOf_coprime h

end Nilpotent

end Math3.A3
```
-/

/-!
## A3 Chapter 11: Free Groups and Presentations

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch11FreeGroups.lean) · 17 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves the results of Chapter 11 of the volume A3 Groups. It uses the
names of Mathlib: a word is a list `List (S × Bool)`, in which `(s, true)` is the letter `s` and
`(s, false)` is the letter `s⁻¹`. `FreeGroup.Red.Step` is an elementary reduction,
`FreeGroup.IsReduced` says that a word is reduced, and `FreeGroup.reduce` gives the reduced form.
The free group is `FreeGroup S`, its universal property is `FreeGroup.lift`, the normal closure is
`Subgroup.normalClosure`, and the group with a presentation is `PresentedGroup R`, with the map
`PresentedGroup.toGroup` of von Dyck's theorem. The Nielsen-Schreier theorem is the instance
`Subgroup.isFreeGroupOfIsFreeGroup`.

The module does not state the Todd-Coxeter method (`def:pres-coset-table`,
`prop:pres-todd-coxeter`), the Schreier index formula (`prop:pres-schreier-index`), or the word
problem with the Novikov-Boone theorem (`def:pres-word-problem`, `thm:pres-novikov-boone`). Of
`prop:pres-dihedral` it proves that the group with the presentation maps onto `D_n`, which is the
lower bound `|P| ≥ 2n`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Finsupp.Defs
import Math3.A3.Ch10SolvableNilpotent

 

namespace Math3.A3

section Words

variable {S : Type*}

 

@[book "def:pres-word"]
abbrev Word (S : Type*) : Type _ :=
  List (S × Bool)

 

@[book "def:pres-reduced"]
abbrev IsReducedWord (w : Word S) : Prop :=
  FreeGroup.IsReduced w

 

@[book "def:pres-reduced"]
abbrev ElementaryReduction : Word S → Word S → Prop :=
  FreeGroup.Red.Step

 

@[book "thm:pres-reduced-unique"]
theorem reduced_form_unique (w : Word S) : ∃! v : Word S, FreeGroup.Red w v ∧ IsReducedWord v := by
  classical
  refine ⟨FreeGroup.reduce w,
    ⟨FreeGroup.reduce.red, FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem⟩, ?_⟩
  rintro v ⟨hv, hred⟩
  rw [← hred.reduce_eq]
  exact (FreeGroup.reduce.eq_of_red hv).symm

 

@[book "def:pres-free-group"]
abbrev FreeGrp (S : Type*) : Type _ :=
  FreeGroup S

 

@[book "prop:pres-free-is-group"]
theorem free_one_inv :
    (1 : FreeGroup S) = FreeGroup.mk [] ∧
      ∀ L : Word S, (FreeGroup.mk L)⁻¹ = FreeGroup.mk (FreeGroup.invRev L) :=
  ⟨FreeGroup.one_eq_mk, fun _ => FreeGroup.inv_mk⟩

 

@[book "thm:pres-universal"]
theorem universal_property {G : Type*} [Group G] (f : S → G) :
    ∃! φ : FreeGroup S →* G, ∀ s, φ (FreeGroup.of s) = f s :=
  ⟨FreeGroup.lift f, fun _ => FreeGroup.lift_apply_of,
    fun g hg => MonoidHom.ext fun _ => FreeGroup.lift_unique g hg⟩

 

@[book "prop:pres-every-group"]
theorem quotient_of_free {G : Type*} [Group G] (T : Set G) (hT : Subgroup.closure T = ⊤) :
    ∃ N : Subgroup (FreeGroup T), ∃ _ : N.Normal, Nonempty (FreeGroup T ⧸ N ≃* G) := by
  have hs : Function.Surjective (FreeGroup.lift ((↑) : T → G)) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, Subtype.range_coe]
    exact hT
  exact ⟨_, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ hs⟩⟩

 
@[book "prop:pres-rank"]
theorem rank_eq {T : Type*} (e : FreeGroup S ≃* FreeGroup T) : Nat.card S = Nat.card T :=
  Nat.card_congr (Equiv.ofFreeGroupEquiv e)

end Words

section Presentations

 

@[book "def:pres-normal-closure"]
abbrev normalClosure {F : Type*} [Group F] (R : Set F) : Subgroup F :=
  Subgroup.normalClosure R

 

@[book "prop:pres-normal-closure"]
theorem normalClosure_smallest {F : Type*} [Group F] (R : Set F) :
    (Subgroup.normalClosure R).Normal ∧ R ⊆ Subgroup.normalClosure R ∧
      ∀ N : Subgroup F, N.Normal → R ⊆ N → Subgroup.normalClosure R ≤ N :=
  ⟨inferInstance, Subgroup.subset_normalClosure, fun _ _ h => Subgroup.normalClosure_le_normal h⟩

variable {S : Type*}

 

@[book "def:pres-presentation"]
abbrev Presented (R : Set (FreeGroup S)) : Type _ :=
  PresentedGroup R

 

@[book "def:pres-relator"]
def relator (u v : FreeGroup S) : FreeGroup S :=
  u * v⁻¹

 
theorem relation_holds {R : Set (FreeGroup S)} {u v : FreeGroup S} (h : relator u v ∈ R) :
    PresentedGroup.mk R u = PresentedGroup.mk R v :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem h

 

@[book "thm:pres-dyck"]
theorem von_dyck {R : Set (FreeGroup S)} {G : Type*} [Group G] (f : S → G)
    (h : ∀ r ∈ R, FreeGroup.lift f r = 1) :
    (∃! φ : PresentedGroup R →* G, ∀ s, φ (PresentedGroup.of s) = f s) ∧
      (Subgroup.closure (Set.range f) = ⊤ → Function.Surjective (PresentedGroup.toGroup h) ∧
        (Finite (PresentedGroup R) → Nat.card G ≤ Nat.card (PresentedGroup R))) := by
  refine ⟨⟨PresentedGroup.toGroup h, fun _ => PresentedGroup.toGroup.of h,
    fun g hg => PresentedGroup.ext fun s => by rw [hg, PresentedGroup.toGroup.of h]⟩,
    fun hgen => ?_⟩
  have hs : Function.Surjective (PresentedGroup.toGroup h) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    exact ⟨PresentedGroup.of s, PresentedGroup.toGroup.of h⟩
  exact ⟨hs, fun _ => Nat.card_le_card_of_surjective _ hs⟩

 

def dihedralRels (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ n, FreeGroup.of 1 ^ 2, (FreeGroup.of 1 * FreeGroup.of 0) ^ 2}

 

theorem dihedral_presentation_onto (n : ℕ) [NeZero n] :
    ∃ φ : PresentedGroup (dihedralRels n) →* DihedralGroup n, Function.Surjective φ ∧
      φ (PresentedGroup.of 0) = DihedralGroup.r 1 ∧
        φ (PresentedGroup.of 1) = DihedralGroup.sr 0 := by
  let f : Fin 2 → DihedralGroup n := ![DihedralGroup.r 1, DihedralGroup.sr 0]
  have h : ∀ r ∈ dihedralRels n, FreeGroup.lift f r = 1 := by
    rintro _ (rfl | rfl | rfl)
    · simp [f]
    · simp [f, pow_two]
    · simp [f, pow_two, DihedralGroup.sr_mul_r]
  refine ⟨PresentedGroup.toGroup h, ?_, by rw [PresentedGroup.toGroup.of h]; rfl,
    by rw [PresentedGroup.toGroup.of h]; rfl⟩
  rintro (i | i)
  · refine ⟨PresentedGroup.of 0 ^ i.val, ?_⟩
    rw [map_pow, PresentedGroup.toGroup.of h]
    simp [f]
  · refine ⟨PresentedGroup.of 1 * PresentedGroup.of 0 ^ i.val, ?_⟩
    rw [map_mul, map_pow, PresentedGroup.toGroup.of h, PresentedGroup.toGroup.of h]
    simp [f, DihedralGroup.sr_mul_r]

 
def gridRels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹}

 

@[book "prop:pres-z2"]
theorem grid_presentation : Nonempty (PresentedGroup gridRels ≃* Multiplicative (ℤ × ℤ)) := by
  let f : Fin 2 → Multiplicative (ℤ × ℤ) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have h : ∀ r ∈ gridRels, FreeGroup.lift f r = 1 := by
    rintro _ rfl
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_comm (f 0) (f 1)]
    group
  have hc : Commute (PresentedGroup.of 0 : PresentedGroup gridRels) (PresentedGroup.of 1) := by
    have h1 := PresentedGroup.one_of_mem (rels := gridRels) (Set.mem_singleton _)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp (by rw [commutatorElement_def]; exact h1)
  let ψ : Multiplicative (ℤ × ℤ) →* PresentedGroup gridRels :=
    { toFun := fun x =>
        (PresentedGroup.of 0 : PresentedGroup gridRels) ^ (Multiplicative.toAdd x).1 *
          PresentedGroup.of 1 ^ (Multiplicative.toAdd x).2
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
        congr 1
        rw [← mul_assoc, ← mul_assoc, (hc.zpow_zpow _ _).eq] }
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup h) ψ ?_ ?_⟩
  · refine PresentedGroup.ext fun i => ?_
    fin_cases i <;> simp [ψ, f, PresentedGroup.toGroup.of h]
  · refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, ψ, MonoidHom.coe_mk, OneHom.coe_mk,
      map_mul, map_zpow, PresentedGroup.toGroup.of h]
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ ?_ <;> simp [f]

 
@[book "thm:pres-nielsen-schreier"]
theorem nielsen_schreier {S : Type*} (H : Subgroup (FreeGroup S)) : IsFreeGroup H :=
  inferInstance

end Presentations

end Math3.A3
```
-/

/-!
## A3 Chapter 12: Groups of Small Order

[Original Lean source](https://github.com/tamnd/math3-lean/blob/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3/A3/Ch12SmallGroups.lean) · 6 book-linked declarations.

Source orientation by Duc-Tam Nguyen, Apache 2.0.

This module states and proves results of Chapter 12 of the volume A3 Groups. It uses the names of
Mathlib: `isCyclic_of_prime_card` and `zmodCyclicMulEquiv` for groups of prime order,
`IsPGroup.isMulCommutative_of_card_eq_prime_sq` for groups of order `p^2`, `QuaternionGroup 3`
for the dicyclic group of order 12, and `Equiv.Perm.eq_alternatingGroup_of_index_eq_two` for the
subgroups of index 2 in `S_n`.

The module does not state the full classifications: `prop:cls-2p`, part 2 of `thm:cls-pq`,
`thm:cls-order-eight`, `thm:cls-order-twelve`, the table `thm:cls-table`, `prop:cls-profiles-differ`
and `prop:cls-p-cubed`. Of `prop:cls-prime` it proves the isomorphism with `ℤ/p` but not the order
profile. Of `prop:cls-p-squared` it proves that the group is abelian, and that it is cyclic or
has exponent `p`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.

```text
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.SetTheory.Cardinal.Finite
import Math3.A3.Ch05Sylow
import Math3.A3.Ch11FreeGroups

 

namespace Math3.A3

variable {G : Type*} [Group G]

variable (G) in
 

@[book "def:cls-order-profile"]
noncomputable def orderProfile (d : ℕ) : ℕ :=
  Nat.card {g : G // orderOf g = d}

 

@[book "prop:cls-prime"]
theorem prime_order_iso {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) :
    Nonempty (G ≃* Multiplicative (ZMod p)) := by
  subst hG
  exact ⟨(zmodCyclicMulEquiv (isCyclic_of_prime_card rfl)).symm⟩

 

theorem p_squared {p : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ 2) :
    (∀ a b : G, a * b = b * a) ∧ (IsCyclic G ∨ ∀ g : G, g ^ p = 1) := by
  refine ⟨fun a b => (IsPGroup.isMulCommutative_of_card_eq_prime_sq hG).is_comm.comm a b, ?_⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero 2 hp.out.ne_zero)
  by_cases h : ∃ g : G, orderOf g = p ^ 2
  · obtain ⟨g, hg⟩ := h
    exact Or.inl (isCyclic_of_orderOf_eq_card g (hg.trans hG.symm))
  · push Not at h
    refine Or.inr fun g => ?_
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp (hG ▸ orderOf_dvd_natCard g)
    have hk1 : k ≤ 1 := by
      by_contra hc
      exact h g (by rw [hk', show k = 2 by omega])
    rw [← orderOf_dvd_iff_pow_eq_one, hk']
    exact (pow_dvd_pow p hk1).trans (pow_one p).dvd

 

@[book "thm:cls-pq"]
theorem pq_cyclic {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p < q) (hdvd : ¬p ∣ q - 1)
    (hG : Nat.card G = p * q) : IsCyclic G :=
  order_pq_cyclic hpq hdvd hG

 

@[book "def:cls-dicyclic"]
abbrev Dic3 : Type :=
  QuaternionGroup 3

 
theorem card_dic3 : Nat.card Dic3 = 12 := by
  rw [Nat.card_eq_fintype_card]
  exact QuaternionGroup.card

 

@[book "lem:cls-s4-twelve"]
theorem s4_twelve (H : Subgroup (Equiv.Perm (Fin 4))) (hH : Nat.card H = 12) :
    H = alternatingGroup (Fin 4) := by
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have h : 12 * H.index = 24 := by
    rw [← hH, H.card_mul_index, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  omega

end Math3.A3
```
-/
