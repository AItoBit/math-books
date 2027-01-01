import Std

set_option warningAsError true

namespace C26.SketchRank

/-! Chapter 22. Rank preservation after a sketch and a coordinate change.

The energy is a squared distance in the intended application. The argument
only needs separation and a one-sided embedding certificate. It applies to
redundant ambient coordinates as well as square coordinate changes.
-/

theorem equality_of_zero_energy {W : Type} (e : W → W → Nat)
    (separates : ∀ x y, e x y = 0 → x = y)
    (x y : W) (bound : e x y ≤ 0) : x = y :=
  separates x y (Nat.eq_zero_of_le_zero bound)

theorem sketch_injective {V W Z : Type}
    (A : V → W) (T : W → Z)
    (e : W → W → Nat) (f : Z → Z → Nat)
    (separates : ∀ x y, e x y = 0 → x = y)
    (diagonal : ∀ z, f z z = 0)
    (lower : ∀ u v, e (A u) (A v) ≤ 3 * f (T (A u)) (T (A v)))
    (full : ∀ u v, A u = A v → u = v) :
    ∀ u v, T (A u) = T (A v) → u = v := by
  intro u v h
  have b := lower u v
  rw [h, diagonal] at b
  exact full u v (equality_of_zero_energy e separates _ _ (by simpa using b))

theorem inverse_injective {V : Type} (R S : V → V)
    (rightInverse : ∀ x, R (S x) = x) :
    ∀ x y, S x = S y → x = y := by
  intro x y h
  have := congrArg R h
  simpa only [rightInverse] using this

theorem changed_sketch_injective {V W Z : Type}
    (A : V → W) (T : W → Z) (S R : V → V)
    (rightInverse : ∀ x, R (S x) = x)
    (e : W → W → Nat) (f : Z → Z → Nat)
    (separates : ∀ x y, e x y = 0 → x = y)
    (diagonal : ∀ z, f z z = 0)
    (lower : ∀ u v, e (A u) (A v) ≤ 3 * f (T (A u)) (T (A v)))
    (full : ∀ u v, A u = A v → u = v) :
    ∀ u v, T (A (S u)) = T (A (S v)) → u = v := by
  intro u v h
  exact inverse_injective R S rightInverse u v
    (sketch_injective A T e f separates diagonal lower full (S u) (S v) h)

theorem changed_lower {V W Z : Type}
    (A : V → W) (T : W → Z) (S : V → V)
    (e : W → W → Nat) (f : Z → Z → Nat)
    (lower : ∀ u v, e (A u) (A v) ≤ 3 * f (T (A u)) (T (A v))) :
    ∀ u v, e (A (S u)) (A (S v)) ≤ 3 * f (T (A (S u))) (T (A (S v))) :=
  fun u v => lower (S u) (S v)

/-- Squared Euclidean distance on integral coordinate pairs. -/
def energy₂ (x y : Int × Int) : Nat :=
  (x.1 - y.1).natAbs ^ 2 + (x.2 - y.2).natAbs ^ 2

theorem energy₂_diagonal (x : Int × Int) : energy₂ x x = 0 := by
  simp [energy₂]

theorem energy₂_separates (x y : Int × Int) (h : energy₂ x y = 0) : x = y := by
  have hh : (x.1 - y.1).natAbs ^ 2 + (x.2 - y.2).natAbs ^ 2 = 0 := h
  have h₁ : (x.1 - y.1).natAbs ^ 2 = 0 := by omega
  have h₂ : (x.2 - y.2).natAbs ^ 2 = 0 := by omega
  have a : x.1 = y.1 := Int.sub_eq_zero.mp
    (Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp h₁).1))
  have b : x.2 = y.2 := Int.sub_eq_zero.mp
    (Int.natAbs_eq_zero.mp ((Nat.pow_eq_zero.mp h₂).1))
  exact Prod.ext a b

/-- Keeping only the first coordinate destroys rank on the whole plane. -/
theorem coordinate_drop_collision :
    ∃ x y : Int × Int, x ≠ y ∧ x.1 = y.1 := by
  exact ⟨(0, 0), (0, 1), by decide, rfl⟩

/-- Any positive lower distortion certificate rules out the collision above. -/
theorem coordinate_drop_no_certificate :
    ¬ (∀ x y : Int × Int, energy₂ x y ≤ 3 * (x.1 - y.1).natAbs ^ 2) := by
  intro h
  have bad := h (0, 0) (0, 1)
  exact (by decide : ¬ (energy₂ (0, 0) (0, 1) ≤ 3 * ((0 : Int) - 0).natAbs ^ 2)) bad

#print axioms energy₂_diagonal
#print axioms energy₂_separates
#print axioms coordinate_drop_collision
#print axioms coordinate_drop_no_certificate

#print axioms equality_of_zero_energy
#print axioms sketch_injective
#print axioms inverse_injective
#print axioms changed_sketch_injective
#print axioms changed_lower

end C26.SketchRank
