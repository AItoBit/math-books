/-
Copyright (c) 2026 Duc-Tam Nguyen and contributors.
Based on Math 3.0 exercise statements and solutions, Apache License 2.0.
Source: https://github.com/tamnd/math3-lean/tree/a72f6ea624b156b66edc755c8a7294cccfe05514/Math3
Reading edition removes unfinished exercise stubs and source comments.
See licenses/Math3-Apache-2.0.txt.
-/
import Math3.A3.Ch11FreeGroups

section


namespace Math3.Exercises.A3

open Math3.A3

 

@[book "exr:pres-torsion-free"]
def PresTorsionFree : Prop :=
  ∀ (S : Type) (w : FreeGroup S), w ≠ 1 → ∀ n : ℕ, 0 < n → w ^ n ≠ 1

 


 

@[book "exr:pres-universal-unique"]
def PresUniversalUnique : Prop :=
  ∀ (S G : Type) [Group G] (ι : S → G),
    (∀ (K : Type) [Group K] (f : S → K), ∃! φ : G →* K, ∀ s, φ (ι s) = f s) →
      ∃ e : FreeGroup S ≃* G, ∀ s, e (FreeGroup.of s) = ι s

 


 

@[book "exr:pres-abelianize-free"]
def PresAbelianizeFree : Prop :=
  ∀ n : ℕ, Nonempty (Group.Abelianization (FreeGroup (Fin n)) ≃* Multiplicative (Fin n → ℤ))

 


end Math3.Exercises.A3

end

section
namespace Math3.Solutions.A3

open Math3.A3 Math3.Exercises.A3

 

@[book "exr:pres-torsion-free"]
theorem presTorsionFree : PresTorsionFree := by
  intro S w hw n hn h
  exact hw (HasUniqueRoots.pow_left_injective hn.ne' (h.trans (one_pow n).symm))

 

@[book "exr:pres-universal-unique"]
theorem presUniversalUnique : PresUniversalUnique := by
  intro S G _ ι hu
  obtain ⟨φ, hφ, -⟩ := hu (FreeGroup S) FreeGroup.of
  obtain ⟨χ, -, hχ⟩ := hu G ι
  let ψ : FreeGroup S →* G := FreeGroup.lift ι
  have h1 : φ.comp ψ = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun s => by simp [ψ, hφ]
  have h2 : ψ.comp φ = MonoidHom.id G := by
    rw [hχ (ψ.comp φ) (fun s => by simp [ψ, hφ]), hχ (MonoidHom.id G) (fun s => rfl)]
  exact ⟨MonoidHom.toMulEquiv ψ φ h1 h2, fun s => FreeGroup.lift_apply_of⟩

 

@[book "exr:pres-abelianize-free"]
theorem presAbelianizeFree : PresAbelianizeFree := fun n =>
  ⟨AddEquiv.toMultiplicative ((FreeAbelianGroup.equivFinsupp (Fin n)).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv)⟩

end Math3.Solutions.A3

end
