import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exact sequences and homology

A selective study edition for Duc-Tam Nguyen, *Math 3.0*, A10,
*Homological Algebra*, version 0.1.93 (2026). Source and adaptation are
licensed CC BY-NC-SA 4.0. The prose and exercises are newly written.
-/
namespace AItoBit.HomologicalStudy2026

variable {R A B C D : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-!
## 1. Exactness at a middle term

A pair of maps is exact at its middle term when the vectors killed by
the second map are precisely those coming from the first. The two
directions of this equivalence encode two separate proof obligations.
-/
def ExactAt (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  ∀ y, g y = 0 ↔ ∃ x, f x = y

theorem compositeZero {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) (x : A) : g (f x) = 0 :=
  (h _).2 ⟨x, rfl⟩

theorem liftCycle {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) (y : B) (hy : g y = 0) : ∃ x, f x = y :=
  (h y).1 hy

theorem imageInKernel {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) : LinearMap.range f ≤ LinearMap.ker g := by
  rintro y ⟨x, rfl⟩
  exact compositeZero h x

theorem exactFromLifts {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (zero : ∀ x, g (f x) = 0)
    (lift : ∀ y, g y = 0 → ∃ x, f x = y) : ExactAt f g := by
  intro y
  constructor
  · exact lift y
  · rintro ⟨x, rfl⟩
    exact zero x

/-! Exercise. Exactness after the zero map says that the next map is
injective. The converse follows by choosing a preimage. -/
theorem exerciseInjective (g : B →ₗ[R] C) :
    ExactAt (0 : A →ₗ[R] B) g ↔ Function.Injective g := by
  constructor
  · intro h x y he
    apply sub_eq_zero.mp
    have hz : g (x-y) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨a, ha⟩ := (h _).1 hz
    simpa using ha.symm
  · intro hi y
    constructor
    · intro hy
      have hy' : y = 0 := hi (by simpa using hy)
      exact ⟨0, by simp [hy']⟩
    · rintro ⟨x, hx⟩
      rw [← hx]
      simp

/-!
## 2. Transporting exactness

Changing the coordinates of the middle term should preserve the
condition. A surjective change on the input side and an injective
change on the output side suffice.
-/
theorem exactAfterSurjection {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) (u : D →ₗ[R] A) (hu : Function.Surjective u) :
    ExactAt (f.comp u) g := by
  intro y
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := (h y).1 hy
    obtain ⟨d, hd⟩ := hu a
    exact ⟨d, by change f (u d) = y; rw [hd, ha]⟩
  · rintro ⟨d, hd⟩
    apply (h y).2
    exact ⟨u d, hd⟩

theorem exactBeforeInjection {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) (v : C →ₗ[R] D) (hv : Function.Injective v) :
    ExactAt f (v.comp g) := by
  intro y
  constructor
  · intro hy
    apply (h y).1
    apply hv
    simpa using hy
  · intro hy
    change v (g y) = 0
    rw [(h y).2 hy, map_zero]

/-! Exercise. Exactness forces the incoming map to vanish if the
outgoing map is injective. -/
theorem exerciseVanishing {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (h : ExactAt f g) (hg : Function.Injective g) (a : A) : f a = 0 := by
  apply hg
  rw [compositeZero h, map_zero]

/-!
## 3. Cycles and boundaries

For two successive maps with zero composite, every incoming image
is a cycle. The boundaries inside the cycle module are those cycles
that have a preimage. Exactness says precisely that every cycle is
a boundary.
-/
def Boundaries (f : A →ₗ[R] B) (g : B →ₗ[R] C) :
    Submodule R (LinearMap.ker g) :=
  (LinearMap.range f).comap (LinearMap.ker g).subtype

abbrev Homology (f : A →ₗ[R] B) (g : B →ₗ[R] C) :=
  (LinearMap.ker g) ⧸ (Boundaries f g)

theorem boundaryCycle (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : ∀ a, g (f a) = 0) (a : A) :
    ∃ z : LinearMap.ker g, (z : B) = f a ∧ z ∈ Boundaries f g := by
  refine ⟨⟨f a, h a⟩, rfl, ?_⟩
  exact ⟨a, rfl⟩

theorem exactIffEveryCycleBoundary (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : ∀ a, g (f a) = 0) :
    ExactAt f g ↔ ∀ z : LinearMap.ker g, z ∈ Boundaries f g := by
  constructor
  · intro he z
    exact (he _).1 z.property
  · intro he y
    constructor
    · intro hy
      exact he ⟨y, hy⟩
    · rintro ⟨a, rfl⟩
      exact h a

end AItoBit.HomologicalStudy2026
