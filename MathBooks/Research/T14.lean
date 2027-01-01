import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T14

/-!
# p-adic Hodge Theory

A study edition on filtered vector spaces, 2026

A decreasing filtration records a hierarchy of subspaces.
Such filtrations occur on de Rham realizations in p-adic Hodge
theory. We begin with the linear algebra needed to compare
filtrations. The comparison theorems and period rings are beyond
the scope of this draft.
-/

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-!
# 1. Decreasing filtrations

The indices are integers and larger indices give smaller spaces.
Exercise 1. Derive the inclusion at any earlier index.
-/
structure Filtration (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  level : ℤ → Submodule K V
  descending : Antitone level

theorem earlier (F : Filtration K V) {i j : ℤ} (h : i ≤ j) :
    F.level j ≤ F.level i := F.descending h

theorem nested (F : Filtration K V) {i j : ℤ} (h : i ≤ j)
    {x : V} (hx : x ∈ F.level j) : x ∈ F.level i := F.descending h hx

/-!
# 2. Shifts

A shift changes the index at which a given subspace appears.
We use the convention that shifting by n evaluates the old
filtration at i + n.

Exercise 2. Check that the shifted family is decreasing.
-/
def shift (F : Filtration K V) (n : ℤ) : Filtration K V where
  level i := F.level (i + n)
  descending := by
    intro i j hij
    exact F.descending (add_le_add_right hij n)

theorem shift_level (F : Filtration K V) (n i : ℤ) :
    (shift F n).level i = F.level (i+n) := rfl

theorem shift_zero (F : Filtration K V) (i : ℤ) :
    (shift F 0).level i = F.level i := by
  simp [shift]

theorem shift_twice (F : Filtration K V) (a b i : ℤ) :
    (shift (shift F a) b).level i = (shift F (b+a)).level i := by
  change F.level ((i+b)+a) = F.level (i+(b+a))
  rw [add_assoc]

/-!
# 3. Intersections and sums

Intersecting or summing two levels gives another decreasing
filtration. The sum is the submodule sum.

Exercise 3. Verify both monotonicity arguments.
-/
def meet (F G : Filtration K V) : Filtration K V where
  level i := F.level i ⊓ G.level i
  descending := by
    intro i j hij
    exact inf_le_inf (F.descending hij) (G.descending hij)

def join (F G : Filtration K V) : Filtration K V where
  level i := F.level i ⊔ G.level i
  descending := by
    intro i j hij
    exact sup_le_sup (F.descending hij) (G.descending hij)

theorem meet_comm (F G : Filtration K V) (i : ℤ) :
    (meet F G).level i = (meet G F).level i := inf_comm _ _

theorem join_comm (F G : Filtration K V) (i : ℤ) :
    (join F G).level i = (join G F).level i := sup_comm _ _

theorem meet_le_left (F G : Filtration K V) (i : ℤ) :
    (meet F G).level i ≤ F.level i := inf_le_left

theorem le_join_right (F G : Filtration K V) (i : ℤ) :
    G.level i ≤ (join F G).level i := le_sup_right

/-!
# 4. Filtered maps

A filtered linear map preserves each level. Composition preserves
this property, so these maps form the morphisms of a category.

Exercise 4. Prove that the composite preserves the filtration.
-/
def Preserves (F : Filtration K V) (G : Filtration K W)
    (f : V →ₗ[K] W) : Prop :=
  ∀ i, ∀ x ∈ F.level i, f x ∈ G.level i

theorem preserves_id (F : Filtration K V) :
    Preserves F F (LinearMap.id : V →ₗ[K] V) := by
  intro i x hx
  exact hx

theorem preserves_comp (F : Filtration K V) (G : Filtration K W)
    (H : Filtration K U) {f : V →ₗ[K] W} {g : W →ₗ[K] U}
    (hf : Preserves F G f) (hg : Preserves G H g) :
    Preserves F H (g.comp f) := by
  intro i x hx
  exact hg i (f x) (hf i x hx)

theorem preserves_shift (F : Filtration K V) (G : Filtration K W)
    {f : V →ₗ[K] W} (hf : Preserves F G f) (n : ℤ) :
    Preserves (shift F n) (shift G n) f := by
  intro i x hx
  exact hf (i+n) x hx

/-!
# 5. A two-step example

Put the whole space at indices at most zero and the zero
subspace at positive indices. This is the basic filtration
from which shifted examples can be obtained.

Exercise 5. Establish the decreasing property by splitting on
whether the later index is nonpositive.
-/
def standard (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Filtration K V where
  level i := if i ≤ 0 then ⊤ else ⊥
  descending := by
    intro i j hij
    by_cases hj : j ≤ 0
    · have hi : i ≤ 0 := le_trans hij hj
      simp [hi, hj]
    · simp [hj]

theorem standard_nonpos {i : ℤ} (hi : i ≤ 0) :
    (standard K V).level i = ⊤ := by
  simp [standard, hi]

theorem standard_pos {i : ℤ} (hi : 0 < i) :
    (standard K V).level i = ⊥ := by
  simp [standard, not_le.mpr hi]

theorem standard_maps (f : V →ₗ[K] W) :
    Preserves (standard K V) (standard K W) f := by
  intro i x hx
  by_cases hi : i ≤ 0
  · rw [standard_nonpos hi]
    exact Submodule.mem_top
  · rw [standard_pos (lt_of_not_ge hi)] at hx ⊢
    have hz : x = 0 := (Submodule.mem_bot K).mp hx
    simp [hz]

/-!
# 6. Further study

A filtration alone does not encode a Galois representation.
To reach the de Rham comparison theorem one must introduce
period rings, their actions and the relevant invariants.
The present results are a foundation for that development.
-/

end T14
