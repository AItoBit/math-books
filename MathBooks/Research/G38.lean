import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G38

/-!
# Enumerative Geometry

A study edition on finite counting, 2026

Enumerative geometry asks how many geometric objects satisfy
specified conditions. When the solution set is finite and
reduced, cardinality is the first counting invariant to consider.
This edition develops elementary counting rules for finite
sets and fibers. Intersection multiplicities require more theory.
-/

variable {X Y : Type*}

section CountingSets

variable [DecidableEq X]

/-!
# 1. Disjoint conditions

Two disjoint finite families can be counted separately.
When they overlap, inclusion and exclusion corrects the
double count.

Exercise 1. State the two counting formulas.
-/
theorem disjoint_count {s t : Finset X} (h : Disjoint s t) :
    (s ∪ t).card = s.card + t.card := Finset.card_union_of_disjoint h

theorem overlap_count (s t : Finset X) :
    (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
  Finset.card_union_add_card_inter s t

theorem remove_count {s t : Finset X} (h : s ⊆ t) :
    (t \ s).card + s.card = t.card := Finset.card_sdiff_add_card_eq_card h

end CountingSets

/-!
# 2. Independent choices

A pair of independent choices is an element of a product
of finite sets. Its cardinality is the product of the counts.

Exercise 2. Prove the product formula.
-/
theorem independent_count (s : Finset X) (t : Finset Y) :
    (s ×ˢ t).card = s.card * t.card := Finset.card_product _ _

variable [DecidableEq Y]

theorem image_count_le (f : X → Y) (s : Finset X) :
    (s.image f).card ≤ s.card := Finset.card_image_le

theorem injective_count (f : X → Y) (hf : Function.Injective f)
    (s : Finset X) : (s.image f).card = s.card :=
  Finset.card_image_of_injective s hf

/-!
# 3. Fibers

A finite family can be partitioned according to a label.
The fiber above a label contains precisely the objects with
that label. Summing fiber sizes recovers the total.

Exercise 3. Show that the labels in the image cover the family.
-/
def fiber (f : X → Y) (s : Finset X) (y : Y) : Finset X :=
  s.filter (fun x => f x = y)

theorem mem_fiber (f : X → Y) (s : Finset X) (x : X) (y : Y) :
    x ∈ fiber f s y ↔ x ∈ s ∧ f x = y := by
  simp [fiber]

theorem fiber_subset (f : X → Y) (s : Finset X) (y : Y) :
    fiber f s y ⊆ s := Finset.filter_subset _ _

theorem fiber_disjoint (f : X → Y) (s : Finset X) {y z : Y}
    (h : y ≠ z) : Disjoint (fiber f s y) (fiber f s z) := by
  apply Finset.disjoint_left.mpr
  intro x hx hz
  have hy := (mem_fiber f s x y).mp hx
  have hz' := (mem_fiber f s x z).mp hz
  exact h (hy.2.symm.trans hz'.2)

theorem fiber_cover (f : X → Y) (s : Finset X) (x : X) (hx : x ∈ s) :
    x ∈ fiber f s (f x) := (mem_fiber f s x _).2 ⟨hx, rfl⟩

/-!
# 4. Scope

Finite set counts do not account for tangency or scheme
length. Those refinements are essential to general
intersection-theoretic enumerative formulas.
-/

end G38
