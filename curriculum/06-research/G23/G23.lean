import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace G23

/-!
# Stacks and Moduli

A study edition on group actions and automorphisms, 2026

A moduli problem can have objects with nontrivial automorphisms.
A group action provides a simple model in which two points
represent the same object when they lie in one orbit. This
edition studies the orbit relation and stabilizers. Descent
and the construction of algebraic stacks remain to be developed.
-/

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-!
# 1. Isomorphism of points

An element of the acting group witnesses an isomorphism
between points. Identity, inverse and multiplication give
reflexivity, symmetry and transitivity.

Exercise 1. Prove that the relation is an equivalence.
-/
def Isomorphic (x y : X) : Prop := ∃ g : G, g • x = y

theorem iso_refl (x : X) : Isomorphic (G := G) x x :=
  ⟨1, one_smul G x⟩

theorem iso_symm {x y : X} (h : Isomorphic (G := G) x y) :
    Isomorphic (G := G) y x := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← hg, ← mul_smul, inv_mul_cancel, one_smul]

theorem iso_trans {x y z : X} (h : Isomorphic (G := G) x y)
    (k : Isomorphic (G := G) y z) : Isomorphic (G := G) x z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := k
  exact ⟨k*g, by rw [mul_smul, hg, hk]⟩

def orbitSetoid : Setoid X where
  r := Isomorphic (G := G)
  iseqv := ⟨fun x => iso_refl x, fun h => iso_symm h, fun h k => iso_trans h k⟩

/-!
# 2. Automorphisms

The stabilizer of a point is the subgroup of elements that
fix it. Transporting a point along the action conjugates its
stabilizer.

Exercise 2. Prove the conjugation identity on elements.
-/
def fixes (g : G) (x : X) : Prop := g • x = x

theorem fixes_conjugate (g h : G) (x : X) :
    fixes (h*g*h⁻¹) (h • x) ↔ fixes g x := by
  unfold fixes
  constructor
  · intro he
    have hh := congrArg (fun y : X => h⁻¹ • y) he
    simpa [mul_smul] using hh
  · intro he
    simp [mul_smul, he]

theorem fixes_one (x : X) : fixes (1 : G) x := one_smul G x

theorem fixes_mul {g h : G} {x : X}
    (hg : fixes g x) (hh : fixes h x) : fixes (g*h) x := by
  unfold fixes at *
  rw [mul_smul, hh, hg]

theorem fixes_inv {g : G} {x : X} (hg : fixes g x) :
    fixes g⁻¹ x := by
  unfold fixes at *
  calc
    g⁻¹ • x = g⁻¹ • (g • x) := by rw [hg]
    _ = x := by rw [← mul_smul, inv_mul_cancel, one_smul]

/-!
# 3. Equivariant maps

An equivariant map respects the action. It therefore takes
isomorphic points to isomorphic points and preserves each
automorphism witness.

Exercise 3. Prove both transport statements.
-/
def Equivariant (f : X → Y) : Prop :=
  ∀ (g : G) x, f (g • x) = g • f x

theorem iso_map {f : X → Y} (hf : Equivariant (G := G) f)
    {x y : X} (h : Isomorphic (G := G) x y) :
    Isomorphic (G := G) (f x) (f y) := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, by rw [← hf g x, hg]⟩

theorem fixes_map {f : X → Y} (hf : Equivariant (G := G) f)
    {g : G} {x : X} (h : fixes g x) : fixes g (f x) := by
  unfold fixes at *
  rw [← hf g x, h]

/-!
# 4. Scope

The quotient of a set by its orbit relation forgets the
individual witnesses. A stack retains automorphisms and
descent data. The group-action example isolates the
isomorphism and automorphism calculations used in that setting.
-/

end G23
