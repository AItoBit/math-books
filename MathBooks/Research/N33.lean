import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace N33

/-!
# Free Boundary Problems

Research study draft · 2026

A moving interface can separate two states with different
densities and fluxes. Conservation imposes a jump condition
on the speed of the interface. This draft proves algebraic
identities for that condition over integer data. Free-boundary
regularity and existence require further analysis.
-/

/-!
# 1. Jumps

The jump of a quantity is its value on the right minus its
value on the left. The orientation fixes the sign convention.

Exercise 1. Compute a jump.
-/
def jump (left right : Int) : Int := right-left
theorem jump_self (a : Int) : jump a a = 0 := by simp [jump]
theorem jump_reverse (a b : Int) : jump b a = -(jump a b) := by
  simp [jump] <;> omega
theorem exercise_jump : jump 2 7 = 5 := by decide

/-!
# 2. Composition of jumps

Two consecutive changes add to the total change. This identity
also explains cancellation at an intermediate interface.

Exercise 2. Combine two jumps.
-/
theorem jump_add (a b c : Int) : jump a b + jump b c = jump a c := by
  simp [jump] <;> omega
theorem exercise_chain : jump 1 4 + jump 4 9 = 8 := by decide

/-!
# 3. The jump condition

For a conservation law with a moving discontinuity, the
Rankine–Hugoniot condition equates speed times the state jump
to the flux jump. Here all quantities are integer-valued.

Exercise 3. Check a compatible interface.
-/
def Compatible (s ul ur fl fr : Int) : Prop :=
  s * jump ul ur = jump fl fr
theorem exercise_compatible : Compatible 2 1 4 3 9 := by
  unfold Compatible jump
  decide
theorem stationary (ul ur fl fr : Int) (h : fl = fr) :
    Compatible 0 ul ur fl fr := by
  unfold Compatible jump
  rw [h]
  simp

/-!
# 4. Constant states

If the state has no jump, the flux must also have no jump
for a compatible interface. The speed then drops out.

Exercise 4. Test equal states and equal fluxes.
-/
theorem no_state_jump (s u fl fr : Int) (h : Compatible s u u fl fr) : fl = fr := by
  unfold Compatible jump at h
  simp at h
  omega
theorem equal_both (s u f : Int) : Compatible s u u f f := by
  simp [Compatible, jump]
theorem exercise_equal (s : Int) : Compatible s 3 3 4 4 := equal_both _ _ _

/-!
# 5. Uniqueness of speed

When the state jump is nonzero, at most one speed satisfies
the condition. This follows by cancellation in the integers.

Exercise 5. Compare two compatible speeds.
-/
theorem speed_unique (s t ul ur fl fr : Int)
    (hn : jump ul ur ≠ 0) (hs : Compatible s ul ur fl fr)
    (ht : Compatible t ul ur fl fr) : s = t := by
  unfold Compatible at hs ht
  have e : s * jump ul ur = t * jump ul ur := hs.trans ht.symm
  have z : (s-t) * jump ul ur = 0 := by
    simp [Int.sub_mul, e]
  rcases Int.mul_eq_zero.mp z with q | q
  · omega
  · exact (hn q).elim
theorem exercise_speed : (2 : Int) = 2 := speed_unique 2 2 1 4 3 9
  (by decide) (by unfold Compatible jump; decide) (by unfold Compatible jump; decide)

/-!
# 6. Changing reference values

Adding the same constant to both states leaves their jump
unchanged. The analogous statement holds for fluxes.

Exercise 6. Shift the reference state.
-/
theorem jump_shift (a b c : Int) : jump (a+c) (b+c) = jump a b := by
  simp [jump] <;> omega
theorem compatible_shift (s ul ur fl fr a b : Int) (h : Compatible s ul ur fl fr) :
    Compatible s (ul+a) (ur+a) (fl+b) (fr+b) := by
  unfold Compatible at *
  rw [jump_shift, jump_shift]
  exact h
theorem exercise_shift (a b c : Int) : jump (a+c) (b+c) = jump a b := jump_shift _ _ _

/-!
# 7. Reversing the interface

Exchanging left and right changes the sign of both jumps.
The same speed remains compatible with the reversed data.

Exercise 7. Reverse a compatible interface.
-/
theorem compatible_reverse (s ul ur fl fr : Int) (h : Compatible s ul ur fl fr) :
    Compatible s ur ul fr fl := by
  unfold Compatible at *
  rw [jump_reverse ul ur, jump_reverse fl fr]
  simp [Int.mul_neg, h]
theorem exercise_reverse : Compatible 2 4 1 9 3 := by
  exact compatible_reverse 2 1 4 3 9 exercise_compatible

/-!
# 8. Scaling the conserved quantity

Multiplying both state and flux by the same coefficient
multiplies their jumps by that coefficient.

Exercise 8. Scale a compatible interface.
-/
theorem jump_scale (k a b : Int) : jump (k*a) (k*b) = k * jump a b := by
  simp [jump, Int.mul_sub] <;> grind
theorem compatible_scale (s ul ur fl fr k : Int) (h : Compatible s ul ur fl fr) :
    Compatible s (k*ul) (k*ur) (k*fl) (k*fr) := by
  unfold Compatible at *
  rw [jump_scale, jump_scale]
  grind
theorem exercise_scale : Compatible 2 2 8 6 18 :=
  compatible_scale 2 1 4 3 9 2 exercise_compatible

/-!
# 9. Two conservation laws

A common interface speed must satisfy every conserved component.
If one component has a nonzero state jump, it determines the
speed uniquely for the whole system.

Exercise 9. Compare candidate speeds from one component.
-/
theorem common_speed (s t u0 u1 f0 f1 v0 v1 g0 g1 : Int)
    (hn : jump u0 u1 ≠ 0)
    (h : Compatible s u0 u1 f0 f1) (k : Compatible t u0 u1 f0 f1)
    (_hs : Compatible s v0 v1 g0 g1) (_ht : Compatible t v0 v1 g0 g1) :
    s = t := speed_unique _ _ _ _ _ _ hn h k
theorem exercise_common (s t : Int) (h : Compatible s 1 4 3 9)
    (k : Compatible t 1 4 3 9) : s = t :=
  speed_unique _ _ _ _ _ _ (by decide) h k

/-!
# 10. Scope

The jump relation is necessary for a weak conservation law
across a moving interface. It does not by itself select
admissible solutions or establish regularity.

Exercise 10. A compatible nonzero jump determines a unique speed.
-/
theorem exercise_unique (s t ul ur fl fr : Int) (hn : jump ul ur ≠ 0)
    (h : Compatible s ul ur fl fr) (k : Compatible t ul ur fl fr) : s = t :=
  speed_unique _ _ _ _ _ _ hn h k

end N33
