import Std
import Lean

set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option doc.verso true
set_option doc.verso.suggestions false

namespace X15

/-!
# Vertex Algebras and Moonshine

Research study draft · 2026

The Witt algebra of Laurent vector fields is a starting point
for the Virasoro algebra. This draft proves its action on
Laurent monomials using integer coefficients and exponents.
Central extensions, vertex operators and moonshine require
further development.
-/

/-!
# 1. Laurent monomials

A Laurent monomial has an integer exponent. Its coefficient
is kept separately so that the action of a vector field can
be calculated exactly.

Exercise 1. Represent the constant monomial.
-/
structure Mon where
  coeff : Int
  exp : Int
  deriving DecidableEq, Repr
def mon (k : Int) : Mon := ⟨1,k⟩
def scale (a : Int) (v : Mon) : Mon := ⟨a*v.coeff,v.exp⟩
theorem exercise_mon : mon 0 = ⟨1,0⟩ := rfl

/-!
# 2. Witt generators

The generator `L_m` acts as minus z to the power m+1 times
d/dz. On a monomial of exponent k it multiplies the
coefficient by minus k and shifts the exponent by m.

Exercise 2. Apply `L_2` to the third monomial.
-/
def act (m : Int) (v : Mon) : Mon := ⟨-v.exp*v.coeff,v.exp+m⟩
theorem exercise_act : act 2 (mon 3) = ⟨-3,5⟩ := by decide
theorem act_scale (m a : Int) (v : Mon) :
    act m (scale a v) = scale a (act m v) := by
  simp [act, scale] <;> grind

/-!
# 3. Two actions

Applying two generators in sequence shifts the exponent
by the sum of their indices. The coefficient remembers
which generator acted first.

Exercise 3. Compute the coefficient after two actions.
-/
theorem act_act (m n : Int) (v : Mon) :
    act m (act n v) = ⟨(v.exp+n)*v.exp*v.coeff, v.exp+n+m⟩ := by
  simp [act] <;> grind
theorem exercise_two : act 1 (act 2 (mon 3)) = ⟨15,6⟩ := by decide

/-!
# 4. The Witt bracket

Subtract the two orders of application at their common
exponent. The resulting coefficient is the coefficient
of (m-n)`L_(m+n)`.

Exercise 4. Verify the bracket coefficient.
-/
def bracketCoeff (m n k a : Int) : Int :=
  (k+n)*k*a - (k+m)*k*a
theorem witt_coefficient (m n k a : Int) :
    bracketCoeff m n k a = (m-n) * (-k*a) := by
  simp [bracketCoeff] <;> grind
theorem exercise_bracket : bracketCoeff 1 2 3 1 = 3 := by decide

/-!
# 5. Exponent agreement

Both orders lead to the same exponent. This makes their
coefficient difference a well-defined monomial calculation.

Exercise 5. Compare the exponents after swapping generators.
-/
theorem exponent_swap (k m n : Int) : k+n+m = k+m+n := by omega
theorem act_sum_exp (m n : Int) (v : Mon) :
    (act m (act n v)).exp = (act (m+n) v).exp := by
  simp [act] <;> omega
theorem exercise_exp : (act 2 (act 3 (mon 4))).exp = 9 := by decide

/-!
# 6. Antisymmetry

Switching the generators reverses the bracket coefficient.

Exercise 6. Reverse a bracket.
-/
theorem bracket_reverse (m n k a : Int) :
    bracketCoeff n m k a = -(bracketCoeff m n k a) := by
  simp [bracketCoeff] <;> grind
theorem bracket_self (m k a : Int) : bracketCoeff m m k a = 0 := by
  simp [bracketCoeff]
theorem exercise_reverse : bracketCoeff 2 1 3 1 = -3 := by decide

/-!
# 7. The degree operator

The generator `L_0` multiplies a monomial by minus its
degree. The bracket with `L_m` records the degree shift.

Exercise 7. Act with `L_0` on a monomial.
-/
theorem degree_action (v : Mon) : act 0 v = scale (-v.exp) v := by
  simp [act, scale]
theorem degree_bracket (m k a : Int) :
    bracketCoeff 0 m k a = m*k*a := by
  simp [bracketCoeff] <;> grind
theorem exercise_degree : act 0 (mon 4) = ⟨-4,4⟩ := by decide

/-!
# 8. Three generators

The structure coefficients of the Witt algebra satisfy the
Jacobi identity. Each term corresponds to one nested bracket.

Exercise 8. Check the coefficient identity on three indices.
-/
theorem jacobi_coeff (m n p : Int) :
    (n-p)*(m-(n+p)) + (p-m)*(n-(p+m)) + (m-n)*(p-(m+n)) = 0 := by
  grind
theorem exercise_jacobi :
    ((2-3 : Int)*(1-(2+3)) + (3-1)*(2-(3+1)) + (1-2)*(3-(1+2))) = 0 := by
  decide

/-!
# 9. Degree shifts

A generator changes degree by its index even when its
coefficient vanishes. Keeping the exponent in a monomial
record makes this shift explicit.

Exercise 9. A negative mode shifts degree down.
-/
theorem degree_shift (m : Int) (v : Mon) : (act m v).exp = v.exp+m := rfl
theorem degree_two_steps (m n : Int) (v : Mon) :
    (act m (act n v)).exp = v.exp + (m+n) := by
  simp [act] <;> omega
theorem exercise_negative : (act (-3) (mon 2)).exp = -1 := by decide

/-!
# 10. Scope

The Witt algebra acts on Laurent monomials. The Virasoro
central term and the state-field correspondence require
additional constructions. Moonshine also involves
representation theory and modular functions.

Exercise 10. Verify the coefficient form of the bracket.
-/
theorem exercise_witt (m n k a : Int) :
    bracketCoeff m n k a = (m-n)*(-k*a) := witt_coefficient _ _ _ _

end X15
