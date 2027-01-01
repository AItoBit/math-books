import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace T18

/-!
# The Riemann Zeta Function

Research study draft · 2026

The zeta function begins with a series over positive integers.
Finite geometric sums explain the factors in its Euler product.
This draft develops exact integer identities for those finite sums.
Convergence, analytic continuation and the zeros of the function
require further analysis and remain outside this draft.
-/

/-!
# 1. Finite sums

A partial sum accumulates one term at a time. The empty sum is zero.
We use integer-valued terms so that the identities can be checked
without any convergence assumptions.

Exercise 1. The first three positive integers sum to six.
-/
def partialSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => partialSum f n + f n

theorem sum_add (f g : Nat → Int) (n : Nat) :
    partialSum (fun i => f i + g i) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [partialSum, ih]
    omega

theorem exercise_sum : partialSum (fun i => (i : Int) + 1) 3 = 6 := by decide

/-!
# 2. Telescoping differences

In a sum of successive differences, every interior value occurs
once with each sign. Only the two endpoints remain.

Exercise 2. The sum of the first five differences of the identity is five.
-/
theorem telescope (f : Nat → Int) (n : Nat) :
    partialSum (fun i => f (i+1) - f i) n = f n - f 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    simp only [partialSum, ih]
    omega

theorem exercise_telescope :
    partialSum (fun i => ((i+1 : Nat) : Int) - (i : Int)) 5 = 5 := by decide

/-!
# 3. Geometric sums

The finite geometric sum has terms one, x, x squared and so on.
The empty sum contains no terms.

Exercise 3. Four powers of two sum to fifteen.
-/
def geometric (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => geometric x n + x^n

theorem geometric_sum (x : Int) (n : Nat) :
    geometric x n = partialSum (fun i => x^i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [geometric, partialSum, ih]

theorem exercise_geometric : geometric 2 4 = 15 := by decide

/-!
# 4. The geometric identity

Multiplication by one minus the base cancels all interior powers.
The identity holds even when the base equals one.

Exercise 4. Three times the four-term sum at minus two is minus fifteen.
-/
theorem geometric_identity (x : Int) (n : Nat) :
    (1-x) * geometric x n = 1 - x^n := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    calc
      (1-x) * geometric x (n+1) = (1-x) * geometric x n + (1-x) * x^n :=
        Int.mul_add _ _ _
      _ = 1 - x^(n+1) := by
        rw [ih]
        simp only [Int.sub_mul, Int.one_mul, Int.pow_succ]
        rw [Int.mul_comm x (x^n)]
        omega

theorem exercise_identity : (1-(-2 : Int)) * geometric (-2) 4 = 1 - (-2)^4 :=
  geometric_identity _ _

/-!
# 5. Multiplying a finite sum

An integer factor can be moved inside a partial sum. This is the
finite distributive law in a form useful for products of series.

Exercise 5. Doubling a three-term sum gives the sum of doubled terms.
-/
theorem sum_scale (a : Int) (f : Nat → Int) (n : Nat) :
    a * partialSum f n = partialSum (fun i => a * f i) n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    simp only [partialSum, Int.mul_add, ih]

theorem exercise_scale :
    2 * partialSum (fun i => (i : Int)) 3 =
      partialSum (fun i => 2 * (i : Int)) 3 :=
  sum_scale _ _ _

/-!
# 6. Splitting a sum

A sum over an initial segment can be split at any point. The
second part is indexed from zero after shifting the argument.

Exercise 6. Splitting at two preserves a five-term sum.
-/
theorem sum_split (f : Nat → Int) (m n : Nat) :
    partialSum f (m+n) = partialSum f m + partialSum (fun i => f (m+i)) n := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    change partialSum f (m+n) + f (m+n) =
      partialSum f m + (partialSum (fun i => f (m+i)) n + f (m+n))
    rw [ih]
    omega

theorem exercise_split (f : Nat → Int) :
    partialSum f 5 = partialSum f 2 + partialSum (fun i => f (2+i)) 3 :=
  sum_split f 2 3

/-!
# 7. A shifted geometric sum

After shifting by m terms, the remaining powers share a factor
x to the power m. This is useful when estimating tails.

Exercise 7. The powers at indices two through four have sum twenty-eight at base two.
-/
theorem shifted_geometric (x : Int) (m n : Nat) :
    partialSum (fun i => x^(m+i)) n = x^m * geometric x n := by
  induction n with
  | zero => simp [partialSum, geometric]
  | succ n ih =>
    change partialSum (fun i => x^(m+i)) n + x^(m+n) =
      x^m * (geometric x n + x^n)
    rw [ih, Int.mul_add, Int.pow_add]

theorem exercise_shift : partialSum (fun i => (2 : Int)^(2+i)) 3 = 28 := by decide

/-!
# 8. Finite Euler factors

For an integer base, the reciprocal of one minus that base is
suggested by the geometric identity. The finite identity gives
an exact remainder before any limit is taken.

Exercise 8. At base three the remainder after n terms is three to the power n.
-/
theorem remainder (x : Int) (n : Nat) :
    1 - (1-x) * geometric x n = x^n := by
  rw [geometric_identity]
  omega

theorem exercise_remainder (n : Nat) :
    1 - (1-3) * geometric 3 n = (3 : Int)^n := remainder _ _

/-!
# 9. Two independent factors

Multiplying two finite geometric sums enumerates pairs of
exponents. This is the finite algebra behind the product of two
Euler factors. Uniqueness of prime factorization supplies the
additional number-theoretic interpretation.

Exercise 9. Two copies of a geometric factor can be multiplied in either order.
-/
theorem two_factors (x y : Int) (m n : Nat) :
    geometric x m * geometric y n =
      partialSum (fun i => x^i * geometric y n) m := by
  induction m with
  | zero => simp [geometric, partialSum]
  | succ m ih => simp only [geometric, partialSum, Int.add_mul, ih]

theorem exercise_factors (x y : Int) (m n : Nat) :
    geometric x m * geometric y n = geometric y n * geometric x m :=
  Int.mul_comm _ _

/-!
# 10. Scope

Finite identities alone do not justify passage to an infinite
product. A full account needs absolute convergence, complex
analysis and a careful treatment of the critical strip.

Exercise 10. The zero-length geometric sum has zero remainder after multiplication.
-/
theorem exercise_empty (x : Int) : (1-x) * geometric x 0 = 0 := by
  simp [geometric]

end T18
