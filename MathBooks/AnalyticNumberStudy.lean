import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

set_option warningAsError true
namespace AnalyticNumberStudy

/-!
# Analytic Number Theory

**## 1. Partial sums**

Arithmetic functions assign values to positive integers. Their partial
sums encode aggregate behavior. A summation by parts identity transfers
differences from one factor to another, much as integration by parts
does for functions.-/

theorem telescope (a : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a (i+1)-a i)) = a n - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem parts (a b : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (a (i+1)-a i)*b i) =
      a n*b n - a 0*b 0 - (∑ i ∈ Finset.range n, a (i+1)*(b (i+1)-b i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-!
For n=2 the left side is (a₁-a₀)b₀+(a₂-a₁)b₁. Expanding
and regrouping yields a₂b₂-a₀b₀-a₁(b₁-b₀)-a₂(b₂-b₁).
The boundary terms are essential. Omitting them gives a false identity
even for constant sequences.

**## 2. Geometric sums and Euler factors**

For any finite geometric sum the product with 1-r telescopes.
In analytic applications one then studies the limit when |r|<1.
The finite identity does not require that convergence assumption.-/

theorem geometric (r : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^i) * (1-r) = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ, add_mul, ih]
    ring

theorem geometric_two (r : ℝ) : (1+r)*(1-r) = 1-r^2 := by ring

/-!
**## 3. Bounding error terms**

If a main term is accompanied by a controlled error, the triangle
inequality gives a bound for the full expression. Partial summation
lets one apply such bounds to partial sums of arithmetic coefficients.
The following elementary estimate records one step in this method.-/

theorem error_bound (a b M E : ℝ) (h : |a| ≤ M) (g : |b| ≤ E) :
    |a+b| ≤ M+E := (abs_add_le a b).trans (add_le_add h g)

theorem weighted_error (a b M E : ℝ) (h : |a| ≤ M) (g : |b| ≤ E) :
    |a*b| ≤ M*E := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)

/-!
**### Worked problems**

Let a₀=0, a₁=2, a₂=1 and b₀=b₁=b₂=1. The sum of the
two differences is 2-1=1. The boundary expression is a₂-a₀=1.
For r=1/2 and n=3, the sum is 7/4. Multiplication by 1/2
gives 7/8=1-(1/2)³.

If |a|≤3 and |b|≤4, the product has magnitude at most 12.
The estimate follows by multiplying inequalities between
nonnegative numbers.

**### Coverage**

Subject reference is Duc-Tam Nguyen, *Math 3.0, T3: Analytic Number
Theory*, version 0.1.93 (2026), CC BY-NC-SA 4.0. The prime number
theorem, zero-free regions, large sieve and Bombieri–Vinogradov
theorem remain outside this draft. The exposition and local proofs
are original and offered under CC BY-NC-SA 4.0.-/
end AnalyticNumberStudy

/-!

**## 4. Why partial summation is useful**

Let A(n)=a(1)+...+a(n), with A(0)=0. Then a(i)=A(i)-A(i-1).
When b(i) varies slowly, the sum of a(i)b(i) can be rewritten
using A(i) and differences of b. A bound on A(i) can therefore
be combined with a bound on the total variation of b. The exact
finite identity in Section 1 makes the boundary terms explicit.

For example, take a(1),a(2),a(3) equal to 2,-1,2 and
b(1),b(2),b(3) equal to 3,2,1. The weighted sum is 6.
The partial sums are 2,1,3. Expanding via differences gives
3·1 + 2·(3-2) + 1·(2-1)=6.

**### Problems with solutions**

1. If all b(i)=c, every difference vanishes. The weighted sum is
   cA(n), assuming the initial partial sum is zero.
2. If |A(i)|≤M and b is decreasing and nonnegative, the triangle
   inequality bounds the weighted sum by M times the endpoint
   b(n) plus the sum of differences b(i)-b(i+1). The latter
   telescopes, yielding the bound M b(1) with the appropriate
   indexing.
3. A finite geometric series with r=1 has n terms equal to 1.
   The identity of Section 2 remains valid, although division
   by 1-r would be invalid.

Analytic continuation and estimates for zeta and L-functions
require additional complex analysis. The finite identities here
provide tools for that development.
-/
