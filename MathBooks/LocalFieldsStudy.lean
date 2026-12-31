import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option warningAsError true
namespace LocalFieldsStudy

/-!
# Local Fields

**## 1. Divisibility and valuation**

The p-adic viewpoint measures how many factors of a prime divide an
integer. The natural-number valuation used here assigns zero to zero
by convention. For norm estimates on a field one instead treats the
valuation of zero separately. This distinction prevents a common
mistake when translating between arithmetic and metric statements.

The following results use Mathlib's natural-number valuation.-/

theorem valuation_decomposition (p n : ℕ) :
    n.divMaxPow p * p^(padicValNat p n) = n :=
  Nat.divMaxPow_mul_pow_padicValNat p n

theorem valuation_of_power (p : ℕ) (hp : 1 < p) (k : ℕ) :
    padicValNat p (p^k) = k := by
  simpa only [padicValNat] using congrArg Prod.fst (Nat.maxPowDvdDiv_base_pow hp k)

theorem power_scale (p n : ℕ) (hp : 1 < p) (hn : n ≠ 0) (k : ℕ) :
    multiplicity p (p^k*n) = multiplicity p n+k :=
  multiplicity_base_pow_mul hp hn k

/-!
The decomposition separates the part divisible by p from the remaining
factor. For p=3 and n=54, the valuation is 3 and the remaining factor
is 2. Multiplying by 9 increases the valuation by 2.

**## 2. Ultrametric estimates**

In a nonarchimedean norm, a sum has size at most the larger summand.
This elementary order argument is useful whenever several errors are
combined. The hypotheses here are inequalities in the real numbers,
so the lemma applies to any norm with the required property.-/

theorem error_max (x y z : ℝ) (h : x ≤ max y z) : x ≤ y ∨ x ≤ z :=
  le_max_iff.mp h

theorem nested_error (a b c d : ℝ) (h : a ≤ max b c) (g : max b c ≤ d) :
    a ≤ d := h.trans g

theorem strict_dominance (a b c : ℝ) (h : a ≤ max b c)
    (hb : b < a) : a ≤ c := by
  rcases le_max_iff.mp h with h | h
  · exact False.elim ((not_le_of_gt hb) h)
  · exact h

/-!
**## 3. Newton correction for a quadratic**

Hensel lifting seeks a better approximation to a root from an
existing one. For a quadratic f(x)=x²-D, the Newton correction is
h=-f(x)/(2x), provided x is nonzero and the field has characteristic
different from two. The new residual is exactly h². Over a valued
field this explains why a sufficiently small correction improves
the error.-/

theorem quadratic_residual (x h D : ℝ) :
    (x+h)^2-D = (x^2-D) + 2*x*h + h^2 := by ring

theorem corrected_residual (x h D : ℝ) (hc : 2*x*h = -(x^2-D)) :
    (x+h)^2-D = h^2 := by
  rw [quadratic_residual, hc]
  ring

theorem lifted_divisibility (x h D m : ℤ) (hc : 2*x*h = -(x^2-D))
    (hh : m ∣ h) : m^2 ∣ (x+h)^2-D := by
  rw [show (x+h)^2-D = h^2 by rw [show (x+h)^2-D = (x^2-D)+2*x*h+h^2 by ring, hc]; ring]
  exact pow_dvd_pow_of_dvd hh 2

theorem modular_lift (x h D m : ℤ)
    (hh : m ∣ h) (hc : m^2 ∣ (x^2-D)+2*x*h) :
    m^2 ∣ (x+h)^2-D := by
  rw [show (x+h)^2-D = ((x^2-D)+2*x*h)+h^2 by ring]
  exact dvd_add hc (pow_dvd_pow_of_dvd hh 2)

/-!
**### Worked problems**

For D=2 and x=3/2, the residual is 1/4. The Newton correction is
-1/12, and the next approximation 17/12 has residual 1/144.
The correction identity predicts this value before expanding the square.

For integer congruences, take x=2, D=1, h=-? The exact correction
need not be integral. In a lifting step one instead solves the linear
congruence modulo a power of the prime. Invertibility of the derivative
is the key additional hypothesis.

**### Coverage**

Subject reference is Duc-Tam Nguyen, *Math 3.0, T5: Local Fields*,
version 0.1.93 (2026), CC BY-NC-SA 4.0. This draft develops natural
valuations and a quadratic lifting identity. Completeness, general
Hensel lifting, ramification, Witt vectors and local quadratic forms
remain to be formalized. Original prose and local code are offered
under CC BY-NC-SA 4.0.-/
end LocalFieldsStudy

/-!

**## 4. A lifting step modulo a prime power**

Let f(x)=x²-D and suppose f(x) is divisible by p^n. To lift
x to a solution modulo p^(n+1), write x'=x+t p^n. Expansion gives
f(x')=f(x)+2x t p^n+t²p^(2n). For n≥1 the final term vanishes
modulo p^(n+1). Dividing the remaining terms by p^n reduces the
problem to a linear congruence for t modulo p. If 2x is invertible
modulo p, there is a unique residue t that solves it.

For D=2 and p=7, x=3 gives f(3)=7. To lift to modulus 49,
solve 1+6t≡0 mod 7. The choice t=1 gives x'=10, and
10²-2=98 is divisible by 49. This calculation is a single
lifting step. Iterating compatible steps is the beginning of
a Hensel argument.

**### Problems with solutions**

1. For D=2 and p=7, check the other root x=4 modulo 7.
   Its residual is 14, divisible by 7.
2. Why is p^n enough to remove the quadratic correction modulo
   p^(n+1)? Since 2n≥n+1 for n≥1, p^(2n) is divisible by
   p^(n+1).
3. What fails at p=2 for this derivative? The value 2x is
   zero modulo 2, so the linear congruence need not have a
   unique solution.

The Lean identity for an exact Newton correction in Section 3
supports the algebraic calculation. The modular lifting argument
and convergence in a complete field still require formalization.
-/
