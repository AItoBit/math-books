import Std

set_option warningAsError true

namespace C26.Tilt

open Std Lean.Grind

/-!
# Paying for twenty bits of confidence

This module starts with the algebra of the Gaussian tilt. It does not
supply a proof of the Gaussian moment generating function. For the
numerical application we state the common tail estimate as an input
and use only elementary properties of the real exponential after it.
-/

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

def upper (p q : K) := p / (2*(q+p))
def lower (p q : K) := (-p) / (2*(q-p))

theorem positive (a b : K) (h : 0 < a*b) (k : 0 < b) : 0 < a := by
  by_cases t : 0 < a
  · exact t
  · have := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (show a ≤ 0 by grind) (Std.le_of_lt k)
    grind

theorem tilts (p q : K) (a : 0 < p) (b : p < q) :
    (1-2*upper p q)*(q+p) = q ∧
    (1-2*lower p q)*(q-p) = q ∧
    0 < 1-2*upper p q ∧ 0 < 1-2*lower p q ∧
    0 < upper p q ∧ lower p q < 0 := by
  have u : upper p q * (2*(q+p)) = p :=
    Field.div_mul_cancel (by grind)
  have v : lower p q * (2*(q-p)) = -p :=
    Field.div_mul_cancel (by grind)
  have i : (1-2*upper p q)*(q+p) = q := by grind
  have j : (1-2*lower p q)*(q-p) = q := by grind
  have l := positive (-lower p q) (2*(q-p)) (by grind) (by grind)
  exact ⟨i,j,positive _ (q+p) (by rw [i]; grind) (by grind),
    positive _ (q-p) (by rw [j]; grind) (by grind),
    positive _ (2*(q+p)) (by rw [u]; exact a) (by grind),by grind⟩

theorem cancel (a b d : K) (hd : 0 < d) (h : a*d ≤ b*d) :
    a ≤ b := by
  by_cases k : a ≤ b
  · exact k
  · have := OrderedRing.mul_lt_mul_of_pos_right
      (show b < a by grind) hd
    grind

theorem integrands (t : K) (a : 0 ≤ t) (b : t < 1) :
    t/2 ≤ t/(1+t) ∧ t/2 ≤ t/(1-t) ∧ t ≤ t/(1-t) := by
  have u := Field.div_mul_cancel (x := t)
    (show (1+t) ≠ 0 by grind)
  have v := Field.div_mul_cancel (x := t)
    (show (1-t) ≠ 0 by grind)
  have z := OrderedRing.mul_nonneg a a
  have w := OrderedRing.mul_nonneg a (show 0 ≤ 1-t by grind)
  have k : t/2*2 = t := Field.div_mul_cancel (by grind)
  refine ⟨cancel _ _ (1+t) (by grind) ?_,
    cancel _ _ (1-t) (by grind) ?_,
    cancel _ _ (1-t) (by grind) ?_⟩ <;> grind

/- The reciprocal and exponential guarantees depend on the same
product. Even the formal identity itself requires no sign conditions. -/
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] in
theorem scaling (m e : K) (bound : K → K)
    (h : (2:K) ≠ 0) :
    4*m*(e/2)^2 = m*e^2 ∧
    bound (4*m*(e/2)^2) = bound (m*e^2) := by
  have t := Field.div_mul_cancel (x := e) h
  have a : 4*m*(e/2)^2 = m*e^2 := by grind
  exact ⟨a,congrArg bound a⟩

/-!
## Avoiding logarithms

Applying the elementary tangent inequality at seven four-hundredths
and using the addition law forty times gives a strictly sufficient
lower bound. This route avoids rounding log two. We leave the
exponential function abstract so that its four required properties
are visible in the signature.
-/

structure Exponential (K : Type) [Field K] [LE K] [LT K] where
  val : K → K
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x * val y
  positive : ∀ x, 0 < val x
  tangent : ∀ x, 1+x ≤ val x

variable (E : Exponential K)

theorem monotone (x y : K) (h : x ≤ y) : E.val x ≤ E.val y := by
  have t := E.tangent (y-x)
  have u := OrderedRing.mul_le_mul_of_nonneg_left
    (show 1 ≤ E.val (y-x) by grind) (Std.le_of_lt (E.positive x))
  have v := E.add x (y-x)
  rw [show x+(y-x) = y by grind] at v
  grind

attribute [local instance] Semiring.natCast

theorem iterateBound (n : Nat) (x a b : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ a * E.val x) :
    b^n ≤ a^n * E.val ((n:K)*x) := by
  induction n with
  | zero =>
    rw [Semiring.natCast_zero,Semiring.zero_mul,E.zero,
      Semiring.pow_zero,Semiring.pow_zero]
    grind
  | succ n ih =>
    have z : 0 ≤ a^n := by
      clear ih
      induction n with
      | zero => rw [Semiring.pow_zero]; grind
      | succ n hyp =>
        rw [Semiring.pow_succ]
        exact OrderedRing.mul_nonneg hyp ha
    have p := OrderedRing.mul_le_mul_of_nonneg_right ih hb
    have q := OrderedRing.mul_le_mul_of_nonneg_left h
      (OrderedRing.mul_nonneg z
        (Std.le_of_lt (E.positive ((n:K)*x))))
    rw [Semiring.pow_succ,Semiring.pow_succ,
      Semiring.natCast_succ,show ((n:K)+1)*x = (n:K)*x+x by grind,
      E.add]
    grind

theorem seven_tenths : 2 < E.val (7/10) := by
  have t := E.tangent (7/400)
  have k := iterateBound E 40 (7/400) 400 407 (by grind) (by grind)
    (by grind)
  rw [show ((40:Nat):K)*(7/400) = 7/10 by grind] at k
  by_cases h : 2 < E.val (7/10)
  · exact h
  · have l : E.val (7/10) ≤ 2 := by grind
    have cmp := OrderedRing.mul_le_mul_of_nonneg_left l
      (show (0:K) ≤ 400^40 by grind)
    grind

theorem confidence :
    2^20 * (2 * E.val (-(1882/128))) ≤ 1 := by
  have h := iterateBound E 21 (7/10) 1 2 (by grind) (by grind)
    (by have := seven_tenths E; grind)
  have i := monotone E (((21:Nat):K)*(7/10)) (1882/128) (by grind)
  have j := E.add (1882/128) (-(1882/128))
  rw [show (1882:K)/128 + -(1882/128) = 0 by grind,E.zero] at j
  have a : 2^21 ≤ E.val (1882/128) := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right a
    (Std.le_of_lt (E.positive (-(1882/128))))
  grind

theorem tail (p : K) (h : p ≤ 2*E.val (-(1882/128))) :
    2^20*p ≤ 1 := by
  have := confidence E
  grind

end C26.Tilt
