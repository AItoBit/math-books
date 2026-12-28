import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A23

/-!
# Orderable Groups

The number line gives a familiar order that survives translating everything by the same amount. This compatibility is extra structure. The same set can carry many total orders, and most will not have it. We begin with addition and keep track of the precise fact about the order that a translation uses.

# 1. A cone determines an order

A strict order is irreflexive and transitive. It is total in the strict sense if between distinct elements precisely one direction holds. An additive order is translation invariant when comparing x with y is equivalent to comparing x plus t with y plus t. We study the group of integers, with additive identity zero.

Start with a predicate P on integers, interpreted as a proposed set of positive elements. Assume it excludes zero, is closed under addition and that for every nonzero integer d at least one of d and its negative belongs to P. Define x to precede y when the difference y minus x belongs to P. This construction is useful when P is easier to describe than a comparison for every pair.
-/

def Cone (P : Int → Prop) : Prop :=
  ¬ P 0 ∧ (∀ a b, P a → P b → P (a+b)) ∧
    (∀ a, a ≠ 0 → P a ∨ P (-a))

def Before (P : Int → Prop) (x y : Int) : Prop := P (y-x)

/-!
**Theorem 1.1 · Order from differences.** If P is a cone, the comparison Before is irreflexive, transitive, asymmetric and total on distinct integers. It is invariant under every translation.

**Proof.** On a diagonal the difference is zero. Two successive positive differences add to the difference from the first point to the third. Opposite comparisons would give two positive differences whose sum is zero, contradicting exclusion of zero. For a distinct pair the difference is nonzero, so by the sign condition either it or its negative belongs to P. The latter is exactly the reversed difference. Finally the same translation at both endpoints cancels in the difference, so the predicates before and after translation are identical.
-/

theorem fromCone (P : Int → Prop) (h : Cone P) :
    (∀ x, ¬ Before P x x) ∧
    (∀ x y z, Before P x y → Before P y z → Before P x z) ∧
    (∀ x y, Before P x y → ¬ Before P y x) ∧
    (∀ x y, x ≠ y → Before P x y ∨ Before P y x) ∧
    (∀ x y t, Before P (x+t) (y+t) ↔ Before P x y) := by
  obtain ⟨zero, add, sign⟩ := h
  unfold Before
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa only [Int.sub_self] using zero
  · intro x y z xy yz
    have sum := add (y-x) (z-y) xy yz
    rwa [show (y-x)+(z-y) = z-x by omega] at sum
  · intro x y xy yx
    have sum := add (y-x) (x-y) xy yx
    rw [show (y-x)+(x-y) = 0 by omega] at sum
    exact zero sum
  · intro x y ne
    have side := sign (y-x) (by omega)
    rwa [show -(y-x) = x-y by omega] at side
  · intro x y t
    rw [show y+t-(x+t) = y-x by omega]

/-!
**Exercise 1.2 · Read the line backwards.** Use the negative integers as P. Check the cone conditions and identify the resulting comparison in terms of the usual integer order.

**Solution.** Zero is excluded. A sum of negative integers is negative. If d is nonzero then it is either negative or positive. In the latter case its negative is negative. Finally the difference y minus x is negative exactly when y is smaller than x. This produces a translation-invariant order running in the other direction on the same additive group.
-/

theorem reverseCone :
    Cone (fun d => d < 0) ∧
      ∀ x y, Before (fun d => d < 0) x y ↔ y < x := by
  refine ⟨⟨by decide, ?_, ?_⟩, ?_⟩
  · intro a b ha hb
    change a < 0 at ha
    change b < 0 at hb
    change a+b < 0
    omega
  · intro a h
    change a < 0 ∨ -a < 0
    omega
  · intro x y
    change y-x < 0 ↔ y < x
    omega

end A23
