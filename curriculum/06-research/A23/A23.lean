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

/-!
# 2. An obstruction from periodicity

Suppose that repeatedly applying a translation eventually returns to the starting point. Could that translation move some point strictly forward in an invariant order? Each step would then move forward by the same order comparison, so returning would contradict irreflexivity.

We formulate this argument for a type G with an addition operation and a distinguished zero. Think of these as the operations of an additive group. The proof will use only the order comparison, translation invariance in one direction, and the recursively specified sequence of steps. Its hypotheses therefore apply in an additive group without introducing a group law as a local axiom.
-/

def travel {G : Type} (add : G → G → G) (zero g : G) : Nat → G
  | 0 => zero
  | n+1 => add (travel add zero g n) g

/-!
**Lemma 2.1 · Strict advance.** If a transitive comparison is preserved by adding g on the right, and the first point strictly precedes the next point, then each point of the walk precedes its successor. Every positive step number lies strictly above the start.

**Proof.** The first adjacent comparison is given. From each adjacent comparison, add g to both points to get the next one. Induction proves all adjacent comparisons. A second induction starts with the comparison between step zero and step one. Compose the comparison from zero to the current point with the adjacent comparison at that point. This produces the required comparison from the start to every later point.
-/

theorem advances {G : Type} (add : G → G → G) (zero g : G)
    (lt : G → G → Prop) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (shift : ∀ x y, lt x y → lt (add x g) (add y g))
    (start : lt zero (add zero g)) :
    (∀ n, lt (travel add zero g n) (travel add zero g (n+1))) ∧
    (∀ n, lt zero (travel add zero g (n+1))) := by
  have adjacent : ∀ n, lt (travel add zero g n) (travel add zero g (n+1)) := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih => exact shift _ _ ih
  refine ⟨adjacent, ?_⟩
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact trans _ _ _ ih (adjacent (n+1))

/-!
**Exercise 2.2 · A switch cannot be increasing in a total invariant order.** On the Booleans use exclusive or as addition and false as zero. Assume an irreflexive transitive comparison, a comparison in one direction between the two distinct values, and preservation by right addition of true. Derive a contradiction.

**Solution.** Adding true exchanges the two values. Whichever comparison was given, adding true gives its reverse. Composing gives that the first point precedes itself, contradicting irreflexivity. This is the smallest example of the obstruction. The sequence beginning at false moves to true and returns immediately.
-/

theorem toggleObstruction (lt : Bool → Bool → Prop)
    (refl : ∀ x, ¬ lt x x) (trans : ∀ x y z, lt x y → lt y z → lt x z)
    (total : lt false true ∨ lt true false)
    (shift : ∀ x y, lt x y → lt (x ^^ true) (y ^^ true)) : False := by
  rcases total with forward | backward
  · exact refl false (trans _ _ _ forward (shift _ _ forward))
  · exact refl true (trans _ _ _ backward (shift _ _ backward))

/-!
# 3. The order is recoverable from its cone

The cone construction is also a way to store an order. Given a strict comparison R on the integers that is preserved and reflected by translations, its cone consists of the integers d for which zero precedes d. A sample of all comparisons with one fixed point should then suffice to reconstruct the others.

**Theorem 3.1 · The comparison at zero determines the order.** Suppose R is irreflexive, transitive, total on distinct points and invariant under translations. Then the predicate R zero is a cone and Before for that cone agrees with R at every pair.

**Proof.** Irreflexivity at zero excludes zero. If zero precedes both a and b, translate the comparison from zero to b by a. This gives a preceding a plus b, so zero precedes the sum by transitivity. For nonzero d, totality compares zero and d. If d precedes zero, translate their comparison by minus d to see zero preceding minus d. Finally compare x with y and translate by minus x. The new endpoints are zero and y minus x. Invariance gives equivalence in both directions.
-/

theorem recover (R : Int → Int → Prop)
    (irrefl : ∀ x, ¬ R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (total : ∀ x y, x ≠ y → R x y ∨ R y x)
    (shift : ∀ x y t, R (x+t) (y+t) ↔ R x y) :
    Cone (R 0) ∧ ∀ x y, Before (R 0) x y ↔ R x y := by
  refine ⟨⟨irrefl 0, ?_, ?_⟩, ?_⟩
  · intro a b ha hb
    have h := (shift 0 b a).mpr hb
    rw [show 0+a = a by omega, show b+a = a+b by omega] at h
    exact trans 0 a _ ha h
  · intro d h
    rcases total 0 d (by omega) with h | h
    · exact .inl h
    · have h' := (shift d 0 (-d)).mpr h
      rw [show d + -d = 0 by omega, show 0 + -d = -d by omega] at h'
      exact .inr h'
  · intro x y
    change R 0 (y-x) ↔ R x y
    have h := shift x y (-x)
    rwa [show x + -x = 0 by omega, show y + -x = y-x by omega] at h

/-!
**Exercise 3.2 · Testing equality of orders.** Suppose R and S are translation invariant. If their cones at zero agree pointwise, prove that every comparison in R agrees with its counterpart in S. The argument requires no totality or transitivity.

**Solution.** Translate an arbitrary pair x and y by minus x in each comparison. The two comparisons reduce to asking whether zero precedes y minus x in the respective relations. Apply the hypothesis at that difference and undo the translations. The equivalence compares the whole relations even though the input compares only one row of each relation.
-/

theorem sameComparison (R S : Int → Int → Prop)
    (r : ∀ x y t, R (x+t) (y+t) ↔ R x y)
    (s : ∀ x y t, S (x+t) (y+t) ↔ S x y)
    (base : ∀ d, R 0 d ↔ S 0 d) (x y : Int) : R x y ↔ S x y := by
  have hr := r x y (-x)
  have hs := s x y (-x)
  rw [show x + -x = 0 by omega, show y + -x = y-x by omega] at hr hs
  exact hr.symm.trans ((base (y-x)).trans hs)

end A23
