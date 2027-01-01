import Std

set_option warningAsError true

namespace C26.ProbeThreshold

/-! Chapter 57, Exercise 57.2. The predicate is the cleared integer
certificate used in the book. This module proves its threshold and the
minimal positive probe count for the example. -/

def adequate (v a b m h : Nat) : Prop :=
  b < a ∧ 2*v*h ≤ m*((a-b)*(a-b))

theorem variance_down {v w a b m h : Nat}
    (hw : v ≤ w) (ok : adequate w a b m h) : adequate v a b m h := by
  exact ⟨ok.1, Nat.le_trans
    (Nat.mul_le_mul_right h (Nat.mul_le_mul_left 2 hw)) ok.2⟩

theorem probes_up {v a b m n h : Nat}
    (hm : m ≤ n) (ok : adequate v a b m h) : adequate v a b n h := by
  exact ⟨ok.1, Nat.le_trans ok.2 (Nat.mul_le_mul_right _ hm)⟩

theorem one_iff (v : Nat) : adequate v 50 10 1 20 ↔ v ≤ 40 := by
  unfold adequate
  omega

theorem two_iff (v : Nat) : adequate v 50 10 2 20 ↔ v ≤ 80 := by
  unfold adequate
  omega

theorem boundary : adequate 40 50 10 1 20 ∧
    ¬ adequate 41 50 10 1 20 ∧ adequate 41 50 10 2 20 := by
  rw [one_iff, one_iff, two_iff]
  decide

theorem least_at_boundary (m : Nat) (positive : 0 < m)
    (ok : adequate 41 50 10 m 20) : 2 ≤ m := by
  by_cases h : 2 ≤ m
  · exact h
  · have eq : m = 1 := by omega
    subst m
    exact False.elim (boundary.2.1 ok)

end C26.ProbeThreshold

#print axioms C26.ProbeThreshold.variance_down
#print axioms C26.ProbeThreshold.probes_up
#print axioms C26.ProbeThreshold.one_iff
#print axioms C26.ProbeThreshold.two_iff
#print axioms C26.ProbeThreshold.boundary
#print axioms C26.ProbeThreshold.least_at_boundary
