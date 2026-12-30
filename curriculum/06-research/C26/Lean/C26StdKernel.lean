import Std

set_option warningAsError true

namespace C26.StdKernel

def cfPairs : Nat → List (Nat × Nat)
  | 0 => []
  | k+1 => cfPairs k ++ (List.range k).map (fun i => (i, k))

theorem cfPairsFormula (n : Nat) :
    2*(cfPairs n).length+n = n^2 ∧
    (∀ i j, (i,j) ∈ cfPairs n ↔ i < j ∧ j < n) ∧
    (cfPairs n).Nodup := by
  induction n with
  | zero => simp [cfPairs]
  | succ n ih =>
    obtain ⟨count, members, distinct⟩ := ih
    rw [cfPairs]
    have newMember (i j : Nat) :
        (i,j) ∈ (List.range n).map (fun v => (v,n)) ↔
        i < n ∧ j = n := by
      simp [List.mem_map, List.mem_range, and_left_comm, eq_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_range]
      have step : (n+1)^2 = n^2+2*n+1 := by grind
      rw [step]
      omega
    · intro i j
      rw [List.mem_append, members, newMember]
      omega
    · apply List.nodup_append.mpr
      refine ⟨distinct, ?_, ?_⟩
      · apply List.pairwise_map.mpr
        apply List.Pairwise.imp _ (List.nodup_range (n := n))
        intro a b hab h
        exact hab (congrArg Prod.fst h)
      · intro p hp q hq eq
        subst q
        obtain ⟨i,j⟩ := p
        have oldBound := ((members i j).mp hp).2
        have newIndex := ((newMember i j).mp hq).2
        omega

theorem cfPacking (k t r : Nat) (ht : 0 < t)
    (h : k*t^r ≤ (9*t)^r) : k ≤ 9^r := by
  rw [Nat.mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos ht)

theorem cfNetChoice : 17^4 < 9^9 ∧ 16 < 4*9 := by
  decide

def cfEvenProd : Nat → Nat
  | 0 => 1
  | k+1 => (2*(k+1))*cfEvenProd k

def cfFact : Nat → Nat
  | 0 => 1
  | k+1 => (k+1)*cfFact k

theorem cfCosh (k : Nat) : cfEvenProd k ≤ cfFact (2*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cfEvenProd,show 2*(k+1) = 2*k+1+1 by omega]
    rw [cfFact,cfFact]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (by omega))

end C26.StdKernel
