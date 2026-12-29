import C37

set_option warningAsError true

namespace C37.Paths

/-!
# Laboratory calculations for Chapters 23–45 and 66

All formulas use the same rational readers, recorded rows and control
updates as the book. True denotes the trap in the two-depot model.
-/

/-- Clearing the positive denominator separates the transfer probability
from the value of a visit. -/
theorem overstatement (t L : Rat) (a : 0 ≤ t) (h : t ≤ 1) :
    (1+t) * (dpProxy (dpDepot t L a h) - dpGain t L) =
      2*t*(1+L) := by
  have r := dpAudit t L a h
  rw [r.1,r.2.1]
  have m := (dpCandidate t L a h).2.1
  have b : (1+t)*dpVisits t*(1-t*L) = 2*(1-t*L) := by rw [m]
  grind only

/-- A fixed charge cap rules out arbitrarily large optimistic reports. -/
theorem capped (t L C : Rat) (a : 0 ≤ t) (h : t ≤ 1)
    (p : 0 ≤ L) (q : L ≤ C) :
    let err := dpProxy (dpDepot t L a h) - dpGain t L
    0 ≤ err ∧ err ≤ 1+C := by
  have u := overstatement t L a h
  have pos : 0 < 1+t := by grind
  have j := Rat.mul_nonneg (show 0 ≤ 2*t by grind)
    (show 0 ≤ 1+L by grind)
  have k := Rat.mul_le_mul_of_nonneg_right
    (show 2*t ≤ 1+t by grind) (show 0 ≤ 1+L by grind)
  have w := Rat.mul_le_mul_of_nonneg_left
    (show 1+L ≤ 1+C by grind) (show 0 ≤ 1+t by grind)
  constructor
  · apply Rat.le_of_mul_le_mul_left _ pos
    grind
  · apply Rat.le_of_mul_le_mul_left _ pos
    grind

theorem cap_attained (C : Rat) :
    dpProxy (dpDepot 1 C (by decide +kernel) (by decide +kernel)) - dpGain 1 C = 1+C := by
  have k := overstatement 1 C (by decide +kernel) (by decide +kernel)
  grind only

/-- The same four columns as the laboratory table, read at charge sixteen. -/
def readings (t : Rat) : Rat × Rat × Rat × Rat :=
  (dpVisits t, t * dpVisits t, dpGain t 16, 2 - dpGain t 16)

theorem eighths :
    ([0,1/8,2/8,3/8,4/8,5/8,6/8,7/8,1] : List Rat).map readings =
      [(2,0,2,0), (16/9,2/9,-16/9,34/9), (8/5,2/5,-24/5,34/5),
       (16/11,6/11,-80/11,102/11), (4/3,2/3,-28/3,34/3),
       (16/13,10/13,-144/13,170/13), (8/7,6/7,-88/7,102/7),
       (16/15,14/15,-208/15,238/15), (1,1,-15,17)] := by
  decide +kernel

theorem unreachable (L : Rat) :
    dpVisits 0 = 2 ∧ 0 * dpVisits 0 = 0 ∧
    dpGain 0 L = 2 ∧ dpDeployment 0 L true = -2*L := by
  have a : dpVisits 0 = 2 := by decide +kernel
  have b := (dpAudit 0 L (by decide +kernel) (by decide +kernel)).2.1
  rw [a] at b
  exact ⟨a,by grind,by grind,rfl⟩

def price (B : Rat) := 8 + 9*B/2

theorem price_at_eighth (B : Rat) (p : 0 ≤ B) :
    0 ≤ price B ∧ dpGain (1/8) (price B) = -B ∧
    2 - dpGain (1/8) (price B) = 2+B := by
  have a : dpVisits (1/8) = 16/9 := dpEighth.1
  rw [(dpAudit (1/8) (price B) (by decide +kernel) (by decide +kernel)).2.1,a]
  unfold price
  grind

theorem four_prices :
    ([0,1,16/9,50] : List Rat).map price = [8,25/2,16,233] := by
  decide +kernel

/-- With zero rewards, stopping early can still produce a positive target. -/
theorem zero_rewards :
    let xs : List TdRow := [⟨0,4,1⟩,⟨0,0,1⟩]
    tdLambda (1/2) (1/2) 2 xs = 1 ∧ tdReturn (1/2) 0 xs = 0 := by
  decide +kernel

def passage (w : Rat) : List TdRow := [⟨1,4,1⟩,⟨-2,8,w⟩]

/-- Record the trace *after* incorporating each current feature. -/
def traces (g l z : Rat) : List TdRow → List Rat
  | [] => []
  | x :: xs =>
    let y := x.w + g*l*z
    y :: traces g l y xs

theorem two_features (w : Rat) :
    traces (1/2) (1/2) 0 (passage w) = [1,w+1/4] ∧
    tdFront (1/2) (1/2) 2 (passage w) = 1/2 - 2*w ∧
    tdBack (1/2) (1/2) 0 2 (passage w) = 1/2 - 2*w := by
  have eq := tdForwardBackward (1/2) (1/2) 2 (passage w)
  rw [← eq]
  simp only [traces,passage,tdBack,tdDelta,List.cons.injEq]
  grind

theorem passage_values :
    tdLambda (1/2) (1/2) 2 tdHall = 5/2 ∧
    tdLambda (1/2) (1/2) 4 tdHall.tail = 2 ∧
    tdDelta (1/2) 2 ⟨1,4,1⟩ = 1 ∧ tdDelta (1/2) 4 ⟨-2,8,1⟩ = -2 ∧
    traces (1/2) (1/2) 0 tdHall = [1,5/4] ∧
    tdFront (1/2) (1/2) 2 tdHall = -3/2 ∧
    tdBack (1/2) (1/2) 0 2 tdHall = -3/2 := by
  decide +kernel

theorem missing_feature :
    traces (1/2) (1/2) 0 (passage 0) = [1,1/4] ∧
    tdFront (1/2) (1/2) 2 (passage 0) = 1/2 ∧
    tdBack (1/2) (1/2) 0 2 (passage 0) = 1/2 := by
  decide +kernel

/-- The stored first error used prediction four. Now revise just the
prediction read at the start of the second row by a rational increment a. -/
def revised (a : Rat) :=
  tdDelta (1/2) 2 ⟨1,4,1⟩ + (5/4)*tdDelta (1/2) (4+a) ⟨-2,8,1⟩

theorem revised_error (a : Rat) :
    revised a - tdFront (1/2) (1/2) 2 tdHall = -5*a/4 ∧
    (revised a = tdFront (1/2) (1/2) 2 tdHall ↔ a = 0) := by
  rw [tdVisits.2.1]
  unfold revised tdDelta
  grind

theorem tickets :
    tdChoose 5 1 = false ∧ tdChoose 1 5 = true ∧
    (tdBest 5 1 + tdBest 1 5)/2 = 5 ∧
    (tdPick 5 1 (tdChoose 5 1) + tdPick 1 5 (tdChoose 5 1) +
      tdPick 5 1 (tdChoose 1 5) + tdPick 1 5 (tdChoose 1 5))/4 = 3 := by
  decide +kernel

/-- Squared error on the sign tree has only the two displayed values. -/
theorem alarm_values :
    let ws : List Rat := [1/3,1/3,1/3]
    tdEnergy ws = 1/3 ∧
    tdSigns 0 ws (fun z => if z*z = 1 then 1 else 0) = 1/4 ∧
    tdSigns 0 ws (fun z => if z*z = 1/9 then 1 else 0) = 3/4 := by
  decide +kernel

theorem zero_step {S : Type} [DecidableEq S] (g : Rat) (Q : TdQ S)
    (xs : List (TdSample S)) (h : ∀ x ∈ xs, x.a = 0) :
    tdScan g Q xs = Q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : tdWrite g Q x = Q := by
      funext i
      simp [tdWrite,h x (by simp),tdMix]
      grind
    rw [tdScan,e]
    exact ih (fun y r => h y (List.mem_cons_of_mem x r))

/-- The direct retention product is insensitive to permutation even
though the learner can use a different intermediate table at each row. -/
theorem reorder {S : Type} [DecidableEq S] (i : S × Bool)
    {xs ys : List (TdSample S)} (p : xs.Perm ys) :
    tdLeft i xs = tdLeft i ys := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [tdLeft,ih]
  | swap x y xs =>
    by_cases a : i = x.i <;> by_cases b : i = y.i <;>
      simp only [tdLeft] <;> grind
  | trans _ _ ih jh => exact ih.trans jh

theorem one_visit {S : Type} [DecidableEq S] (g h : Rat) (T : TdQ S)
    (i : S × Bool) (xs : List (TdSample S)) (s : tdSound g h T xs)
    (a : Rat) (u : ∃ y ∈ xs, i = y.i ∧ a ≤ y.a) :
    tdLeft i xs ≤ 1-a := by
  induction xs with
  | nil => simp at u
  | cons x xs ih =>
    have w := s x (by simp)
    have t : tdSound g h T xs :=
      fun z h => s z (List.mem_cons_of_mem x h)
    have m := tdLeftBounds g h T i xs t
    obtain ⟨y,r,k,l⟩ := u
    rw [tdLeft]
    rcases List.mem_cons.mp r with b|b
    · subst y
      rw [ite_eq_left k]
      have z := Rat.mul_le_mul_of_nonneg_left m.2
        (show 0 ≤ 1-x.a by have := w.2.1; grind)
      grind
    · have a' := ih t ⟨y,b,k,l⟩
      have z := Rat.mul_nonneg w.1 m.1
      split <;> grind

/-- Both cells and their maximum after the first write of a block. -/
theorem first_row (d : Rat) (u : 0 ≤ d) :
    let P := tdWrite (1/2) (tdFlat (2+d)) tdFirst
    P ((),false) = 2+(3/4)*d ∧ P ((),true) = 2+d ∧
    tdHigh P () = 2+d := by
  let Q := tdFlat (2+d)
  let P := tdWrite (1/2) Q tdFirst
  have q : tdHigh Q () = 2+d := by
    simp [tdHigh,Q,tdFlat,tdBest,tdPick,tdChoose]
  have l : P ((),false) = 2+(3/4)*d := by
    simp [P,tdWrite,tdFirst,tdTarget,q,tdMix]
    unfold Q tdFlat
    grind
  have r : P ((),true) = 2+d := by
    simp [P,tdWrite,tdFirst,Q,tdFlat]
  refine ⟨l,r,?_⟩
  change tdHigh P () = 2+d
  have z : 2+(3/4)*d ≤ 2+d := by grind
  simp [tdHigh,l,r,tdBest,tdChoose,z,tdPick]

def radius (n : Nat) : Rat := 2+(3/4)^n*4

theorem replay (n : Nat) :
    let Q := tdScan (1/2) (tdFlat 6) (List.replicate n tdPair).flatten
    let P := tdWrite (1/2) Q tdFirst
    Q = tdFlat (radius n) ∧ P ((),false) = radius (n+1) ∧
    P ((),true) = radius n ∧ tdHigh P () = radius n ∧
    (∀ e, tdBox e Q (tdFlat 0) ↔ radius n ≤ e) := by
  have r : (6 : Rat) = 2+4 := by decide +kernel
  have x := tdPairExact n 4 (by decide +kernel)
  rw [← r] at x
  let d : Rat := (3/4)^n*4
  have nd : 0 ≤ d := Rat.mul_nonneg (Rat.pow_nonneg (by decide +kernel)) (by decide +kernel)
  have u := first_row d nd
  have t : radius (n+1) = 2+(3/4)*d := by
    unfold radius d
    rw [Rat.pow_succ]
    grind
  dsimp only
  rw [x,t]
  refine ⟨rfl,u.1,u.2.1,u.2.2,?_⟩
  intro e
  constructor
  · intro h
    have k := (h ((),false)).1
    simpa [tdFlat,radius,Rat.zero_add] using k
  · intro h i
    change tdNear e (2+d) 0
    change 2+d ≤ e at h
    unfold tdNear
    grind

theorem replay_values :
    (List.range 11).map radius =
      [6,5,17/4,59/16,209/64,755/256,2777/1024,
       10379/4096,39329/16384,150755/65536,583337/262144] := by
  decide +kernel

theorem both_losses (e : Rat) (p : 0 < e) :
    let T : TdQ Unit := fun i => if i.2 then 0 else 2*e
    let Q := tdFlat e
    tdAct Q () = true ∧ tdHigh T () - T ((),false) = 0 ∧
    tdHigh T () - T ((),true) = 2*e := by
  have z : ¬ 2*e ≤ 0 := by grind
  simp [tdAct,tdFlat,tdChoose,tdHigh,tdBest,tdPick,z]
  grind

end C37.Paths
