import C26Lab.Design

set_option warningAsError true

namespace C26.Risk

open Std Lean.Grind C26.Query C26.Design

/-!
# From a squared residual to a decision tree

The probability bound concerns sign recovery. Its application to a real
least squares solver needs a reduction in the correct direction. Every
successful fit must recover the sign. The converse fails for a general
solver, because a large positive coefficient need not be close to one.
For the attaining algorithm we output the signed unit itself.

Use any linearly ordered commutative ring, including the arithmetic of
the real numbers. The visible row has design zero and response one.
Its sole effect is to add one unit to both squared losses.
-/

variable {R : Type} [CommRing R] [LE R] [LT R]
  [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def target (R : Type) [CommRing R] (s : Bool) : R :=
  if s then 1 else -1

def loss (x : R) (s : Bool) := 1 + (x - target R s)^2

theorem optimum (x : R) (s : Bool) :
    loss (target R s) s = 1 ∧ 1 ≤ loss x s := by
  have u := OrderedRing.sq_nonneg (a := x - target R s)
  unfold loss
  grind

theorem pair_loss (x : R) :
    loss x true + loss x false = 4 + 2*x^2 ∧
    loss (0 : R) true = 2 ∧ loss (0 : R) false = 2 := by
  simp only [loss,target,ite_false,ite_true,Bool.false_eq_true]
  grind

theorem minimax (x : R) :
    2 ≤ loss x true ∨ 2 ≤ loss x false := by
  have p := (pair_loss x).1
  have z := OrderedRing.sq_nonneg (a := x)
  grind

variable [DecidableLT R]

def bit (x : R) : Bool := decide (0 < x)

theorem fit_sign (x : R) (s : Bool) (h : loss x s < 2) :
    bit x = s := by
  have z := OrderedRing.sq_nonneg (a := x)
  cases s <;> simp [loss, target, bit] at * <;> grind

/-- A successful noiseless exact fit also decodes correctly. -/
theorem exact_sign (x : R) (s : Bool)
    (h : (x-target R s)^2 = 0) : bit x = s := by
  apply fit_sign
  unfold loss
  rw [h]
  grind

/-- A solver can compute any coefficient it wishes at a leaf. -/
inductive Solver (R : Type) where
  | stop (x : R)
  | ask (i : Nat) (zero neg pos : Solver R)

def estimate : Solver R → Nat → Bool → R
  | .stop x, _, _ => x
  | .ask i z n p, j, s =>
    if i = j then (if s then estimate p j s else estimate n j s)
    else estimate z j s

def decode : Solver R → Tree
  | .stop x => .stop (bit x)
  | .ask i z n p => .ask i (decode z) (decode n) (decode p)

def predict (R : Type) [CommRing R] : Tree → Solver R
  | .stop s => .stop (target R s)
  | .ask i z n p =>
    .ask i (predict R z) (predict R n) (predict R p)

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem same_decision (t : Solver R) (j : Nat) (s : Bool) :
    run (decode t) j s = bit (estimate t j s) := by
  induction t with
  | stop => rfl
  | ask i z n p a b c =>
    simp only [decode,run,estimate]
    split
    · split <;> assumption
    · exact a

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLT R] in
theorem same_prediction (t : Tree) (j : Nat) (s : Bool) :
    estimate (predict R t) j s = target R (run t j s) := by
  induction t with
  | stop => rfl
  | ask i z n p a b c =>
    simp only [predict,run,estimate]
    split
    · split <;> assumption
    · exact a

theorem recover (t : Tree) : decode (predict R t) = t := by
  induction t with
  | stop s =>
    have h := (optimum (target R s) s).1
    have k := fit_sign (target R s) s (by rw [h]; grind)
    rw [predict,decode,k]
  | ask i z n p a b c => rw [predict,decode,a,b,c]

def accept (t : Solver R) (j : Nat) (s : Bool) : Nat :=
  if loss (estimate t j s) s < 2 then 1 else 0

theorem relax (t : Solver R) (j : Nat) (s : Bool) :
    accept t j s ≤ win (decode t) j s := by
  unfold accept win
  rw [same_decision]
  split
  · next h => rw [fit_sign _ _ h]; simp
  · exact Nat.zero_le _

theorem tight (t : Tree) (j : Nat) (s : Bool) :
    accept (predict R t) j s = win t j s := by
  apply Nat.le_antisymm
  · have k := relax (predict R t) j s
    rwa [recover] at k
  · unfold win accept
    rw [same_prediction]
    by_cases h : run t j s = s
    · rw [h,(optimum (target R s) s).1]
      have u : (1 : R) < 2 := by grind
      simp [u]
    · simp [h]

/-!
## What is needed of a random seed?

Represent a law by its expectation on bounded natural counts. All uses
of additivity and monotonicity below are explicitly bounded. For example,
the number of correct answers to one question is either zero or one.
Taking the seed space to be a countable set of decision trees permits
ordinary nonuniform real-valued probabilities. No independence between
different answers of a single tree is assumed.
-/

attribute [local instance] Semiring.natCast

def Bounded {Ω : Type} (f : Ω → Nat) : Prop :=
  ∃ k, ∀ w, f w ≤ k

structure Law (Ω R : Type) [CommRing R] [LE R] where
  read : (Ω → Nat) → R
  constant : ∀ k, read (fun _ => k) = (k : R)
  add : ∀ f g, Bounded f → Bounded g →
    read (fun w => f w + g w) = read f + read g
  mono : ∀ f g, Bounded g → (∀ w, f w ≤ g w) → read f ≤ read g

variable {Ω : Type}

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLT R] in
theorem bounded_score (xs : List Nat) (a : Ω → Tree) :
    Bounded (fun w => wins xs (a w)) := by
  refine ⟨xs.length + xs.length, fun w => ?_⟩
  exact Nat.le_trans (wins_bound _ _)
    (Nat.add_le_add_left (List.length_filter_le _ _) _)

omit [DecidableLT R] in
theorem average_lower (p : Law Ω R) (a : Ω → Tree)
    (xs : List Nat)
    (h : ∀ j ∈ xs, ∀ s, 9 ≤ 10*p.read (fun w => win (a w) j s)) :
    18*(xs.length : R) ≤ 10*p.read (fun w => wins xs (a w)) := by
  induction xs with
  | nil =>
    change 18*((0 : Nat) : R) ≤ 10*p.read (fun _ => 0)
    rw [p.constant, Semiring.natCast_zero]
    grind
  | cons j xs ih =>
    have u := h j (by simp) false
    have v := h j (by simp) true
    have t := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have k (s : Bool) : Bounded (fun w => win (a w) j s) :=
      ⟨1,fun w => win_le_one _ _ _⟩
    have z : Bounded
        (fun w => win (a w) j false + win (a w) j true) :=
      ⟨2,fun _ => Nat.add_le_add (win_le_one ..) (win_le_one ..)⟩
    change 18*((xs.length+1 : Nat) : R) ≤ 10*p.read (fun w =>
      win (a w) j false + win (a w) j true + wins xs (a w))
    rw [p.add _ _ z (bounded_score xs a), p.add _ _ (k false)
      (k true), Semiring.natCast_succ]
    grind

omit [DecidableLT R] in
theorem average_budget (p : Law Ω R) (a : Ω → Tree)
    (xs : List Nat) (m : Nat) (hx : xs.Nodup)
    (cost : ∀ w, Within xs (a w) m)
    (h : ∀ j ∈ xs, ∀ s, 9 ≤ 10*p.read (fun w => win (a w) j s)) :
    4*xs.length ≤ 5*m := by
  have u := average_lower p a xs h
  have v := p.mono (fun w => wins xs (a w)) (fun _ => xs.length+m)
    ⟨_,fun _ => Nat.le_refl _⟩
    (fun w => Nat.le_trans (wins_bound _ _)
      (Nat.add_le_add_left (path_bound _ _ _ hx (cost w)) _))
  rw [p.constant,Semiring.natCast_add] at v
  apply OrderedRing.le_of_natCast_le_natCast (R := R)
  rw [Semiring.natCast_mul,Semiring.natCast_mul]
  grind

/-- The true loss test implies the relaxed guarantee in the proof
of Proposition 1.2. Query costs are evaluated only on promised data. -/
theorem solver_budget (p : Law Ω R) (a : Ω → Solver R)
    (xs : List Nat) (m : Nat) (hx : xs.Nodup)
    (cost : ∀ w, Within xs (decode (a w)) m)
    (h : ∀ j ∈ xs, ∀ s,
      9 ≤ 10*p.read (fun w => accept (a w) j s)) :
    4*xs.length ≤ 5*m := by
  apply average_budget p (fun w => decode (a w)) xs m hx cost
  intro j hj s
  have v := p.mono _ _ ⟨1,fun w => win_le_one (decode (a w)) j s⟩
    (fun w => relax (a w) j s)
  have := h j hj s
  grind

theorem exact_size (j : Nat) (hj : j ∈ fifteenRows) (s : Bool) :
    (scheme.map (fun t => accept (predict R t) j s)).sum = 819 := by
  simp only [tight]
  exact good_seeds j hj s

/-- At the promised scale, eleven calls cannot suffice whatever the
seed law. This conclusion charges distinct requests on actual runs. -/
theorem loss_lower (p : Law Ω R) (a : Ω → Solver R) (m : Nat)
    (cost : ∀ w, Within fifteenRows (decode (a w)) m)
    (h : ∀ j ∈ fifteenRows, ∀ s,
      9 ≤ 10*p.read (fun w => accept (a w) j s)) :
    12 ≤ m := by
  have b := solver_budget p a _ m List.nodup_range cost h
  rw [List.length_range] at b
  omega

/-- The single lottery works on each of the thirty inputs. -/
theorem loss_upper :
    let ts := scheme.map (predict R)
    ts.length = 910 ∧
      (∀ q ∈ ts, Within fifteenRows (decode q) 12) ∧
      ∀ j ∈ fifteenRows, ∀ s,
        10 * (ts.map (fun q => accept q j s)).sum = 9 * ts.length := by
  dsimp only
  rw [List.length_map,seed_count]
  refine ⟨rfl,?_,?_⟩
  · intro q hq
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
    rw [recover]
    exact lottery_within _ List.nodup_range 12 t ht
  · intro j hj s
    rw [List.map_map]
    change 10 * (scheme.map
      (fun t => accept (predict R t) j s)).sum = 9*910
    rw [exact_size j hj]

end C26.Risk
