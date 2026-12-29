import Std

set_option warningAsError true
set_option autoImplicit false

/-!
# Weighted cut obstructions for arithmetic tensor geometry

A self-contained extension of Chapters 35 and 36. All loads are whole
bits. A finite cut measure has nonnegative integer masses, allowing a
common denominator to be cleared throughout. The type of cut names is
arbitrary, and repeated names and zero masses are permitted.

The external mathematical inputs appear explicitly in `Presentation`.
They are bounds on flattening ranks. This module proves the finite
comparison and the asymptotic obstruction from those bounds. It does
not assume the integrated inequality, a common maximizing summand,
or a uniform bound on the deficits of individual cuts.
-/

namespace ATG.Formalization

variable {C : Type}

/-- A cut carries its name and its mass in the finite measure. -/
structure Cut (C : Type) where
  name : C
  mass : Nat

/-- A network is observed through its crossing loads, in bits. -/
abbrev Load (C : Type) := C → Nat

/-- Total load, weighted by the masses of the cuts. -/
def cost : List (Cut C) → Load C → Nat
  | [], _ => 0
  | p :: ps, u => p.mass * u p.name + cost ps u

/-- Total mass of the separating cuts under consideration. -/
def mass (ps : List (Cut C)) := cost ps (fun _ => 1)

/-- Capacity before taking a logarithm. Each summand contributes
at most the product of its crossing wire dimensions. -/
def capacity : List (Load C) → C → Nat
  | [], _ => 0
  | u :: us, c => 2 ^ u c + capacity us c

/-- Pointwise maximum of the loads, with zero for an empty list. -/
def envelope : List (Load C) → Load C
  | [], _ => 0
  | u :: us, c => max (u c) (envelope us c)

/-- The gap charges the exact deficit separately on each cut. -/
def gap (ps : List (Cut C)) (us : List (Load C)) (u : Load C) :=
  cost ps (fun c => envelope us c - u c)

/-- The part of the allowance that can depend on the number of
copies. The parameter h bounds the summand count by 2 to the h. -/
def overhead (ps : List (Cut C)) (us : List (Load C))
    (u : Load C) (h : Nat) := gap ps us u + h * mass ps

/-- Input hypotheses for n copies of a target load t. The observed
rank R is a witness. The factor sixteen is the rank stability input
of Chapter 17. The second inequality expresses subadditivity and
the crossing rank bound for the actual list of summands. Only the
listed cuts of positive mass require either rank hypothesis. -/
structure Presentation (ps : List (Cut C)) (t : Load C)
    (n h : Nat) (us : List (Load C)) (R : C → Nat) : Prop where
  count : us.length ≤ 2 ^ h
  stable : ∀ p ∈ ps, 0 < p.mass →
    2 ^ (n * t p.name) ≤ 16 * R p.name
  rank : ∀ p ∈ ps, 0 < p.mass → R p.name ≤ capacity us p.name

/-- Positive mass is essential only for the pointwise comparison. -/
theorem cost_mono (ps : List (Cut C)) (u v : Load C)
    (h : ∀ p ∈ ps, 0 < p.mass → u p.name ≤ v p.name) :
    cost ps u ≤ cost ps v := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    apply Nat.add_le_add
    · by_cases hp : 0 < p.mass
      · exact Nat.mul_le_mul_left _ (h p (by simp) hp)
      · have hz : p.mass = 0 := by omega
        simp [hz]
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Integration distributes over addition of loads. -/
theorem cost_add (ps : List (Cut C)) (u v : Load C) :
    cost ps (fun c => u c + v c) = cost ps u + cost ps v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [cost, Nat.mul_add, ih]
    omega

/-- Repeating a target n times multiplies its cost by n. -/
theorem cost_scale (ps : List (Cut C)) (n : Nat) (u : Load C) :
    cost ps (fun c => n * u c) = n * cost ps u := by
  induction ps with
  | nil => simp [cost]
  | cons p ps ih =>
    simp only [cost, ih]
    grind

/-- A constant per-cut loss is charged on the separating mass. -/
theorem cost_const (ps : List (Cut C)) (k : Nat) :
    cost ps (fun _ => k) = k * mass ps := by
  simpa [mass] using cost_scale ps k (fun _ => 1)

/-- Each actual summand lies below the envelope at every cut. -/
theorem le_envelope {us : List (Load C)} {u : Load C}
    (hu : u ∈ us) (c : C) : u c ≤ envelope us c := by
  induction us with
  | nil => simp at hu
  | cons v vs ih =>
    rw [envelope]
    rcases List.mem_cons.mp hu with h | h
    · rw [h]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Derive the coarse capacity estimate from every summand,
allowing different maximizing summands at different cuts. -/
theorem capacity_bound (us : List (Load C)) (c : C) :
    capacity us c ≤ us.length * 2 ^ envelope us c := by
  induction us with
  | nil => simp [capacity]
  | cons u us ih =>
    have a : 2 ^ u c ≤ 2 ^ envelope (u :: us) c :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
    have b : 2 ^ envelope us c ≤ 2 ^ envelope (u :: us) c :=
      Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
    rw [capacity, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add
      (Nat.le_trans ih (Nat.mul_le_mul_left _ b)) a

variable {ps : List (Cut C)} {t u : Load C} {us : List (Load C)}
  {n h : Nat} {R : C → Nat}

/-- A pointwise bound in bits, derived by monotonicity of integral
powers rather than any rounding convention for real logarithms. -/
theorem Presentation.bits (P : Presentation ps t n h us R)
    {p : Cut C} (hp : p ∈ ps) (hm : 0 < p.mass) :
    n * t p.name ≤ envelope us p.name + (h + 4) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ 16 * R p.name := P.stable p hp hm
    _ ≤ 16 * capacity us p.name :=
      Nat.mul_le_mul_left _ (P.rank p hp hm)
    _ ≤ 16 * (us.length * 2 ^ envelope us p.name) :=
      Nat.mul_le_mul_left _ (capacity_bound us p.name)
    _ ≤ 16 * (2 ^ h * 2 ^ envelope us p.name) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ P.count)
    _ = 2 ^ (4 + (h + envelope us p.name)) := by
      rw [Nat.pow_add, Nat.pow_add]
    _ = _ := by congr 1; omega

/-- The envelope comparison uses the actual list of networks
and charges the four-bit stability allowance just once per cut. -/
theorem Presentation.total (P : Presentation ps t n h us R) :
    n * cost ps t ≤ cost ps (envelope us) + (h + 4) * mass ps := by
  have B := cost_mono ps (fun c => n * t c)
    (fun c => envelope us c + (h + 4))
    (fun _ hp hm => P.bits hp hm)
  rw [cost_scale, cost_add ps (envelope us) (fun _ => h + 4),
    cost_const] at B
  exact B

/-- For an actual candidate the integrated deficit restores exactly
the envelope, including when different cuts have different gaps. -/
theorem gap_exact (ps : List (Cut C)) (hu : u ∈ us) :
    cost ps u + gap ps us u = cost ps (envelope us) := by
  unfold gap
  rw [← cost_add]
  have e : (fun c => u c + (envelope us c - u c)) =
      envelope us := by
    funext c
    exact Nat.add_sub_of_le (le_envelope hu c)
  rw [e]

/-- Main finite comparison. The same selected network is used in
the cost and the gap, with no uniform pointwise slack hypothesis. -/
theorem Presentation.comparison (P : Presentation ps t n h us R)
    (hu : u ∈ us) :
    n * cost ps t ≤ cost ps u + overhead ps us u h + 4 * mass ps := by
  have B := P.total
  rw [← gap_exact ps hu, Nat.add_mul] at B
  unfold overhead
  omega


/-- A variable per-cut allowance bounds the gap after integration.
Taking a constant budget recovers Chapter 35 by cost_const. -/
theorem gap_le_budget (ps : List (Cut C)) (us : List (Load C))
    (u budget : Load C)
    (H : ∀ p ∈ ps, 0 < p.mass →
      envelope us p.name ≤ u p.name + budget p.name) :
    gap ps us u ≤ cost ps budget := by
  apply cost_mono
  intro p hp hm
  have a := H p hp hm
  omega

/-- On the input list, larger weighted cost is equivalent to a
smaller integrated gap. This says nothing about uniform slack. -/
theorem gap_le_iff_cost_ge {v : Load C} (ps : List (Cut C))
    (hu : u ∈ us) (hv : v ∈ us) :
    gap ps us u ≤ gap ps us v ↔ cost ps v ≤ cost ps u := by
  have a := gap_exact ps hu
  have b := gap_exact ps hv
  omega

/-- Some actual input minimizes the integrated gap, even if no
single input attains the envelope on all positive-mass cuts. -/
theorem exists_min_gap (ps : List (Cut C)) (us : List (Load C))
    (hne : us ≠ []) :
    ∃ u ∈ us, ∀ v ∈ us, gap ps us u ≤ gap ps us v := by
  suffices H : ∃ u ∈ us, ∀ v ∈ us, cost ps v ≤ cost ps u by
    obtain ⟨u, hu, best⟩ := H
    exact ⟨u, hu, fun v hv =>
      (gap_le_iff_cost_ge ps hu hv).mpr (best v hv)⟩
  induction us with
  | nil => exact False.elim (hne rfl)
  | cons w ws ih =>
    by_cases he : ws = []
    · subst ws
      exact ⟨w, by simp, by simp⟩
    obtain ⟨v, hv, best⟩ := ih he
    rcases Nat.le_total (cost ps w) (cost ps v) with h | h
    · refine ⟨v, List.mem_cons_of_mem _ hv, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact best y hy
    · refine ⟨w, by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans (best y hy) h

/-- If an input saves at least one unit per d copies and the
variable losses consume at most half that saving, only the fixed
four-bit term can pay the rest. The resulting cutoff is explicit. -/
theorem Presentation.copy_cutoff (P : Presentation ps t n h us R)
    (hu : u ∈ us) (d : Nat)
    (saving : d * cost ps u + n ≤ d * (n * cost ps t))
    (small : (2*d) * overhead ps us u h ≤ n) :
    n ≤ 8 * d * mass ps := by
  have B := Nat.mul_le_mul_left d (P.comparison hu)
  rw [Nat.mul_add, Nat.mul_add] at B
  rw [Nat.mul_assoc] at small
  have e : 8 * d * mass ps = 2 * (d * (4 * mass ps)) := by
    grind
  rw [e]
  omega

/-- A sequence is sublinear here when for every positive integer
scale its scaled terms are eventually bounded by the index.
This formulation needs neither real numbers nor division. -/
def Sublinear (a : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n → k * a n ≤ n

/-- Two independently sublinear losses have sublinear sum. -/
theorem Sublinear.add {a b : Nat → Nat}
    (ha : Sublinear a) (hb : Sublinear b) :
    Sublinear (fun n => a n + b n) := by
  intro k hk
  obtain ⟨A, hA⟩ := ha (2*k) (by omega)
  obtain ⟨B, hB⟩ := hb (2*k) (by omega)
  refine ⟨max A B, ?_⟩
  intro n hn
  have x := hA n (by omega)
  have y := hB n (by omega)
  rw [Nat.mul_assoc] at x y
  rw [Nat.mul_add]
  omega

/-- At fixed placement the mass does not vary with n. -/
theorem Sublinear.mul_const {a : Nat → Nat}
    (ha : Sublinear a) (m : Nat) :
    Sublinear (fun n => a n * m) := by
  intro k hk
  obtain ⟨N, H⟩ := ha (k*m + 1) (by omega)
  refine ⟨N, ?_⟩
  intro n hn
  calc
    _ = (k*m)*a n := by grind
    _ ≤ (k*m+1)*a n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := H n hn

/-- Asymptotic obstruction. At fixed positive d, sufficiently many
copies cannot save even 1/d of a mass unit per copy. Both the input
list and the selected input may vary with n. The loss hypotheses
are separate, with no assumption about the rate of convergence.
The result holds conditionally at every large n where the proposed
rank data and the candidate membership are actually available. -/
theorem eventually_no_saving (ps : List (Cut C)) (t : Load C)
    (nets : Nat → List (Load C)) (pick : Nat → Load C)
    (bits : Nat → Nat)
    (hg : Sublinear (fun n => gap ps (nets n) (pick n)))
    (hb : Sublinear bits) (d : Nat) (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ ranks : C → Nat,
      Presentation ps t n (bits n) (nets n) ranks →
      pick n ∈ nets n →
      d * (n * cost ps t) < d * cost ps (pick n) + n := by
  have low := hg.add (hb.mul_const (mass ps))
  obtain ⟨M, bound⟩ := low (2*d) (by omega)
  refine ⟨max M (8*d*mass ps+1), ?_⟩
  intro n hn ranks P member
  apply Nat.lt_of_not_ge
  intro saving
  have small := bound n (by omega)
  have cutoff := P.copy_cutoff member d saving small
  omega

/-!
## A rejection that uniform slack alone misses

Triangle sides AB, BC and AC have lengths three, five and four.
The three singleton cut masses are one, two and three. The proposed
target is 106 shared bits across all three vertices. One summand
has wire loads (51,50,48) and the other has (48,49,51). The first
candidate's deficits are zero, zero and two. A uniform charge of
two on every cut allows the proposal, whereas its actual integrated
gap is only six, which rules the proposal out.
-/

/-- The three singleton partitions. -/
inductive Vertex where
  | A | B | C

/-- A triangle with masses scaled as in Chapter 36. -/
def triangle : List (Cut Vertex) :=
  [⟨.A, 1⟩, ⟨.B, 2⟩, ⟨.C, 3⟩]

/-- Wire bits on AB, BC and AC give the loads of the incident cuts. -/
def triangleNet (x y z : Nat) : Load Vertex
  | .A => x + z
  | .B => x + y
  | .C => y + z

def firstNet := triangleNet 51 50 48
def proposal := [firstNet, triangleNet 48 49 51]
def shared : Load Vertex := fun _ => 106

/-- The uniform two-bit comparison on the first candidate passes. -/
theorem uniform_test_passes :
    (∀ c, envelope proposal c ≤ firstNet c + 2) ∧
    cost triangle shared ≤
      cost triangle firstNet + (4 + 1 + 2) * mass triangle := by
  constructor
  · intro c
    cases c <;> decide
  · decide

/-- Exact costs in the nonuniform comparison. -/
theorem triangle_costs :
    cost triangle shared = 636 ∧ cost triangle firstNet = 595 ∧
    gap triangle proposal firstNet = 6 ∧ mass triangle = 6 := by
  decide

/-- No output ranks can meet all the hypotheses for this proposal.
The contradiction is 636 ≤ 595 + 6 + 6 + 24. -/
theorem reject_triangle (ranks : Vertex → Nat) :
    ¬ Presentation triangle shared 1 1 proposal ranks := by
  intro P
  have member : firstNet ∈ proposal := List.mem_cons_self
  have b := P.comparison member
  obtain ⟨a, c, g, m⟩ := triangle_costs
  unfold overhead at b
  rw [a, c, g, m] at b
  omega

end ATG.Formalization
