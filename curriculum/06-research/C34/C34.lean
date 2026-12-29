import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace MechanismDesign

/-!
# Mechanism Design

**Incentives, payments and certification**

What does it cost to induce an honest report? We move from a two-row menu to an ordered market, and then to a multidimensional example where checking pairs misses a profitable cycle. Finally we ask what a numerical verification can certify away from its test points.

## A route through the proofs

The catalogue preparation is C21, C7. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. A menu of outcomes

An allocation service sells priority on a single link. For each message it posts an expected allocation and a charge. A customer knows the worth of one unit of priority. We ask what an auditor must inspect to certify that no customer would prefer a false message. Other customers' reports remain fixed throughout each comparison. For a dominant-strategy guarantee the test must hold at every profile of those other reports.

Write $`q(r)` and $`p(r)` for quantity and payment. A true type $`v` reporting $`r` obtains $`v q(r)-p(r)`. This is the quasilinear model. Quantities can be fractional, and a negative payment is a transfer to the customer. Capacity, individual rationality and budget restrictions are separate tests. We begin with unrestricted real prices.
-/

noncomputable def payoff (v q p : ℝ) : ℝ := v * q - p

def Truthful (q p : ℝ → ℝ) : Prop :=
  ∀ v r, payoff v (q r) (p r) ≤ payoff v (q v) (p v)

/-!
## Two reports and a price interval

**Menu lemma.** Types $`x` and $`y` both weakly prefer their own rows exactly when the price increment lies between $`x` and $`y` times the quantity increment, in that order.

**Proof.** Move the price terms in the first incentive constraint to the right and collect the multiplier $`x`. Perform the reverse rearrangement in the second constraint. Both operations are reversible. The intermediate inequalities are useful even when the type space has no topology.
-/

theorem menu (x y a b s t : ℝ) :
    (payoff x b t ≤ payoff x a s ∧ payoff y a s ≤ payoff y b t) ↔
      (x * (b - a) ≤ t - s ∧ t - s ≤ y * (b - a)) := by
  unfold payoff
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> linarith

/-!
**Necessity of monotonicity.** In a truthful menu quantity cannot fall with value. For $`x<y`, comparing the endpoints of the price interval gives $`(y-x)(q(y)-q(x))\ge0`. A negative quantity change would give a strictly negative product. Equal types are immediate.
-/

theorem monotone_allocation {q p : ℝ → ℝ} (h : Truthful q p) :
    Monotone q := by
  intro x y le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have z := (menu x y (q x) (q y) (p x) (p y)).mp ⟨h x y, h y x⟩
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr bad)]

/-!
**Exercise.** Can two reports buy precisely the same service at different prices?

**Solution.** Compare the reports in both directions. The quantity difference vanishes, squeezing the payment difference to zero. This is a restriction on reports in the truthful domain. An unused, dominated option in a larger message space could have any higher price.
-/

theorem flat_price {q p : ℝ → ℝ} (h : Truthful q p)
    {x y : ℝ} (e : q x = q y) : p x = p y := by
  have z := (menu x y (q x) (q y) (p x) (p y)).mp ⟨h x y, h y x⟩
  rw [e, sub_self, mul_zero, mul_zero] at z
  linarith

/-!
# 2. Certifying an ordered market

Suppose bidders can report nonnegative integers. Store one row per bid, and an ordered list of valuations $`v_i`. The practitioner would like a certificate that can be inspected row by row. Pairwise truthfulness appears to require every pair of rows. The structure of a scalar valuation permits a shorter test.
-/

def Window (v q p : ℕ → ℝ) (i j : ℕ) : Prop :=
  v i * (q j - q i) ≤ p j - p i ∧
    p j - p i ≤ v j * (q j - q i)

/-!
## Joining intervals

**Local-to-global theorem.** Assume $`v` and $`q` are nondecreasing. If the price interval test holds between consecutive rows, it holds between any two ordered rows.

**Proof.** Induct on the upper index starting from the lower one. A zero-length comparison is equality. Split a long interval into an initial segment and one last step. The last quantity increment is nonnegative, so the valuation on its lower bound can be reduced to the initial valuation. The initial quantity increment is also nonnegative, so the valuation on its upper bound can be increased to the final valuation. Adding gives the desired endpoints because the intermediate payments cancel. This proof remains valid when adjacent quantities tie.
-/

theorem chain_window {v q p : ℕ → ℝ} (hv : Monotone v) (hq : Monotone q)
    (localTest : ∀ i, Window v q p i (i + 1)) {i j : ℕ} (h : i ≤ j) :
    Window v q p i j := by
  induction j, h using Nat.le_induction with
  | base => simp [Window]
  | succ j ij ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨c,d⟩ := localTest j
    have low := mul_le_mul_of_nonneg_right (hv ij)
      (sub_nonneg.mpr (hq (Nat.le_succ j)))
    have high := mul_le_mul_of_nonneg_right (hv (Nat.le_succ j))
      (sub_nonneg.mpr (hq ij))
    constructor <;> linarith

/-!
**Corollary.** No directed deviation pays. Order the two reports and take the corresponding half of the interval. The theorem applies on any finite prefix of the certified menu.
-/

theorem grid_truthful {v q p : ℕ → ℝ} (hv : Monotone v) (hq : Monotone q)
    (h : ∀ i, Window v q p i (i + 1)) (i j : ℕ) :
    payoff (v i) (q j) (p j) ≤ payoff (v i) (q i) (p i) := by
  unfold payoff
  rcases le_total i j with ij | ji
  · have a := (chain_window hv hq h ij).1
    linarith
  · have b := (chain_window hv hq h ji).2
    linarith

/-!
# 3. Designing the revenue frontier

Fix an initial charge. On a discrete grid each strictly positive quantity jump may leave a whole interval of possible price jumps. Put every increment at its upper endpoint. Who is indifferent at this endpoint? The higher type can buy the old quantity and get exactly the same utility.
-/

noncomputable def upperPrice (v q : ℕ → ℝ) (base : ℝ) : ℕ → ℝ
  | 0 => base
  | i + 1 => upperPrice v q base i + v (i + 1) * (q (i + 1) - q i)

/-!
**Implementation.** The recursion defines a truthful menu for nondecreasing valuations and quantities. The upper test holds with equality. Multiplication by the nonnegative quantity jump preserves the order of adjacent valuations, proving the lower test. Apply the preceding theorem.
-/

theorem upper_window {v q : ℕ → ℝ} (hv : Monotone v) (hq : Monotone q)
    (base : ℝ) (i : ℕ) : Window v q (upperPrice v q base) i (i + 1) := by
  unfold Window
  rw [upperPrice, add_sub_cancel_left]
  exact ⟨mul_le_mul_of_nonneg_right (hv (Nat.le_succ i))
    (sub_nonneg.mpr (hq (Nat.le_succ i))), le_rfl⟩

theorem upper_truthful {v q : ℕ → ℝ} (hv : Monotone v) (hq : Monotone q)
    (base : ℝ) (i j : ℕ) :
    payoff (v i) (q j) (upperPrice v q base j) ≤
      payoff (v i) (q i) (upperPrice v q base i) :=
  grid_truthful hv hq (upper_window hv hq base) i j

/-!
**Extremal theorem.** Every competing price rule with no higher initial charge and valid local tests is bounded pointwise by this recursion. For the induction step add its upper jump bound to the previous comparison. Multiplying the resulting inequalities by nonnegative masses and summing shows revenue dominance under every finitely supported prior on this grid.
-/

theorem pointwise_max {v q p : ℕ → ℝ} {base : ℝ} (h0 : p 0 ≤ base)
    (h : ∀ i, Window v q p i (i + 1)) (i : ℕ) :
    p i ≤ upperPrice v q base i := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [upperPrice]
    linarith [(h i).2]

theorem revenue_max {v q p : ℕ → ℝ} {base : ℝ} (h0 : p 0 ≤ base)
    (h : ∀ i, Window v q p i (i + 1)) (s : Finset ℕ)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ s, w i * p i ≤ ∑ i ∈ s, w i * upperPrice v q base i := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pointwise_max h0 h i) (hw i)

/-!
## Rent and participation

**Exercise.** A seller asks why the upper rule does not extract all surplus at every type. Compute the successive differences of truthful utility.

**Solution.** Expand the higher utility and replace the higher price by its recursion. Terms at the new quantity cancel. The remaining change is the old quantity times the valuation gap. If quantities are nonnegative, monotonicity of valuation makes every increment nonnegative. Consequently a nonnegative initial utility suffices for participation everywhere.
-/

theorem rent (v q : ℕ → ℝ) (base : ℝ) (i : ℕ) :
    payoff (v (i + 1)) (q (i + 1)) (upperPrice v q base (i + 1)) -
      payoff (v i) (q i) (upperPrice v q base i) =
    q i * (v (i + 1) - v i) := by
  unfold payoff
  rw [upperPrice]
  ring

theorem participation {v q : ℕ → ℝ} {base : ℝ} (hv : Monotone v)
    (hq : ∀ i, 0 ≤ q i) (hb : base ≤ v 0 * q 0) (i : ℕ) :
    0 ≤ payoff (v i) (q i) (upperPrice v q base i) := by
  induction i with
  | zero => exact sub_nonneg.mpr hb
  | succ i ih =>
    have z := mul_nonneg (hq i) (sub_nonneg.mpr (hv (Nat.le_succ i)))
    linarith [rent v q base i]

/-!
# 4. Thresholds and strategic ties

A single indivisible slot is awarded to reports at least as high as a cutoff $`c`. A winning report pays $`c` and a losing report pays zero. This rule is useful when the cutoff is a function of competitors' reports. Changing one's own bid must leave that function fixed.
-/

noncomputable def win (c r : ℝ) : ℝ := if c ≤ r then 1 else 0

noncomputable def charge (c r : ℝ) : ℝ := if c ≤ r then c else 0

/-!
**Threshold theorem.** Reporting truthfully maximizes payoff. If the value is at least the cutoff, winning gives nonnegative surplus. Otherwise winning gives a loss. Losing always gives zero. Comparing the two possible allocations proves both cases, with equality allowed at the cutoff.
-/

theorem threshold (c : ℝ) : Truthful (win c) (charge c) := by
  intro v r
  by_cases hv : c ≤ v <;> by_cases hr : c ≤ r <;>
    simp [payoff, win, charge, hv, hr] ; linarith

/-!
**Exercise.** A designer lets the winner pay her own report. Can a truthful allocation remain monotone and still be manipulable?

**Solution.** Fix the threshold at three. A bidder of value five wins at both four and five. Reporting four buys the same allocation one unit more cheaply, violating the flat-price condition. The allocation itself never changed.
-/

theorem own_bid_failure :
    payoff 5 (win 3 5) 5 < payoff 5 (win 3 4) 4 := by
  norm_num [payoff, win]

/-!
# 5. Menus with many goods

With several goods, types need not have a meaningful total order. Treat each type as a row of a valuation matrix $`V`. Column $`j` denotes the outcome assigned to report $`j`, so $`V(i,j)` measures how type $`i` values that outcome. The payment depends only on the column.
-/

def Implements {I : Type} (V : I → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ i j, V i j - p j ≤ V i i - p i

/-!
**Permutation obstruction.** In a finite truthful menu, reassigning outcomes by any permutation cannot raise total value.

**Proof.** Give each type its permuted report as a candidate deviation. Sum the constraints. Reindex the permuted payments using bijectivity. The identical payment sums cancel. A single violating permutation thus rules out every payment schedule.
-/

theorem permutation_test {I : Type} [Fintype I] (V : I → I → ℝ) (p : I → ℝ)
    (h : Implements V p) (σ : Equiv.Perm I) :
    ∑ i, V i (σ i) ≤ ∑ i, V i i := by
  have e : (∑ i, (V i (σ i) - p (σ i))) ≤ ∑ i, (V i i - p i) :=
    sum_le_sum fun i _ => h i (σ i)
  rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp σ p] at e
  linarith

/-!
## The smallest cyclic failure

Place three types on an oriented triangle. Each values its own outcome at one, its clockwise neighbor's at two and the remaining outcome at zero. Every pair is indifferent in aggregate to exchanging outcomes. The clockwise reassignment raises total value from three to six.

**Exercise.** Prove that even a payment vector of unrestricted sign cannot implement this menu. Give a quantitative lower bound on the largest gain from a deviation.

**Solution.** Each clockwise deviation gains one before prices. Its net gain includes the difference between two successive prices. Adding the three gains gives three, so at least one is at least one. Truthfulness would require every gain to be nonpositive. This argument also distinguishes the pairwise allocation test from a full incentive test with a single shared payment vector.
-/

noncomputable def triangle (i j : Fin 3) : ℝ :=
  if i = j then 1 else if j = i + 1 then 2 else 0

theorem pair_test (i j : Fin 3) :
    triangle i j + triangle j i = triangle i i + triangle j j := by
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff, Fin.val_add]

theorem cyclic_gain (a b c : ℝ) :
    1 ≤ 1 + a - b ∨ 1 ≤ 1 + b - c ∨ 1 ≤ 1 + c - a := by
  by_contra! h
  linarith

theorem impossible (p : Fin 3 → ℝ) : ¬ Implements triangle p := by
  intro h
  have a := h 0 1
  have b := h 1 2
  have c := h 2 0
  norm_num [triangle, Fin.ext_iff, Fin.val_add] at a b c
  linarith

/-!
# 6. From numerical tests to a guarantee

An auction learned from data often comes with a finite table of tested types. At a tested type the auditor may have bounded the gain against every report. Between tested types, both valuation and the truthful outcome may change. We separate these two issues.

**Stability lemma.** If two payoff tables differ by at most $`\delta` per entry, an $`\varepsilon` bound on deviation gains for one becomes an $`\varepsilon+2\delta` bound for the other. The deviating entry may rise while the truthful entry falls. Add those two one-sided bounds to the original incentive inequality.
-/

theorem transfer {I : Type} (U W : I → I → ℝ) (ε δ : ℝ)
    (test : ∀ i j, U i j ≤ U i i + ε)
    (near : ∀ i j, |W i j - U i j| ≤ δ) (i j : I) :
    W i j ≤ W i i + (ε + 2 * δ) := by
  linarith [test i j, (abs_le.mp (near i j)).2, (abs_le.mp (near i i)).1]

/-!
## An audit with a covering grid

Let $`G(v,r)` denote the gain from reporting $`r` at value $`v`. Suppose the auditor proves a uniform continuity estimate in the first argument for the gain itself. A rounding function returns a grid point within distance $`\rho`. At that point the audit must cover the entire deviation space.

**Extension theorem.** An upper grid bound $`\varepsilon` extends to $`\varepsilon+L\rho` when the gain is uniformly $`L`-Lipschitz in value. Compare with the rounded value at the same report and use nonnegativity of $`L` to substitute the mesh bound.
-/

theorem extend_grid (G : ℝ → ℝ → ℝ) (roundTo : ℝ → ℝ) (ε L ρ : ℝ)
    (hL : 0 ≤ L) (mesh : ∀ v, |v - roundTo v| ≤ ρ)
    (tested : ∀ v r, G (roundTo v) r ≤ ε)
    (reg : ∀ u v r, |G u r - G v r| ≤ L * |u - v|) (v r : ℝ) :
    G v r ≤ ε + L * ρ := by
  linarith [tested v r, (abs_le.mp (reg v (roundTo v) r)).2,
    mul_le_mul_of_nonneg_left (mesh v) hL]

/-!
**Exercise.** Show the factor two in the stability lemma cannot be improved from entrywise information alone.

**Solution.** Take a row with both payoffs initially zero. Perturb the truthful entry down by $`\delta` and the deviation up by $`\delta`. Each change has magnitude $`\delta` and the gain is twice that amount.
-/

theorem sharp_transfer (δ : ℝ) (h : 0 ≤ δ) :
    |(-δ) - 0| ≤ δ ∧ |δ - 0| ≤ δ ∧ δ - (-δ) = 2 * δ := by
  simp [abs_of_nonneg h, two_mul, sub_eq_add_neg]

/-!
# 7. Welfare as a truthful objective

Return to the seller's problem with several participants and many possible outcomes. An outcome might be a matching, a route assignment or a decision about whether to build a public facility. Fix the reports of everyone except one participant. Write $`W(x)` for the reported value of all those others at outcome $`x`. The remaining participant can report an entire valuation function $`b`. An allocation rule $`f` chooses an outcome maximizing $`b(x)+W(x)`. Ties may be resolved arbitrarily provided the chosen outcome really attains the maximum.

Choose a benchmark $`H` independent of $`b`. Charge $`H-W(f(b))`. The benchmark cancels out in comparisons between reports. The sign on $`W` is crucial. A report that hurts the others makes the charge larger.
-/

noncomputable def groves {X : Type} (f : (X → ℝ) → X) (W : X → ℝ)
    (H : ℝ) (b : X → ℝ) : ℝ := H - W (f b)

/-!
**Groves identity.** If $`v` is the true valuation, the utility at any report is true total surplus at the chosen outcome minus the benchmark. Subtracting a difference adds back the others' welfare. The statement does not assume that the report is true, or that the rule is efficient.
-/

theorem utility_identity {X : Type} (f : (X → ℝ) → X) (W : X → ℝ)
    (H : ℝ) (v b : X → ℝ) :
    v (f b) - groves f W H b = v (f b) + W (f b) - H := by
  unfold groves
  ring

/-!
**Implementation theorem.** Under the maximization condition, truthful reporting is weakly dominant for the distinguished participant. Insert a deviating outcome into the maximization inequality at the true valuation. Subtract $`H` on both sides and use the identity twice. Doing this with the other reports fixed arbitrarily explains why the conclusion is a dominant-strategy comparison.
-/

theorem groves_truth {X : Type} (f : (X → ℝ) → X) (W : X → ℝ) (H : ℝ)
    (best : ∀ b x, b x + W x ≤ b (f b) + W (f b)) (v b : X → ℝ) :
    v (f b) - groves f W H b ≤ v (f v) - groves f W H v := by
  rw [utility_identity, utility_identity]
  exact sub_le_sub_right (best v (f b)) H

/-!
## The pivot choice

Suppose an outside alternative $`x_0` maximizes $`W` over the same feasible set. Take $`H=W(x_0)`. This is the externality paid relative to a world where the agent contributes no value. In applications where removing the agent changes feasibility, one must check the comparison outcome and the domain of the benchmark separately.

**Participation lemma.** Charges are nonnegative because $`W(x_0)` dominates the value at every chosen outcome. At truth, utility is at least $`v(x_0)` because $`x_0` is feasible in the welfare maximization. A nonnegative value at the outside option therefore gives nonnegative utility.
-/

theorem pivot {X : Type} (f : (X → ℝ) → X) (W : X → ℝ) (x₀ : X)
    (outside : ∀ x, W x ≤ W x₀)
    (best : ∀ b x, b x + W x ≤ b (f b) + W (f b)) (v : X → ℝ) :
    0 ≤ groves f W (W x₀) v ∧
    v x₀ ≤ v (f v) - groves f W (W x₀) v := by
  constructor
  · exact sub_nonneg.mpr (outside (f v))
  · rw [utility_identity]
    linarith [best v x₀]

/-!
**Exercise.** Consider a facility costing ten with two users who each value construction at seven. For either user the welfare of the others net of construction cost is minus three if built, and zero if omitted. Compute pivot revenue when the efficient decision is taken.

**Solution.** The total net value is four, so construction strictly maximizes surplus. Relative to the outside option, each user imposes an externality of three. Six units of revenue leave four units unfunded. Participation and efficiency together have not guaranteed cost recovery for this rule.
-/

theorem public_good :
    (0 : ℝ) < 7 + 7 - 10 ∧
    (0 : ℝ) - (7 - 10) = 3 ∧ 10 - 2 * (0 - (7 - 10) : ℝ) = 4 := by
  norm_num

/-!
# 8. Approximate welfare and restricted ranges

A combinatorial allocation problem may be expensive to solve exactly. There are two different concessions a designer can make. One is to tolerate a certified additive error in total welfare. The other is to restrict the range of outcomes available in advance, preserving exact maximization within that range. They lead to different incentive guarantees.

## Additive error

**Theorem.** If the welfare oracle comes within $`\eta` of every feasible alternative, every deviation gains at most $`\eta` under the same Groves formula. It suffices to compare against one alternative, the reported outcome after deviation, using the quality guarantee for the truthful run. The deviating run need not itself be near optimal for this comparison.
-/

theorem oracle_gap {X : Type} (f : (X → ℝ) → X) (W : X → ℝ) (H η : ℝ)
    (v b : X → ℝ)
    (good : ∀ x, v x + W x ≤ v (f v) + W (f v) + η) :
    v (f b) - groves f W H b ≤ v (f v) - groves f W H v + η := by
  rw [utility_identity, utility_identity]
  linarith [good (f b)]

/-!
**Exercise.** Why does a multiplicative guarantee alone need a scale parameter before we can infer a uniform additive regret?

**Solution.** If the oracle returns at least a fraction $`r` of every alternative's value, the difference is at most $`(1-r)` times the alternative. To use a uniform upper bound $`B` we need $`r\le1`. The scalar inequality is sharp when the candidate value equals the cap and the oracle returns exactly the guaranteed fraction. Changing the units of welfare changes the regret in those units.
-/

theorem ratio_loss (r x y B : ℝ) (hr : r ≤ 1)
    (hB : x ≤ B) (h : r * x ≤ y) : x - y ≤ (1-r)*B := by
  linarith [mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hr)]

theorem ratio_tight (r B : ℝ) : B - r * B = (1-r)*B := by ring

/-!
## A fixed range

**Range theorem.** Let $`R` be any predicate on outcomes that includes every possible output. It is enough for the rule to maximize welfare over outcomes satisfying $`R`. Given a deviation, its outcome lies in the restricted set by assumption. Apply the restricted guarantee and cancel the benchmark. A range constructed independently of the report makes the membership condition transparent.
-/

theorem fixed_range {X : Type} (f : (X → ℝ) → X) (W : X → ℝ)
    (H : ℝ) (R : X → Prop) (inside : ∀ b, R (f b))
    (best : ∀ b x, R x → b x + W x ≤ b (f b) + W (f b)) (v b : X → ℝ) :
    v (f b) - groves f W H b ≤ v (f v) - groves f W H v := by
  rw [utility_identity, utility_identity]
  exact sub_le_sub_right (best v (f b) (inside b)) H

/-!
# 9. Revenue as a weighted allocation problem

In an ordered market, the upper-price recursion changes revenue by changing a sequence of allocation jumps. Which customers pay for one particular jump? Every type at or above the corresponding threshold. We derive the exact identity first. In an optimization problem it permits a designer to change variables from levels to increments.

Let an index $`j` encode the transition from bid $`j` to bid $`j+1`. Define $`D_j=v_{j+1}(q_{j+1}-q_j)`. A bid $`i` buys precisely the increments with $`j<i`. The next definition uses a natural-number range, so a zero bid purchases no increments.
-/

noncomputable def jump (v q : ℕ → ℝ) (j : ℕ) : ℝ :=
  v (j+1) * (q (j+1) - q j)

/-!
**Decomposition.** The upper price at any bid is the base plus the sum of preceding jumps. Induction from zero adds exactly the last term at a successor. This algebra uses no positivity restrictions.
-/

theorem price_sum (v q : ℕ → ℝ) (base : ℝ) (i : ℕ) :
    upperPrice v q base i = base + ∑ j ∈ range i, jump v q j := by
  induction i with
  | zero => simp [upperPrice]
  | succ i ih =>
    rw [upperPrice, ih, sum_range_succ, add_assoc]
    rfl

/-!
## Threshold weights

**Revenue identity.** Fix a support of bids $`0,\ldots,n-1` with masses $`w_i`. In the revenue above the base charge, each jump is multiplied by the total mass of bids strictly exceeding its index.

**Proof.** Extend the sum of jumps for bid $`i` to the entire common range by inserting a zero wherever $`j\ge i`. This does not change the sum since $`i<n`. After multiplying by $`w_i`, exchange the two finite sums. Now hold $`j` fixed. The jump factors out, leaving precisely the corresponding tail weight. In particular, the algebra sees an atom at the threshold even if a continuous approximation would assign that point measure zero.
-/

theorem tails (v q w : ℕ → ℝ) (base : ℝ) (n : ℕ) :
    ∑ i ∈ range n, w i * (upperPrice v q base i - base) =
      ∑ j ∈ range n, jump v q j *
        ∑ i ∈ range n, (if j < i then w i else 0) := by
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
          jump v q j * (if j < i then w i else 0) := by
      refine sum_congr rfl fun i hi => ?_
      rw [price_sum, add_sub_cancel_left, mul_comm, sum_mul]
      rw [← sum_subset (range_mono (mem_range.mp hi).le)
        (f := fun j => jump v q j * (if j < i then w i else 0)) (by
          intro j _ hj
          simp [show ¬ j < i by simpa using hj])]
      exact sum_congr rfl fun j hj => by simp [mem_range.mp hj]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [mul_sum]

/-!
**Exercise.** How does the sum formula respond when every quantity is shifted by the same constant? Keep the base price fixed.

**Solution.** A uniform increase in service changes no increment. The price sums agree term by term. Feasibility of the extra service and the appropriateness of an unchanged base charge are separate design decisions.
-/

theorem level_shift (v q : ℕ → ℝ) (base c : ℝ) (i : ℕ) :
    upperPrice v (fun j => q j + c) base i = upperPrice v q base i := by
  rw [price_sum, price_sum]
  simp [jump]

/-!
## Research seminar

A finite audit that samples both types and reports still needs a second approximation argument in the report variable. How would discontinuities at ties affect that argument? Which discontinuities disappear if one works with truthful utility instead of the allocation? Separate an analytical regularity certificate from an empirical maximum over a dataset.

Read [Certifying Strategyproof Auction Networks](https://arxiv.org/abs/2006.08742) for the verification problem in learned auctions. Compare the role of optimization over misreports with the ordered-grid theorem. For an alternative route to payments in randomized settings see [Truthful Mechanisms with Implicit Payment Computation](https://arxiv.org/abs/1004.3630). The finite arguments above impose no computational model on the allocation oracle.
-/

end MechanismDesign
