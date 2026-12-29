import Mathlib.Algebra.Order.Archimedean.Real.Basic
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

What does it cost to induce an honest report? We move from a two-row menu to an ordered market, and then to a multidimensional example where checking pairs misses a profitable cycle. We recover prices from closed walks, compute the smallest possible tolerance and ask what a numerical audit certifies away from its test points.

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
# 10. Payments from closed walks

The triangle exercise left a practical question. Given a table with hundreds of rows, can the designer repair it by changing only the prices? Adding incentive inequalities around a closed walk gives a necessary condition. To recover a price system we will go in the other direction and build prices from the very same walks.

Imagine an auditor starting at one report and recording a succession of deviations. At each step a different type may be doing the deviating. The path is a chain of comparisons in a single menu. It need not describe a sequence of bids submitted by one person.

## Counting the gains

Let $`V(i,j)` denote the value type $`i` assigns to the outcome announced for $`j`. Define the gross gain on the directed edge $`i` to $`j` as $`V(i,j)-V(i,i)`. A walk records its two endpoints, its length and the sum of its gross gains. The empty walk has zero length and zero gain. A step appends an edge, thereby adding its gain to the previous sum.
-/

noncomputable def edge {I : Type} (V : I → I → ℝ) (i j : I) : ℝ :=
  V i j - V i i

inductive Walk {I : Type} (V : I → I → ℝ) :
    I → I → ℕ → ℝ → Prop where
  | stay (i : I) : Walk V i i 0 0
  | step {i j : I} {n : ℕ} {g : ℝ} (w : Walk V i j n g) (k : I) :
      Walk V i k (n + 1) (g + edge V j k)

/-!
An audit at tolerance $`\varepsilon` requires that a deviation earn at most $`\varepsilon` after prices. The corresponding cycle test requires a total gross gain of at most $`n\varepsilon` on every closed walk of length $`n`. It allows repeated reports. A one-step return to the same report is included.
-/

def Audit {I : Type} (V : I → I → ℝ) (ε : ℝ) (p : I → ℝ) : Prop :=
  ∀ i j, V i j - p j ≤ V i i - p i + ε

def CycleBound {I : Type} (V : I → I → ℝ) (ε : ℝ) : Prop :=
  ∀ i n g, Walk V i i n g → g ≤ n * ε

/-!
**Telescoping lemma.** Under an audit, every path from $`i` to $`j` with length $`n` and gain $`g` satisfies
$$`g-n\varepsilon\le p(j)-p(i).`

**Proof.** At length zero both sides vanish. Suppose the last edge goes from $`j` to $`k`. Its adjusted gain is bounded above by $`p(k)-p(j)`. Add that inequality to the induction hypothesis. The two appearances of the intermediate price cancel. For a closed chain the remaining difference is zero, giving the cycle test.
-/

theorem walk_bound {I : Type} {V : I → I → ℝ} {ε : ℝ} {p : I → ℝ}
    (h : Audit V ε p) {i j : I} {n : ℕ} {g : ℝ} (w : Walk V i j n g) :
    g - (n : ℝ) * ε ≤ p j - p i := by
  induction w with
  | stay => simp
  | @step j n g w k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    unfold edge
    linarith [h j k]

theorem audit_cycles {I : Type} {V : I → I → ℝ} {ε : ℝ} {p : I → ℝ}
    (h : Audit V ε p) : CycleBound V ε := by
  intro i n g w
  linarith [walk_bound h w]

/-!
## A potential without a longest path

Choose an anchor $`o`. Consider the set of all adjusted gains from $`o` to $`j`. A single direct deviation places at least one element in this set, even if the two endpoints coincide. For a bound, close any path by appending the edge back to $`o`. The cycle test says that the adjusted gain before the return was at most $`\varepsilon-\operatorname{edge}(j,o)`.

This is the reason we can use a real supremum. The cap depends on the destination, but it holds simultaneously for all path lengths. Completeness of the report graph is doing real work. For a restricted deviation graph the return edge might be unavailable.
-/

def credits {I : Type} (V : I → I → ℝ) (ε : ℝ) (o j : I) : Set ℝ :=
  {x | ∃ n g, Walk V o j n g ∧ x = g - (n : ℝ) * ε}

theorem direct_credit {I : Type} (V : I → I → ℝ) (ε : ℝ) (o j : I) :
    edge V o j - ε ∈ credits V ε o j := by
  exact ⟨1, 0 + edge V o j, (Walk.stay o).step j, by simp⟩

theorem credit_bound {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o j : I) : BddAbove (credits V ε o j) := by
  refine ⟨ε - edge V j o, ?_⟩
  rintro x ⟨n, g, w, rfl⟩
  have close := h o _ _ (w.step o)
  rw [Nat.cast_add, Nat.cast_one] at close
  linarith

noncomputable def priceFrom {I : Type} (V : I → I → ℝ) (ε : ℝ) (o j : I) : ℝ :=
  sSup (credits V ε o j)

/-!
**Construction theorem.** If the cycle test passes, $`p(j)=\sup C(o,j)` passes the audit, where $`C(o,j)` is the credit set.

**Proof.** Fix an edge from $`i` to $`j`. Each credit $`x` at $`i` extends to a credit $`x+\operatorname{edge}(i,j)-\varepsilon` at $`j`. The latter is at most $`p(j)`. Rearrangement gives one upper bound on every credit at $`i`, so the same bound holds for their supremum. This is the required incentive constraint. The proof works even if no path attains the supremum.
-/

theorem append_credit {I : Type} {V : I → I → ℝ} {ε x : ℝ}
    {o i : I} (h : x ∈ credits V ε o i) (j : I) :
    x + edge V i j - ε ∈ credits V ε o j := by
  obtain ⟨n, g, w, rfl⟩ := h
  refine ⟨n+1, g + edge V i j, w.step j, ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  ring

theorem price_audit {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o : I) : Audit V ε (priceFrom V ε o) := by
  intro i j
  have bound : priceFrom V ε o i ≤ priceFrom V ε o j - edge V i j + ε := by
    apply csSup_le ⟨_, direct_credit V ε o i⟩
    intro x hx
    have e : x + edge V i j - ε ≤ priceFrom V ε o j :=
      le_csSup (credit_bound h o j) (append_credit hx j)
    linarith
  unfold edge at bound
  linarith

/-!
**Characterization.** On any inhabited domain, a payment system exists at tolerance $`\varepsilon` exactly when the cycle bound holds. For zero tolerance this gives the precise converse to the closed-walk obstruction. The proof chooses one anchor and applies the construction. In the other direction it sums along walks. At zero the audit definition reduces to the implementation inequalities of Chapter 5.
-/

theorem audit_iff_cycles {I : Type} [Nonempty I] (V : I → I → ℝ) (ε : ℝ) :
    (∃ p, Audit V ε p) ↔ CycleBound V ε := by
  constructor
  · rintro ⟨p, hp⟩
    exact audit_cycles hp
  · intro h
    obtain ⟨o⟩ := ‹Nonempty I›
    exact ⟨_, price_audit h o⟩

theorem implement_iff_cycles {I : Type} [Nonempty I] (V : I → I → ℝ) :
    (∃ p, Implements V p) ↔ CycleBound V 0 := by
  simpa [Audit, Implements] using audit_iff_cycles V 0

/-!
## What fixes the price level?

**Exercise.** Normalize by $`p(o)=0`. Does our formula produce the lowest possible price at each destination, or only a feasible choice?

**Solution.** Every path returning to the anchor has nonpositive credit and the empty path earns zero. The supremum at the anchor is therefore zero. For any other audited price vector, the telescoping lemma bounds every credit by the price difference from the anchor. Taking the supremum proves simultaneous minimality. Adding a constant to all prices leaves each inequality unchanged, so a level convention is necessary for this comparison.
-/

theorem price_anchor {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o : I) : priceFrom V ε o o = 0 := by
  apply le_antisymm
  · apply csSup_le ⟨_, direct_credit V ε o o⟩
    rintro x ⟨n,g,w,rfl⟩
    exact sub_nonpos.mpr (h o n g w)
  · exact le_csSup (credit_bound h o o) ⟨0, 0, Walk.stay o, by simp⟩

theorem price_minimal {I : Type} {V : I → I → ℝ} {ε : ℝ} {p : I → ℝ}
    (h : Audit V ε p) (o j : I) : priceFrom V ε o j ≤ p j - p o := by
  apply csSup_le ⟨_, direct_credit V ε o j⟩
  rintro x ⟨n,g,w,rfl⟩
  exact walk_bound h w

theorem rebase {I : Type} {V : I → I → ℝ} {ε : ℝ} {p : I → ℝ}
    (h : Audit V ε p) (c : ℝ) : Audit V ε (fun i => p i + c) := by
  intro i j
  linarith [h i j]

/-!
# 11. An interval of permissible prices

Two designers agree on an allocation table and on the tolerance. They also agree to charge zero at one reference report. Can they disagree on another price? Path inequalities give both an upper and a lower estimate, since each comparison can be read from the other end by using the return paths. We will see that both estimates are attained, even simultaneously across all destinations.

## Reversing the anchor

Write $`D(i,j)` for the supremum of the adjusted gains from $`i` to $`j` at the chosen tolerance. Since the direct edge is a path,
$$`\operatorname{edge}(i,j)-\varepsilon \le D(i,j).`

**Three-point inequality.** If the cycle bound holds, then
$$`D(i,j)+D(j,k)\le D(i,k).`

**Proof.** Use the feasible prices obtained with anchor $`i`. Starting a new comparison at $`j` makes the price difference to $`k` at least $`D(j,k)` by minimality. This argument needs no maximizing paths. It also explains why the direction of the inequality differs from the one for shortest paths.
-/

theorem direct_lower {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (i j : I) :
    edge V i j - ε ≤ priceFrom V ε i j :=
  le_csSup (credit_bound h i j) (direct_credit V ε i j)

theorem path_triangle {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (i j k : I) :
    priceFrom V ε i j + priceFrom V ε j k ≤ priceFrom V ε i k := by
  linarith [price_minimal (price_audit h i) j k]

/-!
**Upper menu.** The vector $`u(j)=-D(j,o)` passes the audit and is normalized at $`o`.

**Proof.** Combine the direct lower bound with the three-point inequality ending at the reference report. The difference $`u(j)-u(i)` equals $`D(i,o)-D(j,o)`, which dominates the adjusted gain. At the reference report we use $`D(o,o)=0`.
-/

noncomputable def upperMenu {I : Type} (V : I → I → ℝ) (ε : ℝ) (o j : I) : ℝ :=
  -priceFrom V ε j o

theorem upper_audit {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o : I) : Audit V ε (upperMenu V ε o) := by
  intro i j
  have e := direct_lower h i j
  unfold edge at e
  unfold upperMenu
  linarith [path_triangle h i j o]

theorem upper_anchor {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o : I) : upperMenu V ε o o = 0 := by
  simp [upperMenu, price_anchor h]

/-!
**Price interval.** Every audited menu has
$$`D(o,j)\le p(j)-p(o)\le -D(j,o).`
The first inequality was proved in Chapter 10. For the second, exchange the roles of the anchor and the destination, then negate. The two menus just constructed attain the respective endpoints.

Different reports remain coupled. Choosing an arbitrary point in each coordinate interval can violate a cross-report incentive constraint. For a single specified coordinate, however, any interior value can be reached. Work with one convex combination of the two menus for all reports. Each incentive constraint is affine in the payments, so multiplying two valid constraints by nonnegative weights that sum to one preserves it.
-/

theorem price_interval {I : Type} {V : I → I → ℝ} {ε : ℝ} {p : I → ℝ}
    (h : Audit V ε p) (o j : I) :
    priceFrom V ε o j ≤ p j - p o ∧ p j - p o ≤ upperMenu V ε o j := by
  refine ⟨price_minimal h o j, ?_⟩
  unfold upperMenu
  linarith [price_minimal h j o]

noncomputable def blend {I : Type} (p q : I → ℝ) (t : ℝ) (j : I) : ℝ :=
  (1 - t) * p j + t * q j

theorem blend_audit {I : Type} {V : I → I → ℝ} {ε t : ℝ} {p q : I → ℝ}
    (hp : Audit V ε p) (hq : Audit V ε q) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Audit V ε (blend p q t) := by
  intro i j
  unfold blend
  linarith [mul_le_mul_of_nonneg_left (hp i j) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hq i j) ht]

/-!
## From bounds to an identified set

**Exercise.** Construct a normalized menu charging $`x` at $`j` whenever $`x` lies in the price interval. Treat a zero-width interval separately.

**Solution.** Denote the endpoints by $`a,b`. If $`a=b`, the lower menu suffices. Otherwise $`a\le x\le b` implies $`a<b`. Assign weight $`(x-a)/(b-a)` to the upper menu. This weight lies between zero and one. At the anchor both terms vanish, and at the chosen report the result is $`a+(x-a)=x`.
-/

theorem attainable_price {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o j : I) (x : ℝ) :
    (∃ p, Audit V ε p ∧ p o = 0 ∧ p j = x) ↔
      priceFrom V ε o j ≤ x ∧ x ≤ upperMenu V ε o j := by
  constructor
  · rintro ⟨p, hp, ho, hj⟩
    simpa [ho, hj] using price_interval hp o j
  · rintro ⟨hx, hy⟩
    rcases hx.eq_or_lt with eq | lt
    · exact ⟨_, price_audit h o, price_anchor h o, eq⟩
    let a := priceFrom V ε o j
    let b := upperMenu V ε o j
    have pos : 0 < b - a := sub_pos.mpr (lt.trans_le hy)
    let t := (x - a) / (b - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) pos.le
    have hu : t ≤ 1 := (div_le_one pos).mpr (by change x - a ≤ b - a; unfold b; linarith)
    refine ⟨_, blend_audit (price_audit h o) (upper_audit h o) ht hu, ?_, ?_⟩
    · simp [blend, price_anchor h, upper_anchor h]
    · change (1 - t) * a + t * b = x
      have ht' : t * (b - a) = x - a := div_mul_cancel₀ _ pos.ne'
      linarith

/-!
**Uniqueness test.** There is exactly one normalized menu if and only if every return comparison closes tightly, $`D(o,j)+D(j,o)=0`. For necessity, apply uniqueness to the lower and upper menus. For sufficiency, the endpoints coincide and squeeze each payment. Function extensionality then gives equality of menus. With a free anchor the same argument identifies all differences.
-/

theorem unique_normalized {I : Type} {V : I → I → ℝ} {ε : ℝ}
    (h : CycleBound V ε) (o : I) :
    (∃! p, Audit V ε p ∧ p o = 0) ↔
      ∀ j, priceFrom V ε o j + priceFrom V ε j o = 0 := by
  constructor
  · rintro ⟨p, _, unique⟩ j
    have e := (unique _ ⟨price_audit h o, price_anchor h o⟩).trans
      (unique _ ⟨upper_audit h o, upper_anchor h o⟩).symm
    have eq := congrFun e j
    unfold upperMenu at eq
    linarith
  · intro he
    refine ⟨_, ⟨price_audit h o, price_anchor h o⟩, ?_⟩
    rintro p ⟨hp,ho⟩
    funext j
    obtain ⟨lo,hi⟩ := price_interval hp o j
    unfold upperMenu at hi
    linarith [he j]

/-!
## The danger of selecting endpoints independently

Take three reports, zero valuations and tolerance one. Normalize the price of report zero. Paying the same amount $`s` at the two other reports is feasible for $`-1\le s\le 1`. Every price difference then has magnitude at most one.

In particular, the first coordinate can be one and the second can be minus one, each in its own feasible menu. But combining these two choices in one menu makes the deviation from the first report to the second worth two. The two coordinate projections have discarded essential information.
-/

noncomputable def paired (s : ℝ) (i : Fin 3) : ℝ := if i = 0 then 0 else s

theorem paired_audit (s : ℝ) (hl : -1 ≤ s) (hu : s ≤ 1) :
    Audit (fun _ _ : Fin 3 => 0) 1 (paired s) ∧ paired s 0 = 0 := by
  constructor
  · intro i j
    unfold paired
    split_ifs <;> linarith
  · simp [paired]

theorem incompatible_prices :
    (∃ p, Audit (fun _ _ : Fin 3 => 0) 1 p ∧ p 0 = 0 ∧ p 1 = 1) ∧
    (∃ q, Audit (fun _ _ : Fin 3 => 0) 1 q ∧ q 0 = 0 ∧ q 2 = -1) ∧
    ¬ ∃ r, Audit (fun _ _ : Fin 3 => 0) 1 r ∧ r 1 = 1 ∧ r 2 = -1 := by
  obtain ⟨hp,hp0⟩ := paired_audit 1 (by norm_num) le_rfl
  obtain ⟨hq,hq0⟩ := paired_audit (-1) le_rfl (by norm_num)
  refine ⟨⟨_,hp,hp0,by norm_num [paired]⟩, ⟨_,hq,hq0,by norm_num [paired]⟩, ?_⟩
  rintro ⟨r,hr,hr1,hr2⟩
  have e := hr 1 2
  rw [hr1,hr2] at e
  norm_num at e

/-!
# 12. The smallest tolerable deviation

An auditor can change the tolerance as well as the prices. If the allocation cannot be implemented exactly, what is the smallest uniform improvement a designer has to allow? A long cycle with large total gain may be less informative than a short one. One unit of slack is available at each step of the audit.

## Cycle means

For a positive-length closed walk divide its gain by its length. Let $`M` collect all such averages. A single edge from any report to itself contributes zero. In particular the set is nonempty whenever the report space is inhabited.

Suppose that some menu passes an audit with a finite real tolerance $`B`. This is an assumption on the problem, needed for unbounded tables. One sufficient condition is a common upper bound $`B` on the one-step gross gains. In that case the zero menu works.
-/

def means {I : Type} (V : I → I → ℝ) : Set ℝ :=
  {x | ∃ i n g, Walk V i i n g ∧ 0 < n ∧ x = g / (n : ℝ)}

theorem mean_zero {I : Type} [Nonempty I] (V : I → I → ℝ) :
    0 ∈ means V := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨i, 1, 0 + edge V i i, (Walk.stay i).step i, by decide, by simp [edge]⟩

theorem zero_audit {I : Type} {V : I → I → ℝ} {B : ℝ}
    (h : ∀ i j, edge V i j ≤ B) : Audit V B (fun _ => 0) := by
  intro i j
  have e := h i j
  unfold edge at e
  linarith

/-!
**Lower certificate.** Every passing tolerance bounds $`M` above. Indeed the telescoping lemma bounds the total gross gain by the length times the tolerance. Divide by the strictly positive length. In particular, exhibiting one cycle with a high mean rules out every smaller tolerance, independently of how the designer sets prices.
-/

theorem mean_upper {I : Type} {V : I → I → ℝ} {B : ℝ} {p : I → ℝ}
    (h : Audit V B p) {x : ℝ} (hx : x ∈ means V) : x ≤ B := by
  obtain ⟨i,n,g,w,hn,rfl⟩ := hx
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm]
  exact audit_cycles h i n g w

noncomputable def tolerance {I : Type} (V : I → I → ℝ) : ℝ := sSup (means V)

theorem least_tolerance {I : Type} [Nonempty I] {V : I → I → ℝ}
    {B : ℝ} {p : I → ℝ} (h : Audit V B p) : tolerance V ≤ B := by
  exact csSup_le ⟨_, mean_zero V⟩ (fun _ hx => mean_upper h hx)

/-!
## Attainment without an extremal cycle

**Minimax theorem.** On a nonempty report space, given one feasible tolerance, the least feasible tolerance is $`\sup M`. A menu attaining it is the path potential at that tolerance, with any anchor.

**Proof.** The given audit bounds the set of means above. Every positive-length closed walk has mean at most its supremum. Multiplying by its length gives the cycle bound. At length zero the original certificate gives the same bound, since both tolerances are multiplied by zero. The path construction now produces a passing menu. Conversely every feasible tolerance is an upper bound by the lower certificate.

The logic is worth distinguishing from numerical bisection. Finding menus for a sequence of decreasing tolerances need not give a convergent sequence of prices. We construct prices directly at the limiting value.
-/

theorem tolerance_cycles {I : Type} {V : I → I → ℝ} {B : ℝ} {p : I → ℝ}
    (h : Audit V B p) : CycleBound V (tolerance V) := by
  intro i n g w
  rcases Nat.eq_zero_or_pos n with e | pos
  · simpa [e] using audit_cycles h i n g w
  · have bd : BddAbove (means V) := ⟨B, fun _ hx => mean_upper h hx⟩
    have u : g / (n : ℝ) ≤ tolerance V :=
      le_csSup bd ⟨i, n, g, w, pos, rfl⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast pos
    rw [mul_comm]
    exact (div_le_iff₀ hn).mp u

theorem tolerance_attained {I : Type} {V : I → I → ℝ} {B : ℝ} {p : I → ℝ}
    (h : Audit V B p) (o : I) :
    Audit V (tolerance V) (priceFrom V (tolerance V) o) :=
  price_audit (tolerance_cycles h) o

theorem tolerance_iff {I : Type} [Nonempty I] {V : I → I → ℝ}
    {B : ℝ} {p : I → ℝ} (h : Audit V B p) (ε : ℝ) :
    (∃ q, Audit V ε q) ↔ tolerance V ≤ ε := by
  constructor
  · rintro ⟨q, hq⟩
    exact least_tolerance hq
  · intro he
    obtain ⟨o⟩ := ‹Nonempty I›
    refine ⟨priceFrom V (tolerance V) o, ?_⟩
    intro i j
    linarith [tolerance_attained h o i j]

/-!
## A complete numerical audit

**Exercise.** For the triangle of Chapter 5 find a least-tolerance menu, compute the total gain under clockwise reassignment and determine whether the normalized optimal prices are unique.

**Solution.** The original total is three and the clockwise total is six. The three deviations together gain three. Price changes sum to zero, so allowing less than one per deviation is impossible. Zero prices pass at one since the largest value in any row is two and the truthful value is one. The three clockwise comparisons at tolerance one require $`p(0)\le p(1)\le p(2)\le p(0)`. Thus every price equals the reference price. This conclusion uses the saturation of all three comparisons, which would be lost at a larger tolerance.
-/

theorem triangle_totals :
    triangle 0 0 + triangle 1 1 + triangle 2 2 = 3 ∧
    triangle 0 1 + triangle 1 2 + triangle 2 0 = 6 := by
  norm_num [triangle, Fin.ext_iff, Fin.val_add]

theorem triangle_zero_prices : Audit triangle 1 (fun _ => 0) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triangle, Fin.ext_iff, Fin.val_add]

theorem triangle_lower {ε : ℝ} {p : Fin 3 → ℝ}
    (h : Audit triangle ε p) : 1 ≤ ε := by
  obtain ⟨a,b⟩ := triangle_totals
  linarith [h 0 1, h 1 2, h 2 0]

theorem triangle_value : tolerance triangle = 1 :=
  le_antisymm (least_tolerance triangle_zero_prices)
    (triangle_lower (tolerance_attained triangle_zero_prices 0))

theorem triangle_prices {p : Fin 3 → ℝ}
    (h : Audit triangle 1 p) : ∀ i, p i = p 0 := by
  have a := h 0 1
  have b := h 1 2
  have c := h 2 0
  norm_num [triangle, Fin.ext_iff, Fin.val_add] at a b c
  intro i
  fin_cases i <;> norm_num <;> linarith

/-!
# 13. What a finite test can miss

A laboratory ran a grid search over valuations and reports. Its largest recorded improvement was small. Before taking that number as a certificate, ask two questions. Which function was sampled? Which of its two arguments can be perturbed continuously?

## An exact test on an ordered market

First suppose the rows themselves are the market, indexed by natural numbers. Write the value table as $`V(i,j)=v_i q_j`. Under the two monotonicity hypotheses of Chapter 2, zero-tolerance auditing is equivalent to checking the adjacent price windows.

**Proof.** Necessity follows by taking both directed comparisons for each pair of neighbors and applying the two-row calculation. For sufficiency, chain the windows in the order of the indices. The result in Chapter 2 compares the truthful report with every report. This is an exact incentive test on the given rows. It does not extend a menu beyond the listed types.
-/

theorem local_iff {v q p : ℕ → ℝ} (hv : Monotone v) (hq : Monotone q) :
    Implements (fun i j => v i * q j) p ↔ ∀ i, Window v q p i (i+1) := by
  constructor
  · intro h i
    exact (menu (v i) (v (i+1)) (q i) (q (i+1)) (p i) (p (i+1))).mp
      ⟨h i (i+1), h (i+1) i⟩
  · intro h i j
    exact grid_truthful hv hq h i j

/-!
## A test on two meshes

Suppose instead that we sample a gain function $`G(v,r)`. Let $`a(v)` and $`b(r)` be the sampled points used to represent the true value and the alternative report. Each representative must be within the corresponding mesh radius. Assume that changing only the first argument changes gain by at most $`L_v` times the distance, and similarly for the second argument with constant $`L_r`.

**Certificate.** If the sampled values are at most $`\varepsilon`, then
$$`G(v,r)\le\varepsilon+L_r\rho_r+L_v\rho_v.`

**Proof.** Keep the type fixed at its representative and first release the report. Apply the one-variable estimate of Chapter 6 with the arguments reversed. This gives a uniform bound over reports at every sampled type. A second application releases the type. Separate constants let an auditor refine only the mesh responsible for the larger error.
-/

theorem two_mesh (G : ℝ → ℝ → ℝ) (a b : ℝ → ℝ) (ε L K ρ σ : ℝ)
    (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ma : ∀ v, |v - a v| ≤ ρ) (mb : ∀ r, |r - b r| ≤ σ)
    (tested : ∀ v r, G (a v) (b r) ≤ ε)
    (first : ∀ u v r, |G u r - G v r| ≤ L * |u - v|)
    (second : ∀ u r s, |G u r - G u s| ≤ K * |r - s|) (v r : ℝ) :
    G v r ≤ ε + K * σ + L * ρ := by
  apply extend_grid G a (ε + K * σ) L ρ hL ma _ first v r
  intro u t
  exact extend_grid (fun x y => G (a y) x) b ε K σ hK mb
    (fun x y => tested y x) (fun x y z => second (a z) x y) t u

/-!
## The laboratory version

The preceding result uses global covering maps on the whole real line. For a finite grid the covered domains must be specified. Let $`X,Y` be the sets of admissible values and reports, and let $`A,B` be finite samples. Require every admissible point to have a nearby representative in its own sample. Assume regularity for comparisons to those samples only.

**Proof.** For a proposed pair choose two witnesses to coverage. Bound the gain change from replacing the true value by the first witness. At the sampled value, bound the change from replacing the report by its witness. Add the two bounds to the tested inequality for the sampled pair. The assumptions never ask for a sample point near an inadmissible input.
-/

theorem finite_mesh (G : ℝ → ℝ → ℝ) (X Y : Set ℝ) (A B : Finset ℝ)
    (ε L K ρ σ : ℝ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (ma : ∀ v ∈ X, ∃ a ∈ A, |v - a| ≤ ρ)
    (mb : ∀ r ∈ Y, ∃ b ∈ B, |r - b| ≤ σ)
    (tested : ∀ a ∈ A, ∀ b ∈ B, G a b ≤ ε)
    (first : ∀ v ∈ X, ∀ a ∈ A, ∀ r ∈ Y, |G v r - G a r| ≤ L * |v-a|)
    (second : ∀ a ∈ A, ∀ r ∈ Y, ∀ b ∈ B, |G a r - G a b| ≤ K * |r-b|)
    (v : ℝ) (hv : v ∈ X) (r : ℝ) (hr : r ∈ Y) :
    G v r ≤ ε + K * σ + L * ρ := by
  obtain ⟨a,ha,da⟩ := ma v hv
  obtain ⟨b,hb,db⟩ := mb r hr
  linarith [tested a ha b hb, (abs_le.mp (first v hv a ha r hr)).2,
    (abs_le.mp (second a ha r hr b hb)).2,
    mul_le_mul_of_nonneg_left da hL, mul_le_mul_of_nonneg_left db hK]

/-!
## The tie at a cutoff

**Exercise.** A single-slot allocation changes from zero to one at the cutoff. Does taking truthful utility remove the jump? Can one certify the allocation itself by a global Lipschitz bound?

**Solution.** Under truthful bidding the price of a win is the cutoff. Consequently the utility is the positive part of the distance above it. This is nonnegative and has Lipschitz constant one. Split at the cutoff in both arguments to check the inequality. By contrast, for any proposed nonnegative constant $`L` take reports $`c` and $`c-1/(L+1)`. The allocation difference is one, whereas the proposed upper bound is $`L/(L+1)<1`.

At a fixed true value one unit above the cutoff the payoff as a function of the *report* has exactly the same jump as the allocation. The continuity proved on the truthful diagonal therefore gives no regularity certificate in the report coordinate. In this example the exact threshold argument remains available.
-/

theorem threshold_utility (c v : ℝ) :
    payoff v (win c v) (charge c v) = max 0 (v - c) := by
  by_cases h : c ≤ v
  · simp [payoff, win, charge, h]
  · simp [payoff, win, charge, h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

theorem threshold_participation (c v : ℝ) :
    0 ≤ payoff v (win c v) (charge c v) := by
  rw [threshold_utility]
  exact le_max_left _ _

theorem truthful_regular (c v u : ℝ) :
    |payoff v (win c v) (charge c v) - payoff u (win c u) (charge c u)| ≤
      |v-u| := by
  rw [threshold_utility, threshold_utility]
  have l := le_abs_self (v-u)
  have r := neg_le_abs (v-u)
  rw [abs_le, max_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem cutoff_jump (c L : ℝ) (hL : 0 ≤ L) :
    ∃ r, L * |c-r| < |win c c - win c r| := by
  have pos : 0 < L + 1 := by linarith
  have step : 0 < 1 / (L + 1) := one_div_pos.mpr pos
  refine ⟨c - 1 / (L + 1), ?_⟩
  have h : ¬ c ≤ c - 1 / (L + 1) := by linarith
  rw [sub_sub_cancel, abs_of_pos step]
  simp only [win, ite_eq_left le_rfl, ite_eq_right h, sub_zero, abs_one]
  rw [← mul_div_assoc, mul_one, div_lt_one pos]
  linarith

theorem fixed_value_payoff (c r : ℝ) :
    payoff (c+1) (win c r) (charge c r) = win c r := by
  by_cases h : c ≤ r <;> simp [payoff, win, charge, h]

theorem report_jump (c L : ℝ) (hL : 0 ≤ L) :
    ∃ r, L * |c-r| <
      |payoff (c+1) (win c c) (charge c c) -
       payoff (c+1) (win c r) (charge c r)| := by
  simpa only [fixed_value_payoff] using cutoff_jump c L hL

/-!
## Research seminar

The two-mesh theorem assumes uniform regularity in the report variable. Could an auditor instead partition the report space into regions of constant allocation and test both sides of every boundary? What information about the payment rule would that require? Separate an analytical regularity certificate from an empirical maximum over a dataset.

Read [Certifying Strategyproof Auction Networks](https://arxiv.org/abs/2006.08742) for the verification problem in learned auctions. Compare the role of optimization over misreports with the ordered-grid theorem. For an alternative route to payments in randomized settings see [Truthful Mechanisms with Implicit Payment Computation](https://arxiv.org/abs/1004.3630). The finite arguments above impose no computational model on the allocation oracle.
-/

end MechanismDesign
