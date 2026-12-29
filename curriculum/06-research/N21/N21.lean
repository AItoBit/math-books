import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

noncomputable section
namespace OptimalTransport

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-!
# Optimal Transport

**From couplings to certified distances**

What would convince a skeptical reader that a proposed shipment really is optimal? We start with its margins, construct a competitor and then search for prices that certify the answer. The same tools let us assess an approximate solution and assemble two shipments into a journey.

## A route through the proofs

The catalogue preparation is N17, P3, G8. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. Margins before motion

## A question that survives the change of labels

A carrier receives a list of loads at depots and a list of orders at shops. The two lists can have different lengths. A route price applies to a unit of goods and the goods are divisible. The carrier can mix consignments at the receiving end. Which data would an auditor need in order to approve a bill?

Start with finite sets $`X` and $`Y`. A law on $`X` is a function $`a:X\to\mathbb R` with $`a_i\geq 0` and $`\sum_i a_i=1`. We interpret mass as a fraction of the whole shipment. Given a second law $`b` on $`Y`, a plan from $`a` to $`b` is a real table with the following three properties.

$$`p_{ij}\geq 0,\qquad \sum_j p_{ij}=a_i,\qquad \sum_i p_{ij}=b_j.`

Write $`\Pi(a,b)` for the set of such tables. The formal definition of a plan makes sense even before imposing the normalization of the two margins. This choice lets us isolate exactly where probability enters the theory. In the Lean text, $`p` is a function of two arguments. A proof called hp of its feasibility contains the three pieces of evidence in the order displayed.
-/

def Law (a : X → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

def Plan (a : X → ℝ) (b : Y → ℝ) (p : X → Y → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, ∑ j, p i j = a i) ∧
    (∀ j, ∑ i, p i j = b j)

variable {a : X → ℝ} {b : Y → ℝ} {d : Z → ℝ}
variable {c e p r : X → Y → ℝ} {q : Y → Z → ℝ}

/-!
## The first obstruction

**Proposition.** The existence of a plan forces equality of the total masses, even without any conditions on the margins.

**Proof.** Replace every source mass by its row sum. The resulting double sum counts each table entry once. Exchanging the two summations and collecting columns gives the total demand. Finiteness allows this exchange without any summability test.
-/

theorem mass_balance (hp : Plan a b p) :
    ∑ i, a i = ∑ j, b j := by
  calc
    _ = ∑ i, ∑ j, p i j := sum_congr rfl fun i _ => (hp.2.1 i).symm
    _ = ∑ j, ∑ i, p i j := sum_comm
    _ = _ := sum_congr rfl fun j _ => hp.2.2 j

/-!
**Construction.** For laws, the product table $`p_{ij}=a_i b_j` is feasible.

**Proof.** Every product is nonnegative. Summing over destinations factors out $`a_i` and leaves a sum of one. Summing over sources factors out $`b_j` and again leaves one. The construction never tests an entry for positivity. This detail matters when a site is retained in the model despite having no activity on a particular day.
-/

theorem independent_plan (ha : Law a) (hb : Law b) :
    Plan a b (fun i j => a i * b j) := by
  refine ⟨fun i j => mul_nonneg (ha.1 i) (hb.1 j), ?_, ?_⟩
  · intro i
    rw [← mul_sum, hb.2, mul_one]
  · intro j
    rw [← sum_mul, ha.2, one_mul]

/-!
The product construction is an independence model. It distributes each load using the same proportions. A plan can encode dependence, including a rule that specifies a unique destination for each active source. We will allow both possibilities when comparing bills.

## Bounds with no prices

**Proposition.** Each entry is bounded above by its row mass and by its column mass.

**Proof.** In a fixed row the difference between the sum and a selected entry is a sum of nonnegative terms. Replacing the sum by its prescribed value gives $`p_{ij}\leq a_i`. Summing in the other direction gives $`p_{ij}\leq b_j`.
-/

theorem row_bound (hp : Plan a b p) (i : X) (j : Y) :
    p i j ≤ a i := by
  rw [← hp.2.1 i]
  exact single_le_sum (f := p i) (fun k _ => hp.1 i k) (mem_univ j)

theorem column_bound (hp : Plan a b p) (i : X) (j : Y) :
    p i j ≤ b j := by
  rw [← hp.2.2 j]
  exact single_le_sum (f := fun k => p k j) (fun k _ => hp.1 k j) (mem_univ i)

/-!
**Exercise.** A destination has zero demand. Can it serve as a positive transit channel inside a plan? Prove the answer without using that total mass is one.

**Solution.** Its column bound is zero. Nonnegativity supplies the opposite bound, hence every entry in that column vanishes. Introducing a transit channel requires an enlarged model with an intermediate margin. We will construct that model explicitly.
-/

theorem zero_column (hp : Plan a b p) (i : X) (j : Y) (h : b j = 0) :
    p i j = 0 :=
  le_antisymm ((column_bound hp i j).trans_eq h) (hp.1 i j)

/-!
## Two operations on tables

**Lemma.** Transposition reverses any plan. When the source and destination are the same law, retaining all the mass at its original site gives a feasible plan.

**Proof.** The rows of the transpose are the original columns. The columns of the transpose are the original rows. Each entry retains its sign. For the second assertion define $`p_{ij}=a_i` when $`i=j` and zero elsewhere. The only possibly nonzero entry in row $`i` is $`a_i`. The only possibly nonzero entry in column $`j` is $`a_j`. These entries are nonnegative.
-/

theorem reverse_plan (hp : Plan a b p) :
    Plan b a (fun j i => p i j) :=
  ⟨fun j i => hp.1 i j, hp.2.2, hp.2.1⟩

theorem diagonal_plan [DecidableEq X] (ha : Law a) :
    Plan a a (fun i j => if i = j then a i else 0) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · change 0 ≤ if i = j then a i else 0
    split
    · exact ha.1 i
    · exact le_rfl
  · intro i
    simp
  · intro j
    simp

/-!
The diagonal construction depends on identifying the two index sets. Transposition needs no such identification. Lean exposes the difference by asking for an equality test on $`X` in the diagonal formula. That requirement concerns evaluation of the conditional expression. It places no geometric structure on the sites.

# 2. The least bill exists

## Blending two operating policies

For a cost table $`c:X\times Y\to\mathbb R` the bill of a plan is

$$`C_c(p)=\sum_i\sum_j p_{ij}c_{ij}.`

Negative prices may encode rebates. The symbol $`\operatorname{Optimal}(a,b,c,p)` means that $`p` is feasible and $`C_c(p)\leq C_c(r)` for every feasible $`r`. This is a statement about a particular table. We will later introduce a separate number for the minimum.
-/

def cost (c p : X → Y → ℝ) : ℝ :=
  ∑ i, ∑ j, p i j * c i j

def Optimal (a : X → ℝ) (b : Y → ℝ) (c p : X → Y → ℝ) : Prop :=
  Plan a b p ∧ ∀ q, Plan a b q → cost c p ≤ cost c q

/-!
**Theorem.** Fix $`0\leq t\leq 1`. If $`p` and $`r` have the same margins, then $`tp+(1-t)r` is feasible for those margins.

**Proof.** Both coefficients are nonnegative. The sum of the entries of row $`i` of the new table is $`ta_i+(1-t)a_i=a_i`. Replacing row sums with column sums gives $`tb_j+(1-t)b_j=b_j`. Using one coefficient throughout guarantees this calculation. Choosing a different mixing fraction in each row would leave the column calculation without a common factor.
-/

theorem mixture_plan (hp : Plan a b p) (hr : Plan a b r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Plan a b (fun i j => t * p i j + (1 - t) * r i j) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg ht (hp.1 i j))
    (mul_nonneg (sub_nonneg.mpr ht') (hr.1 i j)), ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.1, hr.2.1]
    ring
  · intro j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2.2, hr.2.2]
    ring

/-!
**Identity.** For any real $`t` and any two tables,

$$`C_c(tp+(1-t)r)=tC_c(p)+(1-t)C_c(r).`

**Proof.** Distribute multiplication by $`c_{ij}` within each entry. Separate the sums and pull out the scalar factors. No margin condition entered this calculation.
-/

theorem cost_mixture (t : ℝ) :
    cost c (fun i j => t * p i j + (1 - t) * r i j) =
      t * cost c p + (1 - t) * cost c r := by
  simp only [cost, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-!
**Exercise.** Two dispatchers give different optimal plans at the same prices. What can be said of a common randomized choice between the dispatchers?

**Solution.** The two costs agree, since each dispatcher can use the other as a competitor. The expected table is feasible by the mixing theorem. Its cost is a convex combination of two copies of the minimum, which equals the minimum. This gives optimality for every mixing fraction in the closed unit interval.
-/

theorem optimal_mixture (hp : Optimal a b c p) (hr : Optimal a b c r)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Optimal a b c (fun i j => t * p i j + (1 - t) * r i j) := by
  refine ⟨mixture_plan hp.1 hr.1 ht ht', fun s hs => ?_⟩
  rw [cost_mixture, le_antisymm (hp.2 r hr.1) (hr.2 p hp.1)]
  linarith [hr.2 s hs]

/-!
## Passing to a limit of tables

What prevents a sequence of cheaper and cheaper plans from approaching an unattainable bill? In this finite model the proof has three specific tasks. The constraints must survive limits, the entries must stay bounded, and the bill must vary continuously.

**Lemma.** The set $`\Pi(a,b)` is closed in the product topology on real tables for any margins.

**Proof.** A coordinate projection $`p\mapsto p_{ij}` is a composition of the two evaluations at $`i` and $`j`, hence continuous. The condition $`0\leq p_{ij}` defines a closed set. Each row sum and each column sum is a finite sum of continuous projections. Its equality to a prescribed real number also defines a closed set. Intersect these closed sets over the sites and over the three kinds of constraints.
-/

theorem closed_plans (a : X → ℝ) (b : Y → ℝ) :
    IsClosed {p | Plan a b p} := by
  have he : ∀ (i : X) (j : Y), Continuous (fun p : X → Y → ℝ => p i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  unfold Plan
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (he i j)
  · exact isClosed_iInter fun i =>
      isClosed_eq (continuous_finsetSum _ fun j _ => he i j) continuous_const
  · exact isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun i _ => he i j) continuous_const

/-!
**Lemma.** The feasible set is compact.

**Proof.** Every feasible table belongs to the coordinate interval whose lower endpoint is the zero table and whose upper endpoint is $`U_{ij}=a_i`. This follows from the row bound and nonnegativity. The interval is compact as a product of compact real intervals. A closed subset of that interval is compact. If the constraints are inconsistent, the same argument applies to the empty subset.
-/

theorem compact_plans (a : X → ℝ) (b : Y → ℝ) :
    IsCompact {p | Plan a b p} := by
  have h : IsCompact (Set.Icc (0 : X → Y → ℝ) (fun i _ => a i)) :=
    isCompact_Icc
  exact h.of_isClosed_subset (closed_plans a b) fun _ hp =>
    ⟨fun i j => hp.1 i j, row_bound hp⟩

/-!
**Lemma.** For fixed prices, $`p\mapsto C_c(p)` is continuous.

**Proof.** Multiply each continuous coordinate by its constant price. Sum first over the destination sites and then over the sources. Each operation preserves continuity.
-/

theorem cost_continuous (c : X → Y → ℝ) : Continuous (cost c) := by
  have he : ∀ (i : X) (j : Y), Continuous (fun p : X → Y → ℝ => p i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  unfold cost
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (he i j).mul continuous_const

/-!
## Attainment

**Theorem.** Every pair of finite laws and every real cost table admit an optimal plan.

**Proof.** The product plan witnesses nonemptiness. Apply the extreme value theorem to the continuous bill on the compact feasible set. It produces a feasible $`p` and a comparison with each feasible competitor. These are exactly the two clauses in the definition of optimality.
-/

theorem optimal_exists (ha : Law a) (hb : Law b) (c : X → Y → ℝ) :
    ∃ p, Optimal a b c p := by
  obtain ⟨p, hp, hmin⟩ := (compact_plans a b).exists_isMinOn
    ⟨_, independent_plan ha hb⟩ (cost_continuous c).continuousOn
  exact ⟨p, hp, fun _ hr => hmin hr⟩

/-!
This proof uses compactness as an existence tool. An auditor who receives a candidate plan needs a different argument. Comparing the bill with every point of a polytope is a formidable task even on a small network. The next chapter gives a finite table of inequalities whose verification can certify that entire comparison.

# 3. Prices that certify optimality

## Billing at the endpoints

Suppose each depot sets a departure charge $`u_i` and each shop an arrival charge $`v_j`. Charge all shipments once at each end. The revenue from this scheme is

$$`D(u,v)=\sum_i a_i u_i+\sum_j b_j v_j.`

Call the pair feasible when $`u_i+v_j\leq c_{ij}` on every route. Individual charges may have either sign. A negative charge is a credit. The restriction applies even to routes left unused by the dispatcher, since a competing dispatcher may use precisely those routes.
-/

def dual (a : X → ℝ) (b : Y → ℝ) (u : X → ℝ) (v : Y → ℝ) : ℝ :=
  (∑ i, a i * u i) + ∑ j, b j * v j

def Feasible (c : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) : Prop :=
  ∀ i j, u i + v j ≤ c i j

variable {u : X → ℝ} {v : Y → ℝ}

/-!
**Lemma.** For any feasible table, the bill at the separable price $`u_i+v_j` is $`D(u,v)`.

**Proof.** Distribute the price into two terms. For the departure term, hold the source fixed and sum its outgoing mass. The result is $`\sum_i a_i u_i`. For the arrival term, exchange the summations and hold the destination fixed. Its incoming mass gives $`\sum_j b_j v_j`. Add the expressions.
-/

theorem split_cost (hp : Plan a b p) (u : X → ℝ) (v : Y → ℝ) :
    cost (fun i j => u i + v j) p = dual a b u v := by
  simp only [cost, dual, mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by rw [← sum_mul, hp.2.1]
  · rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, hp.2.2]

/-!
Define the reduced price of an edge by $`\rho_{ij}=c_{ij}-(u_i+v_j)`. The revenue lemma now provides a discrepancy that can be measured in two quite different ways.

**Gap identity.** For every feasible plan and every pair of charges,

$$`C_c(p)-D(u,v)=\sum_{i,j}p_{ij}\rho_{ij}.`

**Proof.** Replace the revenue by the bill at the separable prices. The two bills use the same table. Subtract term by term and factor out each entry $`p_{ij}`.
-/

theorem gap (hp : Plan a b p) (c : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :
    cost c p - dual a b u v = cost (fun i j => c i j - (u i + v j)) p := by
  rw [← split_cost hp]
  simp only [cost, mul_sub, sum_sub_distrib]

/-!
**Lemma.** Nonnegative prices yield a nonnegative bill for every plan.

**Proof.** The two factors in every contribution are nonnegative. Apply nonnegativity of finite sums at each level.
-/

theorem cost_nonneg (hp : Plan a b p) (hc : ∀ i j, 0 ≤ c i j) :
    0 ≤ cost c p :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hp.1 i j) (hc i j)

/-!
**Weak duality.** Every feasible revenue is at most every feasible bill.

**Proof.** The reduced prices are nonnegative by the charge inequalities. The gap is their bill, so the previous lemma applies. Notice that no normalization to unit mass was required.
-/

theorem weak_duality (hp : Plan a b p) (hf : Feasible c u v) :
    dual a b u v ≤ cost c p := by
  apply sub_nonneg.mp
  rw [gap hp]
  exact cost_nonneg hp fun i j => sub_nonneg.mpr (hf i j)

/-!
## Equality can be audited one route at a time

**Zero bill lemma.** At nonnegative prices, a feasible table has zero bill exactly when every used route has price zero. A used route means $`p_{ij}\ne 0`.

**Proof.** Suppose the bill vanishes. Each row contributes a nonnegative amount. Every row contribution must therefore vanish. Repeating this argument within a row shows $`p_{ij}c_{ij}=0` for every cell. When the first factor is nonzero, the second vanishes. Conversely, if all used routes are free, every product has a zero factor, and both sums vanish.
-/

theorem zero_cost_iff (hp : Plan a b p) (hc : ∀ i j, 0 ≤ c i j) :
    cost c p = 0 ↔ ∀ i j, p i j ≠ 0 → c i j = 0 := by
  have hn := fun i j => mul_nonneg (hp.1 i j) (hc i j)
  constructor
  · intro h i j hij
    have hi := (sum_eq_zero_iff_of_nonneg
      (fun x _ => sum_nonneg fun y _ => hn x y)).mp h i (mem_univ i)
    have hxy := (sum_eq_zero_iff_of_nonneg
      (fun y _ => hn i y)).mp hi j (mem_univ j)
    exact (mul_eq_zero.mp hxy).resolve_left hij
  · intro h
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h₀ : p i j = 0
    · rw [h₀, zero_mul]
    · rw [h i j h₀, mul_zero]

/-!
**Complementary slackness.** For a feasible plan and feasible charges, equality of the bill and the revenue holds exactly when every used route satisfies $`c_{ij}=u_i+v_j`.

**Proof.** Apply the zero bill lemma to the reduced prices in the gap identity. A zero reduced price means equality in that route's charge inequality.
-/

theorem slackness (hp : Plan a b p) (hf : Feasible c u v) :
    cost c p = dual a b u v ↔ ∀ i j, p i j ≠ 0 → c i j = u i + v j := by
  rw [← sub_eq_zero, gap hp, zero_cost_iff hp (fun i j => sub_nonneg.mpr (hf i j))]
  simp only [sub_eq_zero]

/-!
**Certificate theorem.** A feasible table carried by tight routes of a feasible charge pair is optimal.

**Proof.** Its bill equals the revenue by complementary slackness. Every competitor pays at least this revenue by weak duality. This proves the full comparison required by optimality.
-/

theorem certify (hp : Plan a b p) (hf : Feasible c u v)
    (ht : ∀ i j, p i j ≠ 0 → c i j = u i + v j) :
    Optimal a b c p := by
  refine ⟨hp, fun s hs => ?_⟩
  rw [(slackness hp hf).mpr ht]
  exact weak_duality hs hf

/-!
There are two separate questions here. How can a proposed certificate be checked? Can suitable charges always be found? The theorem answers the first question. The compactness argument for the table supplies no charges, so one must still construct them in each application of this test. A later binary problem will illustrate the construction.

## Which routes are impossible for every optimizer?

**Exercise.** Suppose $`p` comes with a tight certificate. Another dispatcher finds an optimal plan $`r` that differs from $`p`. Show that $`r` cannot use a strictly slack route in the original certificate.

**Solution.** Optimality gives $`C_c(r)\leq C_c(p)`. Tightness of the certificate gives $`C_c(p)=D(u,v)`, and weak duality gives $`D(u,v)\leq C_c(r)`. Both inequalities are equalities. Complementary slackness for $`r` now forces each of its used routes to be tight. The conclusion is one-sided. A tight route still has to be compatible with all the row and column totals before a dispatcher can assign it positive mass.
-/

theorem optimal_support (hp : Plan a b p) (hf : Feasible c u v)
    (ht : ∀ i j, p i j ≠ 0 → c i j = u i + v j)
    (hr : Optimal a b c r) (i : X) (j : Y) (hs : u i + v j < c i j) :
    r i j = 0 := by
  have he := le_antisymm ((hr.2 p hp).trans_eq ((slackness hp hf).mpr ht))
    (weak_duality hr.1 hf)
  by_contra h
  exact hs.ne' ((slackness hr.1 hf).mp he i j h)

/-!
# 4. Reading a numerical certificate

## A finite tolerance

A computational routine may return a feasible table and feasible charges with a small gap. Let $`G=C_c(p)-D(u,v)`. Suppose the program certifies $`G\leq\varepsilon` in exact arithmetic. What information about the table survives when $`G` is positive?

**Proposition.** Every cell satisfies $`p_{ij}\rho_{ij}\leq G`.

**Proof.** Hold $`i` fixed. The contribution of $`j` is no larger than the sum of contributions in that row because all other terms are nonnegative. The row itself contributes at most the entire sum, again by nonnegativity. The gap identity identifies the entire sum with $`G`.
-/

theorem cell_gap (hp : Plan a b p) (hf : Feasible c u v) (i : X) (j : Y) :
    p i j * (c i j - (u i + v j)) ≤ cost c p - dual a b u v := by
  rw [gap hp]
  let g := fun x y => p x y * (c x y - (u x + v y))
  have hn : ∀ x y, 0 ≤ g x y := fun x y =>
    mul_nonneg (hp.1 x y) (sub_nonneg.mpr (hf x y))
  exact (single_le_sum (f := g i) (fun y _ => hn i y) (mem_univ j)).trans
    (single_le_sum (f := fun x => ∑ y, g x y)
      (fun x _ => sum_nonneg fun y _ => hn x y) (mem_univ i))

/-!
**Screening rule.** If the reduced price at a cell is at least $`\delta>0`, then the cell can carry at most $`\varepsilon/\delta` units of mass.

**Proof.** Multiply $`\delta\leq\rho_{ij}` by the nonnegative cell mass. The resulting product is at most $`G`, hence at most $`\varepsilon`. Divide by the strictly positive threshold. A zero threshold would yield no information about mass, even when the reported gap is exactly zero.
-/

theorem screening (hp : Plan a b p) (hf : Feasible c u v)
    (i : X) (j : Y) {δ ε : ℝ} (hδ : 0 < δ)
    (hs : δ ≤ c i j - (u i + v j)) (hg : cost c p - dual a b u v ≤ ε) :
    p i j ≤ ε / δ := by
  apply (le_div_iff₀ hδ).mpr
  exact (mul_le_mul_of_nonneg_left hs (hp.1 i j)).trans ((cell_gap hp hf i j).trans hg)

/-!
**Accuracy theorem.** For any competitor $`r`, a certified gap of at most $`\varepsilon` implies $`C_c(p)\leq C_c(r)+\varepsilon`.

**Proof.** Move the revenue to the right in the gap bound. Weak duality for $`r` allows us to replace the revenue by its larger bill. The resulting comparison needs no knowledge of the minimum.
-/

theorem near_optimal (_hp : Plan a b p) (hf : Feasible c u v)
    {ε : ℝ} (hg : cost c p - dual a b u v ≤ ε) (hr : Plan a b r) :
    cost c p ≤ cost c r + ε := by
  linarith [weak_duality hr hf]

/-!
The feasibility assumptions are essential to the interpretation of the certificate. A small gap computed from a table with incorrect margins does not by itself establish near optimality. Likewise a large revenue is informative only after checking every dual inequality. A certified solver must account for both sources of residual error before applying this chapter.

# 5. Price error and decision error

## Removing the irrelevant part of a price change

A price shock may be enormous on each edge while being fully predictable from its endpoints. For example, a handling fee charged at one depot affects every load leaving it. Whatever the dispatcher decides, the same total load must leave that depot.

**Shift formula.** For every feasible $`p`,

$$`C_{c+u+v}(p)=C_c(p)+D(u,v),`

where the shifted price at $`(i,j)` is $`c_{ij}+u_i+v_j`.

**Proof.** Distribute the product with $`p_{ij}`. The extra term is the bill at the separable price, which the endpoint calculation identifies with $`D(u,v)`. No feasibility condition on the charges is needed here.
-/

theorem shifted_cost (hp : Plan a b p) (c : X → Y → ℝ) (u : X → ℝ) (v : Y → ℝ) :
    cost (fun i j => c i j + (u i + v j)) p = cost c p + dual a b u v := by
  rw [← split_cost hp]
  simp only [cost, mul_add, sum_add_distrib]

/-!
**Corollary.** Any optimal plan at $`c` remains optimal under a separable shift.

**Proof.** Compare it with any feasible competitor. Both bills acquire the same constant, so the inequality between them is preserved.
-/

theorem shift_invariant (hp : Optimal a b c p) (u : X → ℝ) (v : Y → ℝ) :
    Optimal a b (fun i j => c i j + (u i + v j)) p := by
  refine ⟨hp.1, fun s hs => ?_⟩
  rw [shifted_cost hp.1, shifted_cost hs]
  linarith [hp.2 s hs]

/-!
## Three short estimates

**Monotonicity.** Raising every price weakly increases the bill of a fixed feasible table.

**Proof.** Multiply each price inequality by the nonnegative mass in its cell. Sum the inequalities in both indices.
-/

theorem cost_mono (hp : Plan a b p) (h : ∀ i j, c i j ≤ e i j) :
    cost c p ≤ cost e p :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (hp.1 i j)

/-!
**Exercise.** Suppose many routes simultaneously have a large reduced price. Adding the cell bounds introduces an undesirable dependence on the number of routes. Prove a bound on their total mass that is independent of that number.

**Solution.** Use a table of weights $`w_{ij}` subject to $`\delta w_{ij}\leq\rho_{ij}`. An indicator of the selected routes meets this condition whenever their reduced prices are at least $`\delta` and all the other reduced prices are nonnegative. Multiply the inequalities by $`p_{ij}` and sum. The left side becomes $`\delta C_w(p)` and the right side is $`G`. Consequently $`C_w(p)\leq\varepsilon/\delta`. For indicator weights this is exactly the desired mass bound. The proof also permits fractional weights.
-/

theorem selected_mass (hp : Plan a b p) (_hf : Feasible c u v)
    (w : X → Y → ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hs : ∀ i j, w i j * δ ≤ c i j - (u i + v j))
    (hg : cost c p - dual a b u v ≤ ε) :
    cost w p ≤ ε / δ := by
  apply (le_div_iff₀ hδ).mpr
  have he : cost w p * δ = cost (fun i j => w i j * δ) p := by
    simp only [cost, sum_mul, mul_assoc]
  rw [he]
  exact (cost_mono hp hs).trans ((gap hp c u v).symm.trans_le hg)

/-!
**Flat price lemma.** A law at the source and a feasible plan imply that the bill at a constant price $`t` is exactly $`t`.

**Proof.** Factor $`t` out of the two sums. The inner sums are the source masses, whose sum is one. This is the point where normalization determines the size of the error bound.
-/

theorem flat_cost (ha : Law a) (hp : Plan a b p) (t : ℝ) :
    cost (fun _ _ => t) p = t := by
  simp only [cost, ← sum_mul, hp.2.1, ha.2, one_mul]

/-!
**Translation formula.** Adding $`t` to every price adds $`t` to the bill of a plan of unit mass.

**Proof.** Distribute the sum as before and evaluate the extra constant bill by the flat price lemma.
-/

theorem cost_raise (ha : Law a) (hp : Plan a b p) (c : X → Y → ℝ) (t : ℝ) :
    cost (fun i j => c i j + t) p = cost c p + t := by
  calc
    _ = cost c p + cost (fun _ _ => t) p := by
      simp only [cost, mul_add, sum_add_distrib]
    _ = _ := by rw [flat_cost ha hp]

/-!
## Stability of the value

**One-sided comparison.** Suppose $`p` is optimal at $`c` and $`r` is any feasible plan for the same probability margins. If $`c_{ij}\leq e_{ij}+\varepsilon` on every edge, then $`C_c(p)\leq C_e(r)+\varepsilon`.

**Proof.** Optimality first gives $`C_c(p)\leq C_c(r)`. Monotonicity applied to $`r` bounds the latter by the bill at $`e+\varepsilon`. The translation formula evaluates it.
-/

theorem one_sided_stability (ha : Law a)
    (hp : Optimal a b c p) (hr : Plan a b r) {ε : ℝ}
    (h : ∀ i j, c i j ≤ e i j + ε) :
    cost c p ≤ cost e r + ε := by
  rw [← cost_raise ha hr]
  exact (hp.2 r hr).trans (cost_mono hr h)

/-!
**Value theorem.** Let $`p` minimize the bill at $`c` and $`r` minimize it at $`e`. If every cell satisfies $`|c_{ij}-e_{ij}|\leq\varepsilon`, then

$$`|C_c(p)-C_e(r)|\leq\varepsilon.`

**Proof.** The absolute bound contains two one-sided price comparisons. Apply the preceding result to each, reversing the roles of the two optimizers for the second comparison. The resulting pair of inequalities is the absolute bound on the two minimum bills.
-/

theorem value_stability (ha : Law a) (hp : Optimal a b c p)
    (hr : Optimal a b e r) {ε : ℝ} (h : ∀ i j, |c i j - e i j| ≤ ε) :
    |cost c p - cost e r| ≤ ε := by
  have h₁ : ∀ i j, c i j ≤ e i j + ε := by
    intro i j
    linarith [(abs_le.mp (h i j)).2]
  have h₂ : ∀ i j, e i j ≤ c i j + ε := by
    intro i j
    linarith [(abs_le.mp (h i j)).1]
  rw [abs_le]
  constructor <;> linarith [one_sided_stability ha hp hr.1 h₁,
    one_sided_stability ha hr hp.1 h₂]

/-!
**Exercise.** The price error contains large endpoint fees and a uniformly small remainder. Derive a comparison that charges only the remainder to the error budget.

**Solution.** Suppose $`|c_{ij}+u_i+v_j-e_{ij}|\leq\varepsilon` for all cells. The original optimizer at $`c` remains optimal at the shifted prices. Apply the value theorem between those shifted prices and $`e`. Expand the shifted bill using the shift formula to get $`|C_c(p)+D(u,v)-C_e(r)|\leq\varepsilon`. The choice of endpoint fees may be optimized separately. Any one successful choice makes the comparison valid.
-/

theorem residual_stability (ha : Law a)
    (hp : Optimal a b c p) (hr : Optimal a b e r)
    (u : X → ℝ) (v : Y → ℝ) {ε : ℝ}
    (h : ∀ i j, |c i j + (u i + v j) - e i j| ≤ ε) :
    |cost c p + dual a b u v - cost e r| ≤ ε := by
  rw [← shifted_cost hp.1]
  exact value_stability ha (shift_invariant hp u v) hr h

/-!
## The cost of implementing yesterday's plan

**Regret theorem.** Keep the same error bound $`|c_{ij}-e_{ij}|\leq\varepsilon`. If $`p` minimizes the old bill at $`c` and $`r` is any feasible alternative, then

$$`C_e(p)\leq C_e(r)+2\varepsilon.`

**Proof.** Evaluate yesterday's plan at today's prices. The change can add at most $`\varepsilon` to its bill by monotonicity and translation. Yesterday's optimum is at most today's bill of $`r` plus $`\varepsilon` by the one-sided comparison. Add the two estimates. The first discrepancy concerns evaluation of the chosen plan, the second concerns evaluation of the competitor.
-/

theorem transfer_regret (ha : Law a) (hp : Optimal a b c p)
    (hr : Plan a b r) {ε : ℝ} (h : ∀ i j, |c i j - e i j| ≤ ε) :
    cost e p ≤ cost e r + 2 * ε := by
  have h₁ : ∀ i j, c i j ≤ e i j + ε := by
    intro i j
    linarith [(abs_le.mp (h i j)).2]
  have h₂ : ∀ i j, e i j ≤ c i j + ε := by
    intro i j
    linarith [(abs_le.mp (h i j)).1]
  have he := cost_mono hp.1 h₂
  rw [cost_raise ha hp.1] at he
  linarith [one_sided_stability ha hp hr h₁]

/-!
# 6. Gluing along a common margin

## Reconstructing the middle stop

Suppose the shipment goes through a hub system $`Y` between $`X` and a final network $`Z`. The first dispatcher records $`p\in\Pi(a,b)` and the second records $`q\in\Pi(b,d)`. Their tables agree on the load at every hub. Neither ledger records joint triples of source, hub and destination.

We seek a nonnegative array $`T` satisfying

$$`\sum_k T_{ijk}=p_{ij},\qquad \sum_i T_{ijk}=q_{jk}.`

At an active hub $`j`, the second dispatcher sends a fraction $`q_{jk}/b_j` of its load to destination $`k`. Assign this same fraction to the part that arrived from each source. At an inactive hub assign zero to every triple. Thus

$$`T_{ijk}=p_{ij}q_{jk}/b_j\quad\text{when }b_j>0.`

Lean's real division takes the value zero at a zero denominator, so one expression covers both cases. Verifying the ledger equations still requires proving that both ledgers vanish at inactive hubs. Define the endpoint plan by $`s_{ik}=\sum_j T_{ijk}`.
-/

def chain (b : Y → ℝ) (p : X → Y → ℝ) (q : Y → Z → ℝ)
    (i : X) (j : Y) (k : Z) : ℝ :=
  p i j * q j k / b j

def glue (b : Y → ℝ) (p : X → Y → ℝ) (q : Y → Z → ℝ)
    (i : X) (k : Z) : ℝ :=
  ∑ j, chain b p q i j k

/-!
**Sign lemma.** All triple weights are nonnegative.

**Proof.** Both ledger entries are nonnegative, and their product divided by a nonnegative hub weight remains nonnegative under the zero convention.
-/

theorem chain_nonneg (hb : Law b) (hp : Plan a b p) (hq : Plan b d q)
    (i : X) (j : Y) (k : Z) : 0 ≤ chain b p q i j k :=
  div_nonneg (mul_nonneg (hp.1 i j) (hq.1 j k)) (hb.1 j)

/-!
## Recovering the two ledgers

**First ledger.** For every source and hub, summing over the destinations gives $`p_{ij}`.

**Proof.** By pulling the factors independent of $`k` outside the sum, obtain $`p_{ij}b_j/b_j` from the row constraint on $`q`. If the hub is active, cancel $`b_j`. If it is inactive, $`p_{ij}=0` by the zero column lemma, so the expression also has the required value.
-/

theorem chain_left (hp : Plan a b p) (hq : Plan b d q) (i : X) (j : Y) :
    ∑ k, chain b p q i j k = p i j := by
  simp only [chain, div_eq_mul_inv, ← sum_mul, ← mul_sum, hq.2.1]
  by_cases h : b j = 0
  · simp [zero_column hp i j h]
  · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

/-!
**Second ledger.** For every hub and destination, summing over the sources gives $`q_{jk}`.

**Proof.** This time the column constraint on $`p` yields $`b_jq_{jk}/b_j`. Cancel a nonzero $`b_j`. If $`b_j=0`, transpose $`q` so that the empty row becomes an empty column. The zero column lemma gives $`q_{jk}=0`, as required.
-/

theorem chain_right (hp : Plan a b p) (hq : Plan b d q) (j : Y) (k : Z) :
    ∑ i, chain b p q i j k = q j k := by
  simp only [chain, div_eq_mul_inv, ← sum_mul, hp.2.2]
  by_cases h : b j = 0
  · have hz : q j k = 0 := zero_column (reverse_plan hq) k j h
    simp [hz]
  · rw [mul_comm (b j), mul_assoc, mul_inv_cancel₀ h, mul_one]

/-!
**Gluing theorem.** The table $`s` belongs to $`\Pi(a,d)`.

**Proof.** A sum of nonnegative triple weights is nonnegative. In row $`i` of $`s`, exchange the sums over $`j` and $`k`. The inner sum over $`k` is the first ledger entry. Summing it over $`j` gives $`a_i`. In column $`k`, exchange the sums over $`j` and $`i`. Recover the second ledger and then its column total $`d_k`.
-/

theorem glued_plan (hb : Law b) (hp : Plan a b p) (hq : Plan b d q) :
    Plan a d (glue b p q) := by
  refine ⟨fun i k => sum_nonneg fun j _ => chain_nonneg hb hp hq i j k, ?_, ?_⟩
  · intro i
    unfold glue
    rw [sum_comm]
    simp only [chain_left hp hq, hp.2.1]
  · intro k
    unfold glue
    rw [sum_comm]
    simp only [chain_right hp hq, hq.2.2]

/-!
## The price of a route

Consider prices $`c_{ij}` for the first leg, $`g_{jk}` for the second and $`f_{ik}` for a direct shipment. Assume

$$`f_{ik}\leq c_{ij}+g_{jk}\quad\text{for all }i,j,k.`

**Route inequality.** The glued bill satisfies $`C_f(s)\leq C_c(p)+C_g(q)`.

**Proof.** Multiply the route inequality by $`T_{ijk}` and sum over all triples. On the left, the direct price is independent of the hub, so summing the weights over hubs gives $`s_{ik}`. On the right, collect terms containing the first price and sum over $`k` to recover $`p_{ij}`. Collect terms containing the second price and sum over $`i` to recover $`q_{jk}`. The proof needs both ledger equations. A direct plan with the correct endpoint margins alone would not justify either regrouping.
-/

theorem route_bound (hb : Law b) (hp : Plan a b p) (hq : Plan b d q)
    {f : X → Z → ℝ} {g : Y → Z → ℝ}
    (h : ∀ i j k, f i k ≤ c i j + g j k) :
    cost f (glue b p q) ≤ cost c p + cost g q := by
  have hl : (∑ i, ∑ k, ∑ j, chain b p q i j k * c i j) = cost c p := by
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [← sum_mul, chain_left hp hq]
  have hr : (∑ i, ∑ k, ∑ j, chain b p q i j k * g j k) = cost g q := by
    rw [sum_comm]
    unfold cost
    rw [sum_comm (f := fun j k => q j k * g j k)]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [← sum_mul, chain_right hp hq]
  calc
    _ ≤ ∑ i, ∑ k, ∑ j, chain b p q i j k * (c i j + g j k) := by
      unfold cost glue
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
      rw [sum_mul]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j k)
        (chain_nonneg hb hp hq i j k)
    _ = _ := by simp only [mul_add, sum_add_distrib, hl, hr]

/-!
**Exercise.** Must both dispatchers solve their optimization problems exactly to obtain a certified upper bound on the best direct bill?

**Solution.** No. For an optimal direct plan $`r`, comparison with the glued plan gives $`C_f(r)\leq C_f(s)`. Apply the route inequality. The upper bound uses only feasibility of the two input ledgers, together with the route assumption and the middle law.
-/

theorem optimal_triangle (hb : Law b) (hp : Plan a b p) (hq : Plan b d q)
    {f : X → Z → ℝ} {g : Y → Z → ℝ} {s : X → Z → ℝ}
    (hs : Optimal a d f s) (h : ∀ i j k, f i k ≤ c i j + g j k) :
    cost f s ≤ cost c p + cost g q :=
  (hs.2 _ (glued_plan hb hp hq)).trans (route_bound hb hp hq h)

/-!
# 7. A distance between laws

## From a minimizer to a numerical value

Define the transport value by

$$`T_c(a,b)=\inf\{C_c(p):p\in\Pi(a,b)\}.`

The use of an infimum separates the number from any choice of an optimizer. We will use this expression only with existence evidence. A total definition of a real number in Lean should never be mistaken for a proof that a given optimization problem is feasible.
-/

def transport (c : X → Y → ℝ) (a : X → ℝ) (b : Y → ℝ) : ℝ :=
  sInf (cost c '' {p | Plan a b p})

/-!
**Evaluation lemma.** For every optimal plan $`p`, $`T_c(a,b)=C_c(p)`.

**Proof.** Its bill belongs to the set of feasible bills, and optimality says it is a lower bound for that set. Thus the bill is a least element. The real infimum of a set with a least element is that element.
-/

theorem transport_eq (hp : Optimal a b c p) : transport c a b = cost c p := by
  have hm : IsLeast (cost c '' {r | Plan a b r}) (cost c p) := by
    refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hp.2 r hr
  exact hm.csInf_eq

/-!
## Routes and reversals

**Theorem.** For probability margins, if the three cost tables satisfy the route inequality, then

$$`T_f(a,d)\leq T_c(a,b)+T_g(b,d).`

**Proof.** Use finite attainment to obtain an optimal plan for each of the three bills. Replace the three infima by their bills using the evaluation lemma. The direct optimum is at most the sum of the two leg bills by the gluing estimate.
-/

theorem transport_triangle (ha : Law a) (hb : Law b) (hd : Law d)
    {f : X → Z → ℝ} {g : Y → Z → ℝ}
    (h : ∀ i j k, f i k ≤ c i j + g j k) :
    transport f a d ≤ transport c a b + transport g b d := by
  obtain ⟨p, hp⟩ := optimal_exists ha hb c
  obtain ⟨q, hq⟩ := optimal_exists hb hd g
  obtain ⟨s, hs⟩ := optimal_exists ha hd f
  rw [transport_eq hp, transport_eq hq, transport_eq hs]
  exact optimal_triangle hb hp.1 hq.1 hs h

/-!
**Reversal theorem.** Write $`c^\top_{ji}=c_{ij}`. Then $`T_{c^\top}(b,a)=T_c(a,b)`.

**Proof.** Transpose an optimal forward table to obtain a feasible reverse table. Its bill equals the original bill by exchange of the finite summations. This gives one inequality by minimality of the reverse optimum. Transpose a reverse optimizer and repeat the comparison to get the opposite inequality.
-/

theorem transport_transpose (ha : Law a) (hb : Law b) (c : X → Y → ℝ) :
    transport (fun j i => c i j) b a = transport c a b := by
  obtain ⟨p, hp⟩ := optimal_exists ha hb c
  obtain ⟨q, hq⟩ := optimal_exists hb ha (fun j i => c i j)
  rw [transport_eq hp, transport_eq hq]
  apply le_antisymm
  · exact (hq.2 _ (reverse_plan hp.1)).trans_eq sum_comm
  · exact (hp.2 _ (reverse_plan hq.1)).trans_eq sum_comm

/-!
**Sign theorem.** The value at nonnegative prices is nonnegative.

**Proof.** Evaluate at an optimizer and use the nonnegative bill lemma.
-/

theorem transport_nonneg (ha : Law a) (hb : Law b) (hc : ∀ i j, 0 ≤ c i j) :
    0 ≤ transport c a b := by
  obtain ⟨p, hp⟩ := optimal_exists ha hb c
  rw [transport_eq hp]
  exact cost_nonneg hp.1 hc

/-!
## Can the distance forget mass?

**Separation theorem.** Assume both laws live on $`X`. Suppose $`f_{ij}\geq 0` and $`f_{ij}=0` exactly when $`i=j`. Then $`T_f(a,a')=0` if and only if $`a=a'`.

**Proof.** Choose an optimizer $`p`. If its cost is zero, the zero bill lemma forces every nonzero entry to lie on the diagonal. For each $`i`, compare row $`i` and column $`i` term by term. For index $`j=i` the two entries coincide, and for every other $`j` both are zero. The two sums agree and therefore $`a_i=a'_i`.

Conversely, equal laws admit the diagonal plan. Each nonzero entry of this plan has zero price. Its bill is zero, so the optimal bill is at most zero. Nonnegativity gives equality.
-/

theorem transport_zero_iff {a' : X → ℝ} {f : X → X → ℝ}
    (ha : Law a) (ha' : Law a') (hn : ∀ i j, 0 ≤ f i j)
    (hz : ∀ i j, f i j = 0 ↔ i = j) :
    transport f a a' = 0 ↔ a = a' := by
  classical
  obtain ⟨p, hp⟩ := optimal_exists ha ha' f
  rw [transport_eq hp]
  constructor
  · intro he
    have hs := (zero_cost_iff hp.1 hn).mp he
    funext i
    rw [← hp.1.2.1 i, ← hp.1.2.2 i]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · rw [h]
    have hl : p i j = 0 := by
      by_contra h'
      exact h ((hz i j).mp (hs i j h'))
    have hr : p j i = 0 := by
      by_contra h'
      exact h ((hz j i).mp (hs j i h')).symm
    rw [hl, hr]
  · rintro rfl
    refine le_antisymm ((hp.2 _ (diagonal_plan ha)).trans_eq ?_) (cost_nonneg hp.1 hn)
    apply (zero_cost_iff (diagonal_plan ha) hn).mpr
    intro i j hij
    apply (hz i j).mpr
    by_contra h
    exact hij (ite_eq_right h)

/-!
For a metric ground cost $`f`, the value $`T_f` is the finite first Wasserstein distance. Nonnegativity and separation are precisely the preceding results. Symmetry specializes reversal to a symmetric table, and the triangle inequality specializes the route theorem to three copies of the same metric. The need for attainment in the separation proof is easy to miss. Knowing only that arbitrarily small positive bills exist would not have given a zero bill table to inspect.

# 8. A complete two-site model

## Setting up the experiment

Let the sites be true and false, thought of as occupied and vacant. Write $`B_s` for the law that places mass $`s` at true and $`1-s` at false. Crossing sites costs one and staying put costs zero. This is the mismatch cost $`m`. A shipment can be interpreted as a joint law of two bits with given marginal probabilities. Its bill is their probability of disagreement.
-/

def two (t : ℝ) (i : Bool) : ℝ := if i then t else 1 - t

def mismatch (i j : Bool) : ℝ := if i = j then 0 else 1

/-!
**Lemma.** If $`s\in[0,1]`, then $`B_s` is a law.

**Proof.** Both $`s` and $`1-s` are nonnegative, and their sum equals one. These are all the entries since the underlying type has exactly two elements.
-/

theorem two_law {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : Law (two s) := by
  constructor
  · intro i
    cases i <;> simp [two, hs, hs']
  · simp [two]

/-!
## Constructing a certificate by hand

Suppose $`0\leq t\leq s\leq 1`. Keep mass $`t` at true and mass $`1-s` at false. Send the excess $`s-t` from true to false. In the order true, false, the entries of the two rows are $`(t,s-t)` and $`(0,1-s)`.
-/

def down (s t : ℝ) (i j : Bool) : ℝ :=
  if i then (if j then t else s - t) else (if j then 0 else 1 - s)

/-!
**Lemma.** This is a feasible plan from $`B_s` to $`B_t`.

**Proof.** The ordering makes all four entries nonnegative. The row totals are $`t+s-t=s` and $`1-s`. The column totals are $`t` and $`s-t+1-s=1-t`.
-/

theorem down_plan {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) (hs : s ≤ 1) :
    Plan (two s) (two t) (down s t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [down, ht, hst, hs]
  · intro i
    cases i <;> simp [down, two]
  · intro j
    cases j <;> simp [down, two]

/-!
To recover prices, begin with the three routes that may be used. Make the false departure charge zero. Tightness at false to false requires the false arrival charge to be zero too. Tightness at true to false requires a true departure charge of one. Tightness at true to true then gives a true arrival credit of one.

**Theorem.** The displayed plan is optimal.

**Proof.** The sums of the endpoint charges along true to true, true to false and false to false are respectively zero, one and zero. These match the corresponding prices. The remaining edge false to true receives a charge of $`-1`, below its unit cost. All four inequalities hold and every used route is tight. The certificate theorem applies even on the boundary where some of the designated tight edges carry zero mass.
-/

theorem down_optimal {s t : ℝ} (ht : 0 ≤ t) (hst : t ≤ s) (hs : s ≤ 1) :
    Optimal (two s) (two t) mismatch (down s t) := by
  apply certify (down_plan ht hst hs) (u := fun i => if i then 1 else 0)
    (v := fun j => if j then -1 else 0)
  · intro i j
    cases i <;> cases j <;> norm_num [mismatch]
  · intro i j
    cases i <;> cases j <;> norm_num [down, mismatch]

/-!
## The exact formula

**Theorem.** For all $`s,t\in[0,1]`,

$$`T_m(B_s,B_t)=|s-t|.`

**Proof.** If $`t\leq s`, evaluate at the certified table. The sole charged entry is $`s-t`. If $`s\leq t`, interchange the two laws. The mismatch table is symmetric, so reversal leaves the value unchanged. Applying the first case gives $`t-s`. At equality either computation yields zero.
-/

theorem binary_transport {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    transport mismatch (two s) (two t) = |s - t| := by
  rcases le_total t s with h | h
  · rw [transport_eq (down_optimal ht h hs'), abs_of_nonneg (sub_nonneg.mpr h)]
    simp [cost, down, mismatch]
  · have he : (fun j i => mismatch i j) = mismatch := by
      funext i j
      cases i <;> cases j <;> rfl
    have he' := transport_transpose (two_law hs hs') (two_law ht ht') mismatch
    rw [he] at he'
    rw [← he', transport_eq (down_optimal hs h ht'), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    simp [cost, down, mismatch]

/-!
**Worked example.** A model changes its occupied fraction from $`3/4` to $`1/3`. What fraction of the population must switch labels under the best possible coupling?

**Solution.** The minimum mismatch is $`|3/4-1/3|=|9/12-4/12|=5/12`. No independence assumption is involved. The table keeps the overlapping true and false populations in place and moves just the excess.
-/

theorem binary_example :
    transport mismatch (two (3/4)) (two (1/3)) = 5/12 := by
  rw [binary_transport] <;> norm_num

/-!
## Sharpness of the decision bound

**Exercise.** Can the coefficient two in the regret theorem be reduced uniformly over all finite problems and all choices of an old optimizer?

**Solution.** Give both bits the law $`B_{1/2}` and take all old prices equal to zero. Let $`p` keep each half at its original site and let $`r` exchange the two halves. Each table has both required margins. Every old bill is zero, so $`p` is optimal. Set the new price equal to $`\varepsilon` on the diagonal and $`-\varepsilon` off it, with $`\varepsilon\geq 0`. Every price changes by exactly $`\varepsilon`. The new bill of $`p` is $`\varepsilon`, while the new bill of $`r` is $`-\varepsilon`. Their difference is $`2\varepsilon`, attaining the bound. Taking $`\varepsilon>0` rules out every smaller coefficient.
-/

theorem regret_sharp {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (c e p r : Bool → Bool → ℝ),
      Optimal (two (1/2)) (two (1/2)) c p ∧
      Plan (two (1/2)) (two (1/2)) r ∧
      (∀ i j, |c i j - e i j| ≤ ε) ∧ cost e p = cost e r + 2 * ε := by
  let p : Bool → Bool → ℝ := fun i j => if i = j then 1/2 else 0
  let r : Bool → Bool → ℝ := fun i j => if i = j then 0 else 1/2
  let e : Bool → Bool → ℝ := fun i j => if i = j then ε else -ε
  have hp : Plan (two (1/2)) (two (1/2)) p := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [p]
    · intro i
      cases i <;> norm_num [p, two]
    · intro j
      cases j <;> norm_num [p, two]
  refine ⟨(fun _ _ => 0), e, p, r, ?_, ?_, ?_, ?_⟩
  · exact ⟨hp, fun _ _ => by simp [cost]⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [r]
    · intro i
      cases i <;> norm_num [r, two]
    · intro j
      cases j <;> norm_num [r, two]
  · intro i j
    cases i <;> cases j <;> simp [e, abs_of_nonneg hε]
  · simp [cost, p, r, e]
    ring

/-!
The example uses a tie at the old prices. A claim for unique optimizers, or for a particular rule that selects an optimizer, would require a separate analysis. Certification of the objective value by itself contains no tie-breaking policy.

-/

/-!
# 9. The missing direction of duality

## Choosing one price

Given an optimal table, can we always find prices tight on its support? We construct them by eliminating one unknown at a time. The proof handles zero masses directly. Its first ingredient concerns a single real number.

**Interval lemma.** Consider finitely many inequalities $`t b_i\leq g_i`. Suppose $`g_i\geq0` whenever $`b_i=0`. Suppose each pair with $`b_i<0<b_j` satisfies

$$`b_jg_i+(-b_i)g_j\geq0.`

Then one real $`t` satisfies all the inequalities.

**Proof.** Negative coefficients give lower bounds $`g_i/b_i` and positive ones give upper bounds $`g_j/b_j`. Every lower bound is at most every upper bound. Clearing denominators in this comparison reverses the sign once and gives precisely the assumed pair inequality. If lower bounds occur, choose the largest. If only upper bounds occur, take the smallest. If neither occurs, use zero. The zero coefficients impose no further restriction by hypothesis.
-/

theorem slope_choice {I : Type*} (D : Finset I) (b g : I → ℝ)
    (hz : ∀ i ∈ D, b i = 0 → 0 ≤ g i)
    (hc : ∀ i ∈ D, ∀ j ∈ D, b i < 0 → 0 < b j →
      0 ≤ b j * g i + (-b i) * g j) :
    ∃ t : ℝ, ∀ i ∈ D, t * b i ≤ g i := by
  classical
  let lo := D.filter (fun i => b i < 0)
  let hi := D.filter (fun i => 0 < b i)
  let r := fun i => g i / b i
  have hcross : ∀ i ∈ lo, ∀ j ∈ hi, r i ≤ r j := by
    intro i hi' j hj'
    obtain ⟨hiD, hbi⟩ := mem_filter.mp hi'
    obtain ⟨hjD, hbj⟩ := mem_filter.mp hj'
    have he := hc i hiD j hjD hbi hbj
    unfold r
    rw [div_le_iff_of_neg hbi, div_mul_eq_mul_div, div_le_iff₀ hbj]
    linarith
  have ht : ∃ t : ℝ, (∀ i ∈ lo, r i ≤ t) ∧ (∀ j ∈ hi, t ≤ r j) := by
    by_cases hl : lo.Nonempty
    · obtain ⟨i, h, hm⟩ := exists_max_image lo r hl
      exact ⟨r i, hm, hcross i h⟩
    · by_cases hu : hi.Nonempty
      · obtain ⟨j, _, hm⟩ := exists_min_image hi r hu
        exact ⟨r j, fun i h => (hl ⟨i, h⟩).elim, hm⟩
      · exact ⟨0, fun i h => (hl ⟨i, h⟩).elim, fun j h => (hu ⟨j, h⟩).elim⟩
  obtain ⟨t, hl, hu⟩ := ht
  refine ⟨t, fun i hiD => ?_⟩
  rcases lt_trichotomy (b i) 0 with h | h | h
  · exact (div_le_iff_of_neg h).mp (hl i (mem_filter.mpr ⟨hiD, h⟩))
  · rw [h, mul_zero]
    exact hz i hiD h
  · exact (le_div_iff₀ h).mp (hu i (mem_filter.mpr ⟨hiD, h⟩))

/-!
## Feasible directions

A table of signed increments $`w` is tangent at $`p` here when $`w_{ij}\geq0` wherever $`p_{ij}=0`. We record conservation separately. The balance vector $`B(w)` consists of all row and column sums. A disjoint union distinguishes a source from a destination even when they have the same label. Write $`s w+t z` for entrywise combination.
-/

def Tangent {I J : Type*} (p w : I → J → ℝ) : Prop :=
  ∀ i j, p i j = 0 → 0 ≤ w i j

def balance (w : X → Y → ℝ) : X ⊕ Y → ℝ
  | .inl i => ∑ j, w i j
  | .inr j => ∑ i, w i j

def combine {I J : Type*} (s t : ℝ) (w z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  s * w i j + t * z i j

/-!
**Lemma.** The tangent condition is closed under nonnegative combinations. Balance and cost are linear under arbitrary real combinations.

**Proof.** At a zero entry of $`p` both increments are nonnegative. Multiply by their nonnegative coefficients and add. For the balance identities, distribute the sum in the relevant row or column and extract both coefficients. For the cost, distribute multiplication by each route price and apply the same sum calculation twice.
-/

theorem tangent_combine {I J : Type*} {p w z : I → J → ℝ}
    (hw : Tangent p w) (hz : Tangent p z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tangent p (combine s t w z) :=
  fun i j h => add_nonneg (mul_nonneg hs (hw i j h)) (mul_nonneg ht (hz i j h))

theorem balance_combine (w z : X → Y → ℝ) (s t : ℝ) (k : X ⊕ Y) :
    balance (combine s t w z) k = s * balance w k + t * balance z k := by
  cases k <;> simp only [balance, combine, sum_add_distrib, mul_sum]

theorem cost_combine (c w z : X → Y → ℝ) (s t : ℝ) :
    cost c (combine s t w z) = s * cost c w + t * cost c z := by
  simp only [cost, combine, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-!
**Necessary condition.** If $`p` is optimal and $`w` is tangent with $`B(w)=0`, then $`C_c(w)\geq0`.

**Proof.** For a nonempty table choose $`M` at least one and at least $`-w_{ij}/p_{ij}` at every positive entry. Finiteness guarantees such a choice. Ratios at zero denominators in the formal maximum evaluate to zero and are ignored in the estimate.

Form $`q=p+w/M`. At a positive entry the bound on $`M` implies $`M p_{ij}+w_{ij}\geq0`, so $`q_{ij}\geq0`. At a zero entry tangency alone suffices. Its balances equal those of $`p` because $`w` has zero balances. Optimality and linearity give $`C_c(p)\leq C_c(p)+C_c(w)/M`. Subtract and multiply by $`M>0`. If the table has no cells, the increment bill is the empty sum.
-/

theorem tangent_nonneg (hp : Optimal a b c p) {w : X → Y → ℝ}
    (hw : Tangent p w) (hb : ∀ k, balance w k = 0) :
    0 ≤ cost c w := by
  classical
  by_cases h : (univ : Finset (X × Y)).Nonempty
  · obtain ⟨z, _, hz⟩ := exists_max_image univ
      (fun y : X × Y => -w y.1 y.2 / p y.1 y.2) h
    let M := max 1 (-w z.1 z.2 / p z.1 z.2)
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hq : Plan a b (combine 1 M⁻¹ p w) := by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · rw [combine, one_mul]
        rcases (hp.1.1 i j).eq_or_lt with h0 | h0
        · exact add_nonneg (hp.1.1 i j) (mul_nonneg (inv_pos.mpr hM).le (hw i j h0.symm))
        · have hu : -w i j / p i j ≤ M :=
            (hz (i,j) (mem_univ _)).trans (le_max_right _ _)
          rw [div_le_iff₀ h0] at hu
          apply nonneg_of_mul_nonneg_right _ hM
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hM.ne']
          linarith
      · change balance (combine 1 M⁻¹ p w) (.inl i) = a i
        rw [balance_combine, hb, mul_zero, add_zero, one_mul]
        exact hp.1.2.1 i
      · change balance (combine 1 M⁻¹ p w) (.inr j) = b j
        rw [balance_combine, hb, mul_zero, add_zero, one_mul]
        exact hp.1.2.2 j
    have hle := hp.2 _ hq
    rw [cost_combine, one_mul] at hle
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ M⁻¹ * cost c w) (inv_pos.mpr hM)
  · have h0 : ∀ i j, w i j = 0 := fun i j => (h ⟨(i,j), mem_univ _⟩).elim
    simp [cost, h0]

/-!
# 10. Eliminating the balance constraints

## What a price change buys

Collect both sets of prices into one vector $`u` on the disjoint union. The reduced bill $`R_u(w)` uses the price table $`c_{ij}-u_i-u_j`, with the first price indexed by a source and the second by a destination. This is defined even on signed increments changing the margins.
-/

def reduced (c : X → Y → ℝ) (u : X ⊕ Y → ℝ) (w : X → Y → ℝ) : ℝ :=
  cost (fun i j => c i j - (u (.inl i) + u (.inr j))) w

/-!
**Price update.** Increasing price $`u_k` by $`t` changes $`R_u(w)` by $`-tB(w)_k`.

**Proof.** For a source only its row receives the subtraction of $`t`. The change in the bill is minus $`t` times the sum in that row. For a destination exchange the two sums and perform the same calculation on its column.
-/

theorem change_price [DecidableEq X] [DecidableEq Y]
    (c w : X → Y → ℝ) (u : X ⊕ Y → ℝ) (k : X ⊕ Y) (t : ℝ) :
    reduced c (fun l => u l + if l = k then t else 0) w =
      reduced c u w - t * balance w k := by
  cases k with
  | inl i =>
    have he : ∀ x y, c x y -
        ((u (.inl x) + (if Sum.inl (β := Y) x = .inl i then t else 0)) +
          (u (.inr y) + (if Sum.inr (α := X) y = .inl i then t else 0))) =
        c x y - (u (.inl x) + u (.inr y)) - (if x = i then t else 0) := by
      intro x y
      simp
      ring
    unfold reduced cost
    simp only [he, mul_sub, sum_sub_distrib]
    congr 1
    simp [balance, mul_comm, mul_sum]
  | inr j =>
    have he : ∀ x y, c x y -
        ((u (.inl x) + (if Sum.inl (β := Y) x = .inr j then t else 0)) +
          (u (.inr y) + (if Sum.inr (α := X) y = .inr j then t else 0))) =
        c x y - (u (.inl x) + u (.inr y)) - (if y = j then t else 0) := by
      intro x y
      simp
      ring
    unfold reduced cost
    simp only [he, mul_sub, sum_sub_distrib]
    congr 1
    rw [sum_comm]
    simp [balance, mul_comm, mul_sum]


/-!
## The induction that constructs prices

**Elimination theorem.** Fix an optimal table $`p`, a finite set of coordinates $`S`, and a finite family $`D` of tangent increments balanced outside $`S`. There are endpoint prices $`u` such that $`R_u(w)\geq0` for every $`w\in D`.

**Proof.** Induct on $`S`, keeping the family arbitrary. When $`S` is empty every increment is balanced. Choose zero prices and use the necessary condition for optimality.

For the step write the coordinate set as $`S\cup\{k\}` with $`k` new. Put $`b(w)=B(w)_k`. Keep the members of $`D` with $`b(w)=0`. For each pair $`x,y` with $`b(x)<0<b(y)` add the increment

$$`z=b(y)x+(-b(x))y.`

Both coefficients are positive, hence $`z` is tangent. Its balance at $`k` vanishes because the two products cancel. All coordinates outside the original set remain balanced by linearity. The resulting finite family is balanced outside $`S`.

Apply the induction hypothesis to this new family and call the resulting prices $`u`. Write $`g(w)=R_u(w)`. The retained increments give $`g(w)\geq0` when $`b(w)=0`. Each pair gives $`0\leq R_u(z)=b(y)g(x)+(-b(x))g(y)`. These are precisely the hypotheses of the interval lemma. Take its $`t` and increase price $`k` by $`t`. By the price update the new bill on every original increment is $`g(w)-tb(w)\geq0`. This is why the induction had to accept a changing family.

The number of pairs formed in one elimination step may be large. The proof offers no guarantee of efficiency on large networks.
-/

theorem eliminate_prices (hp : Optimal a b c p) (S : Finset (X ⊕ Y))
    (D : Finset (X → Y → ℝ)) (ht : ∀ w ∈ D, Tangent p w)
    (hb : ∀ w ∈ D, ∀ k ∉ S, balance w k = 0) :
    ∃ u : X ⊕ Y → ℝ, ∀ w ∈ D, 0 ≤ reduced c u w := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun _ => 0, fun w hw => ?_⟩
    simpa [reduced] using tangent_nonneg hp (ht w hw) (fun k => hb w hw k (by simp))
  | @insert k S hk ih =>
    let b₀ := fun w : X → Y → ℝ => balance w k
    let Z₀ := D.filter (fun w => b₀ w = 0)
    let L := D.filter (fun w => b₀ w < 0)
    let H := D.filter (fun w => 0 < b₀ w)
    let pair := fun v : (X → Y → ℝ) × (X → Y → ℝ) =>
      combine (b₀ v.2) (-b₀ v.1) v.1 v.2
    let E := Z₀ ∪ (L ×ˢ H).image pair
    have ht' : ∀ w ∈ E, Tangent p w := by
      intro w hw
      rcases mem_union.mp hw with hz | he
      · exact ht w (mem_filter.mp hz).1
      · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        obtain ⟨hxD, hx'⟩ := mem_filter.mp hx
        obtain ⟨hyD, hy'⟩ := mem_filter.mp hy
        exact tangent_combine (ht x hxD) (ht y hyD) hy'.le (neg_nonneg.mpr hx'.le)
    have hb' : ∀ w ∈ E, ∀ l ∉ S, balance w l = 0 := by
      intro w hw l hl
      rcases mem_union.mp hw with hz | he
      · obtain ⟨hwD, hw'⟩ := mem_filter.mp hz
        by_cases heq : l = k
        · subst l
          exact hw'
        · exact hb w hwD l (by simp [heq, hl])
      · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp he
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        change balance (combine (b₀ y) (-b₀ x) x y) l = 0
        rw [balance_combine]
        by_cases heq : l = k
        · subst l
          unfold b₀
          ring
        · have hls : l ∉ insert k S := by simp [heq, hl]
          rw [hb x (mem_filter.mp hx).1 l hls, hb y (mem_filter.mp hy).1 l hls]
          ring
    obtain ⟨u, hu⟩ := ih E ht' hb'
    have hz : ∀ w ∈ D, b₀ w = 0 → 0 ≤ reduced c u w :=
      fun w hw h => hu w (mem_union_left _ (mem_filter.mpr ⟨hw, h⟩))
    have hc : ∀ x ∈ D, ∀ y ∈ D, b₀ x < 0 → 0 < b₀ y →
        0 ≤ b₀ y * reduced c u x + (-b₀ x) * reduced c u y := by
      intro x hx y hy hx' hy'
      have hxy : (x,y) ∈ L ×ˢ H :=
        mem_product.mpr ⟨mem_filter.mpr ⟨hx, hx'⟩, mem_filter.mpr ⟨hy, hy'⟩⟩
      have hv := hu _ (mem_union_right _ (mem_image_of_mem pair hxy))
      simpa only [reduced, pair, cost_combine] using hv
    obtain ⟨t, h⟩ := slope_choice D b₀ (reduced c u) hz hc
    refine ⟨fun l => u l + if l = k then t else 0, fun w hw => ?_⟩
    rw [change_price]
    exact sub_nonneg.mpr (h w hw)

/-!
## Testing one cell in both directions

A pulse of size $`t` at $`(i,j)` is the increment that is zero everywhere else.
-/

def pulse {I J : Type*} [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) (t : ℝ) (x : I) (y : J) : ℝ :=
  if x = i then if y = j then t else 0 else 0

/-!
**Lemma.** A pulse is tangent if its size is nonnegative whenever the selected cell is empty. Its bill is $`t c_{ij}`.

**Proof.** Off the chosen cell tangency follows from $`0\geq0`. At the selected cell it is the stated sign condition. All terms of the bill vanish except the selected one, which contributes the claimed product.
-/

theorem pulse_tangent {I J : Type*} [DecidableEq I] [DecidableEq J]
    {p : I → J → ℝ} (i : I) (j : J) (t : ℝ) (h : p i j = 0 → 0 ≤ t) :
    Tangent p (pulse i j t) := by
  intro x y hxy
  unfold pulse
  split
  · next hx =>
      split
      · next hy =>
          subst x
          subst y
          exact h hxy
      · exact le_rfl
  · exact le_rfl

theorem pulse_cost [DecidableEq X] [DecidableEq Y]
    (i : X) (j : Y) (t : ℝ) (c : X → Y → ℝ) :
    cost c (pulse i j t) = t * c i j := by
  simp [cost, pulse, ite_mul]

/-!
**Theorem.** Every optimal table admits feasible prices tight on every used route.

**Proof.** Take all coordinates in the elimination theorem. Include a unit pulse at every cell and a negative unit pulse at every used cell. All are tangent. Nonnegativity of the reduced bill on each positive pulse gives $`u_i+v_j\leq c_{ij}`. At a used cell the negative pulse gives the reverse inequality. The same price pair works simultaneously on every route.
-/

theorem tight_prices (hp : Optimal a b c p) :
    ∃ u : X → ℝ, ∃ v : Y → ℝ, Feasible c u v ∧
      ∀ i j, p i j ≠ 0 → c i j = u i + v j := by
  classical
  let E := (univ : Finset (X × Y))
  let A := fun z : X × Y => pulse z.1 z.2 1
  let B := fun z : X × Y => pulse z.1 z.2 (-1)
  let U := E.filter (fun z => p z.1 z.2 ≠ 0)
  let D := (E.image A) ∪ (U.image B)
  have ht : ∀ w ∈ D, Tangent p w := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨z, _, rfl⟩ := mem_image.mp h
      exact pulse_tangent _ _ _ (fun _ => zero_le_one)
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      exact pulse_tangent _ _ _ (fun e => ((mem_filter.mp hz).2 e).elim)
  obtain ⟨u, hu⟩ := eliminate_prices hp univ D ht (by simp)
  have hle : ∀ i j, u (.inl i) + u (.inr j) ≤ c i j := by
    intro i j
    have h := hu _ (mem_union_left _ (mem_image_of_mem A (mem_univ (i,j))))
    simpa only [A, reduced, pulse_cost, one_mul, sub_nonneg] using h
  refine ⟨fun i => u (.inl i), fun j => u (.inr j), hle, ?_⟩
  intro i j hij
  have hz : (i,j) ∈ U := mem_filter.mpr ⟨mem_univ _, hij⟩
  have h := hu _ (mem_union_right _ (mem_image_of_mem B hz))
  simp only [B, reduced, pulse_cost, neg_one_mul] at h
  linarith [hle i j]

/-!
## Dual attainment

**Finite strong duality.** For any two finite laws the maximum feasible revenue equals the minimum bill, and both extrema are attained.

**Proof.** Choose a primal optimizer by compactness. Obtain tight prices from the preceding construction. By complementary slackness their revenue equals the optimal bill, hence the transport value. Every other feasible price pair has revenue at most this bill by weak duality.
-/

theorem finite_strong_duality (ha : Law a) (hb : Law b) (c : X → Y → ℝ) :
    ∃ u : X → ℝ, ∃ v : Y → ℝ, Feasible c u v ∧
      dual a b u v = transport c a b ∧
      ∀ x y, Feasible c x y → dual a b x y ≤ dual a b u v := by
  obtain ⟨p, hp⟩ := optimal_exists ha hb c
  obtain ⟨u, v, hf, ht⟩ := tight_prices hp
  have he := (slackness hp.1 hf).mpr ht
  refine ⟨u, v, hf, he.symm.trans (transport_eq hp).symm, fun x y h => ?_⟩
  exact (weak_duality hp.1 h).trans_eq he

/-!
**Exercise.** Drop the unit mass condition but keep a particular feasible table. Characterize its optimality by a finite list of price checks.

**Solution.** A feasible pair of prices tight on every used cell suffices by the certificate theorem. Conversely the tangent argument needs only feasibility and optimality of this table. Apply it to get tight prices without invoking any probability normalization. A zero margin does not require deleting a site before the argument.
-/

theorem optimal_iff_prices (hp : Plan a b p) :
    Optimal a b c p ↔ ∃ u : X → ℝ, ∃ v : Y → ℝ,
      Feasible c u v ∧ ∀ i j, p i j ≠ 0 → c i j = u i + v j := by
  constructor
  · exact tight_prices
  · rintro ⟨u, v, hf, ht⟩
    exact certify hp hf ht


/-!
# 11. A single potential on a metric space

## Folding the two prices together

On a shared finite space let $`f` have zero diagonal and satisfy the triangle inequality. For any feasible prices $`u,v` define

$$`w_i=\min_j(f_{ij}-v_j).`

**Envelope lemma.** The differences satisfy $`w_i-w_k\leq f_{ik}`, and the revenue of $`w,-w` is at least the revenue of $`u,v`.

**Proof.** For each $`k` choose a minimizing index $`j(k)`. Use that index in the minimum for $`i` and apply the triangle inequality. This gives $`w_i\leq f_{ik}+f_{k,j(k)}-v_{j(k)}=f_{ik}+w_k`. Feasibility gives $`u_i\leq w_i` and the diagonal competitor gives $`w_i\leq-v_i`. Multiply the first inequality by the source masses and the second, after negation, by the destination masses. Summation proves the revenue comparison.
-/

theorem envelope {a' : X → ℝ} {f : X → X → ℝ} {u v : X → ℝ}
    (ha : Law a) (ha' : Law a') (hf : Feasible f u v)
    (hz : ∀ i, f i i = 0) (ht : ∀ i j k, f i k ≤ f i j + f j k) :
    ∃ w : X → ℝ, (∀ i j, w i - w j ≤ f i j) ∧
      dual a a' u v ≤ dual a a' w (fun j => -w j) := by
  classical
  have hmin : ∀ i : X, ∃ j : X, ∀ k, f i j - v j ≤ f i k - v k := by
    intro i
    obtain ⟨j, _, h⟩ := exists_min_image univ (fun k => f i k - v k)
      ⟨i, mem_univ i⟩
    exact ⟨j, fun k => h k (mem_univ k)⟩
  choose j hj using hmin
  let w := fun i => f i (j i) - v (j i)
  refine ⟨w, ?_, ?_⟩
  · intro i k
    unfold w
    linarith [hj i (j k), ht i k (j k)]
  · unfold dual
    apply add_le_add
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (ha.1 i)
      unfold w
      linarith [hf i (j i)]
    · apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (ha'.1 i)
      unfold w
      linarith [hj i i, hz i]

/-!
**Finite Kantorovich–Rubinstein formula, attainment.** Suppose in addition that $`f` is symmetric. There is a vector $`w` with $`|w_i-w_j|\leq f_{ij}` such that

$$`\sum_i(a_i-a'_i)w_i=T_f(a,a').`

**Proof.** Start with maximizing endpoint prices from finite strong duality. Take the envelope just constructed. Its difference bound in both orders and symmetry yield the absolute bound. The envelope pair is feasible and its revenue cannot decrease, so its revenue still equals the maximum. Combine the two sums of its revenue to obtain the formula. Distinct sites are allowed to have distance zero.
-/

theorem kantorovich_rubinstein {a' : X → ℝ} {f : X → X → ℝ}
    (ha : Law a) (ha' : Law a') (hz : ∀ i, f i i = 0)
    (hs : ∀ i j, f i j = f j i) (ht : ∀ i j k, f i k ≤ f i j + f j k) :
    ∃ w : X → ℝ, (∀ i j, |w i - w j| ≤ f i j) ∧
      (∑ i, (a i - a' i) * w i) = transport f a a' := by
  obtain ⟨u, v, hf, he, hmax⟩ := finite_strong_duality ha ha' f
  obtain ⟨w, hw, hle⟩ := envelope ha ha' hf hz ht
  refine ⟨w, fun i j => ?_, ?_⟩
  · rw [abs_le]
    exact ⟨by linarith [hw j i, hs i j], hw i j⟩
  · have hfe : Feasible f w (fun j => -w j) := by
      intro i j
      rw [← sub_eq_add_neg]
      exact hw i j
    have h := le_antisymm (hmax _ _ hfe) hle
    rw [← he, ← h]
    simp [dual, add_mul, sum_add_distrib, sub_eq_add_neg]

/-!
**Exercise.** Show that no other vector obeying the absolute bound can give a larger signed difference of expectations.

**Solution.** Its one-sided difference bound makes $`w,-w` a feasible dual pair. Apply weak duality to a primal optimizer, identify its bill with the transport value and combine the two revenue sums. Together with attainment, this proves that the transport value is the maximum over the entire class of these test functions.
-/

theorem lipschitz_bound {a' : X → ℝ} {f : X → X → ℝ} {w : X → ℝ}
    (ha : Law a) (ha' : Law a') (hw : ∀ i j, |w i - w j| ≤ f i j) :
    (∑ i, (a i - a' i) * w i) ≤ transport f a a' := by
  obtain ⟨p, hp⟩ := optimal_exists ha ha' f
  have hf : Feasible f w (fun i => -w i) := by
    intro i j
    rw [← sub_eq_add_neg]
    exact (abs_le.mp (hw i j)).2
  rw [transport_eq hp]
  simpa [dual, add_mul, sum_add_distrib, sub_eq_add_neg] using weak_duality hp.1 hf

/-!
## Research seminar and further reading

For the computational context read Gabriel Peyré and Marco Cuturi, [Computational Optimal Transport](https://arxiv.org/abs/1803.00567). Compare the exact unregularized dual gap here with the objectives used for entropy-regularized transport. Which costs would need to be recomputed to certify the unregularized problem? Continuous transport maps, regularity and curvature lie beyond the finite model.
-/

end OptimalTransport
end
