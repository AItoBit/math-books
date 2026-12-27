-- Adapted and expanded from the third-year Lean formalizations in AItoBit/mathematics
-- at 18864285e68a6fa27bd9a294659cf79518f14324, Apache-2.0.
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathBooks.Operations

/-!
# Operations Research

A depot has a candidate shipping plan and a rival bids one dollar less. Can we tell
which proposal is optimal without enumerating every possible shipment?
In Chapter 4 the depot ships ten units. One route costs five dollars per
unit, but avoiding that route saves just four. The difference comes from
the other three shipments that must change to keep the orders balanced.
We shall use that dependence to rule out every bid below 27 dollars.

For a minimum, look for a floor on the cost of every rival. For a maximum,
look for a ceiling on the reward. A feasible plan meeting that bound is
an optimality certificate together with the argument proving the bound.
Uniqueness requires one more question. What does a tie force?

Reading routes. For optimization follow Chapters 1 through 6. For uncertainty take
1, 7, 8, 9 and 10. For a workshop on certificates compare the equality tests in
2, 4, 5 and 9. Try to produce both a feasible decision and a bound on every rival.

For a graphical introduction, take Chapters 11 and 12 immediately after Chapter 2.
Chapter 13 explores what an optimality certificate tells us when prices change.
Draw the constraint lines first, then compare your argument with the algebraic one.

Prerequisites. We use algebra, inequalities, finite sums and induction. Plans have
real-valued costs unless stated otherwise. A feasible plan satisfies every constraint.
An optimum is a feasible plan at least as good as every feasible rival. Maximize
rewards and minimize costs. Keep this direction in view when reading the inequalities.

## 1. Decisions under measurement error

Two bids can be close for two different reasons. Our instruments may
blur their rewards, or we may have stopped searching too soon. We start
with exact optimization of an imperfect forecast.

A decision is an element of a set D. Write F(y) for the claim that y
satisfies all constraints. Write m(y) for its forecast reward and r(y)
for its true reward. A model maximizer x must satisfy F(x) and beat or
tie every feasible y on the forecast. We need an error guarantee at
every such y, including the selected x. The inequality |r(y) − m(y)| ≤ ε
means that r(y) lies between m(y) − ε and m(y) + ε, inclusive.

In the formal statements, a colon assigns a type. The arrow D → ℝ
describes a real score and D → Prop describes a condition on decisions.
Read ∀ y, F y → ... as an instruction to choose any feasible rival.
A conjunction joins obligations. An equivalence requires both directions.

Theorem. If x maximizes the forecast and every feasible decision has
absolute forecast error at most ε, no feasible rival earns more than
the true reward of x plus twice ε.

Proof. For any feasible y increase its model score by ε to bound its true reward
above. Optimality lets us replace the model score at y by the one at x. Finally
the latter is at most the true reward at x plus another ε. Both comparisons matter.
-/

theorem reward_error {D : Type*} (F : D → Prop) (model actual : D → ℝ)
    (ε : ℝ) (err : ∀ y, F y → |actual y - model y| ≤ ε)
    (x : D) (hx : F x) (opt : ∀ y, F y → model y ≤ model x) :
    ∀ y, F y → actual y ≤ actual x + 2 * ε := by
  intro y hy
  linarith [(abs_le.mp (err y hy)).2, (abs_le.mp (err x hx)).1, opt y hy]

/-!
Exercise. Verify both error bounds, the model tie and the reward gap of twice ε
for two actual rewards −ε and ε with both model scores zero and ε nonnegative.

Hint. Put the true rewards at opposite ends of one forecast interval.

Solution. Both scores are zero. Award one decision −ε and the other ε.
Both errors have magnitude ε. Picking the first decision loses exactly twice ε.
-/

theorem error_attained {ε : ℝ} (h : 0 ≤ ε) :
    |(-ε) - 0| ≤ ε ∧ |ε - 0| ≤ ε ∧ (0 : ℝ) ≤ 0 ∧ ε - (-ε) = 2 * ε := by
  simp [abs_of_nonneg h]
  ring

/-!
Theorem. Suppose every feasible forecast exceeds the selected
forecast by at most δ, meaning m(y) ≤ m(x) + δ. Under the same error
guarantee the true loss against any rival is at most δ + 2ε.

Proof. Follow the three comparisons in order. The true rival reward
is at most m(y) + ε, then at most m(x) + δ + ε, and finally at most
r(x) + ε + δ + ε. The search allowance enters once.
-/

theorem inexact_reward_bound {D : Type*} (F : D → Prop)
    (m r : D → ℝ) (ε δ : ℝ) (err : ∀ y, F y → |r y - m y| ≤ ε)
    (x : D) (hx : F x) (near : ∀ y, F y → m y ≤ m x + δ) :
    ∀ y, F y → r y ≤ r x + δ + 2 * ε := by
  intro y hy
  linarith only [(abs_le.mp (err y hy)).2, (abs_le.mp (err x hx)).1, near y hy]

/-!
Workshop. A contract requires a strict preference between two feasible
bids. Each forecast has absolute error at most ε. Prove that a forecast
lead strictly larger than 2ε guarantees the same strict ranking.

Hint. Compare the lower endpoint of the leader with the upper endpoint
of the rival. Decide what happens if the endpoints touch.

Solution. Write a and b for the forecasts with a ahead. The true leader
earns at least a − ε, strictly above b + ε, the largest possible rival
reward. At equality the two rewards can coincide. For forecasts 2 and
0 with tolerance 1, both true rewards may equal 1.

Scope. All comparisons require a common feasible set and deterministic
error limits. The pairwise test permits ties in the true scores at the
threshold. It says nothing about a decision omitted from the model.
-/

theorem robust_ranking {a b x y ε : ℝ} (hx : |x - a| ≤ ε)
    (hy : |y - b| ≤ ε) (lead : 2 * ε < a - b) : y < x := by
  linarith only [(abs_le.mp hx).1, (abs_le.mp hy).2, lead]

theorem touching_intervals :
    |(1 : ℝ) - 2| ≤ 1 ∧ |(1 : ℝ) - 0| ≤ 1 ∧ (2 : ℝ) - 0 = 2 * 1 := by
  norm_num

/-!
## 2. A production bound and its price

A workshop makes x small kits and y large ones. Treat these quantities
as nonnegative rates. One small kit uses two hours of cutting and one of
assembly. One large kit reverses the requirements. Eight hours of cutting
and seven of assembly give the constraints 2x + y ≤ 8 and x + 2y ≤ 7.
Revenue is 5x + 4y.

Suppose we price an hour of cutting at u and an hour of assembly at v.
If both prices are nonnegative, the available hours are worth at most
8u + 7v when used. If 2u + v ≥ 5 and u + 2v ≥ 4, every kit consumes
resources worth at least its revenue. We can then bound revenue by the
price of all available time. To make both comparisons exact, try solving
the two price inequalities as equalities. Subtract the second from the
first to get u − v = 1. Substitution gives v = 1, hence u = 2.
These two prices will play the role of a dual certificate.

Lemma. The unused capacity, or slack, is exactly the nonnegative amount that turns
an inequality into an equality.

Proof. Given a ≤ b, take s = b − a. Conversely a + s = b with nonnegative s implies a ≤ b.
-/

theorem slack_equivalence (a b : ℝ) :
    a ≤ b ↔ ∃ s : ℝ, 0 ≤ s ∧ a + s = b := by
  constructor
  · intro h
    exact ⟨b - a, sub_nonneg.mpr h, by ring⟩
  · rintro ⟨s, hs, he⟩
    linarith

/-!
Theorem. The revenue is at most 23 even if negative production were allowed.
Only (3,2) attains 23, and this plan has nonnegative outputs.

Proof. Twice the first constraint plus the second gives 5x + 4y ≤ 23. Equality
forces both slacks to vanish because their prices are positive. Subtract the
two equalities to get x − y = 1, then substitute to obtain y = 2. The proposed
plan is nonnegative, meets both bounds and earns 23.
-/

theorem kit_bound {x y : ℝ} (a : 2*x + y ≤ 8) (b : x + 2*y ≤ 7) :
    5*x + 4*y ≤ 23 ∧ (5*x + 4*y = 23 → x = 3 ∧ y = 2) := by
  constructor
  · linarith
  · intro h
    constructor <;> linarith

theorem kit_plan :
    (0:ℝ) ≤ 3 ∧ (0:ℝ) ≤ 2 ∧ (2:ℝ)*3 + 2 = 8 ∧
    (3:ℝ) + 2*2 = 7 ∧ (5:ℝ)*3 + 4*2 = 23 := by norm_num

/-!
Workshop. Raise the first capacity by δ. Prove that the same prices certify
an optimum whenever −9/2 ≤ δ ≤ 6.

Hint. Keep both constraints tight and solve again.

Solution. The intersection moves to (3 + 2δ/3, 2 − δ/3), nonnegative for δ between
−9/2 and 6. Revenue there is 23 + 2δ. The old weighted sum gives this very upper
bound for all rivals, so the first resource is worth two per extra unit on this interval.

At either endpoint one output becomes zero. Beyond it the intersection
leaves the first quadrant, so the same reasoning cannot prove attainment.
-/

theorem kit_price (δ : ℝ) (lo : -(9/2) ≤ δ) (hi : δ ≤ 6) :
    let x := 3 + 2*δ/3
    let y := 2 - δ/3
    0 ≤ x ∧ 0 ≤ y ∧ 2*x + y = 8 + δ ∧ x + 2*y = 7 ∧ 5*x + 4*y = 23 + 2*δ ∧
    ∀ u v : ℝ, 2*u + v ≤ 8 + δ → u + 2*v ≤ 7 → 5*u + 4*v ≤ 23 + 2*δ := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring, by ring, by ring, ?_⟩
  intro u v ha hb
  linarith

/-!
A linear program has a linear score and linear constraints. Let R be
the finite set of resources and P the finite set of products. For one
unit of product j, write Aᵢⱼ for the use of resource i and cⱼ for revenue.
Let bᵢ be its capacity and pᵢ its price. The production plan x is called
primal feasible when each xⱼ is nonnegative and total use fits each
capacity. A price list is dual feasible when each pᵢ is nonnegative and
the priced inputs cover each product's revenue. Minimizing the priced
capacity over these price lists is the dual problem.

Theorem. Weak duality holds for any finite numbers of resources and
products. Every primal feasible revenue is at most the cost of every
dual feasible price list.

Proof. Multiply the price test for product j by xⱼ and sum over products.
The middle expression assigns pᵢ Aᵢⱼ xⱼ to each pair of indices. Sum this
rectangle by resource instead. The total for resource i is pᵢ times its
use, which is at most pᵢ bᵢ. Summing those bounds completes the proof.
Both sign conditions matter when multiplying an inequality.
-/

theorem finite_weak_duality {R P : Type*} [Fintype R] [Fintype P]
    (A : R → P → ℝ) (b p : R → ℝ) (c x : P → ℝ)
    (hx : ∀ j, 0 ≤ x j) (hp : ∀ i, 0 ≤ p i)
    (cap : ∀ i, (∑ j, A i j * x j) ≤ b i)
    (cover : ∀ j, c j ≤ ∑ i, p i * A i j) :
    (∑ j, c j * x j) ≤ ∑ i, p i * b i := by
  calc
    _ ≤ ∑ j, (∑ i, p i * A i j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cover j) (hx j)
    _ = ∑ i, p i * (∑ j, A i j * x j) := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cap i) (hp i)

/-!
Exercise. For the kits, identify precisely how each unused hour reduces
revenue. Does any feasible plan leave cutting time unused and still earn 23?

Hint. Subtract the weighted consumption from the weighted capacity.

Solution. The revenue shortfall is twice the unused cutting time plus
the unused assembly time. Positive cutting slack alone gives a strictly
positive shortfall. In particular a zero shortfall forces both slacks
to be zero, the equality test used earlier.

Scope. Weak duality proves a bound for any feasible pair of plans and
prices. It does not construct an optimal pair. The exact two-price
sensitivity formula applies only on the stated capacity interval.
-/

theorem kit_gap (x y : ℝ) :
    23 - (5*x + 4*y) = 2*(8 - (2*x + y)) + (7 - (x + 2*y)) := by ring

theorem unused_cutting {x y : ℝ} (a : 2*x + y < 8) (b : x + 2*y ≤ 7) :
    5*x + 4*y < 23 := by
  linarith [kit_gap x y]

/-!
## 3. Following an edge

Start the kit workshop at zero production. The slack variables have
values 8 and 7. Increasing small kits to t while holding large kits at
zero leaves 8 − 2t and 7 − t hours. The first resource runs out at
t = 4, before the second runs out at t = 7.

A simplex dictionary writes certain variables, called basic, and the
objective in terms of the other variables, called nonbasic. Set all
nonbasic variables to zero to obtain a starting plan. When just one
nonbasic variable grows to t, the basic variables become bᵢ − aᵢt.
Feasibility requires these values to remain nonnegative. Assume the
initial bᵢ are nonnegative. A reduced cost is the coefficient of a
nonbasic variable in the rewritten objective. A positive reduced cost
promises an improvement in a maximization if a positive step is possible.

Theorem. If row r has the smallest ratio bᵣ/aᵣ among positive aᵢ, that ratio gives
a feasible step. Row r reaches zero and no larger step is feasible.

Proof. For positive aᵢ multiply the ratio inequality by aᵢ. For other rows a
nonnegative step can only increase their values. Row r now has zero slack.
Every feasible t satisfies aᵣt ≤ bᵣ, giving the claimed maximality.
-/

variable {I : Type*}

theorem minimum_ratio_step (a b : I → ℝ) (r : I) (hr : 0 < a r)
    (hb : ∀ i, 0 ≤ b i) (hmin : ∀ i, 0 < a i → b r / a r ≤ b i / a i) :
    (∀ i, 0 ≤ b i - a i * (b r / a r)) ∧
    b r - a r * (b r / a r) = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ b i - a i * t) → t ≤ b r / a r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : 0 < a i
    · have hh := (le_div_iff₀ hi).mp (hmin i hi)
      linarith only [hh]
    · have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (div_nonneg (hb r) hr.le)
      linarith only [hh, hb i]
  · rw [mul_div_cancel₀ _ hr.ne', sub_self]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-!
Lemma. If a finite dictionary objective is z plus a sum of nonpositive reduced
costs times nonnegative variables, the objective never exceeds z.

Proof. Each summand is nonpositive, so their sum is nonpositive. Add z.
-/

theorem reduced_cost_bound [Fintype I] (z : ℝ) (c x : I → ℝ)
    (hc : ∀ i, c i ≤ 0) (hx : ∀ i, 0 ≤ x i) :
    z + (∑ i, c i * x i) ≤ z := by
  have h : (∑ i, c i * x i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc i) (hx i)
  linarith

/-!
Exercise. Reverse the calculation for a dual step where slacks are cᵢ + t aᵢ.

Hint. Which sign of aᵢ limits movement now?

Solution. Only negative aᵢ limit the step. Compare cᵢ/(−aᵢ) on those rows.
At a minimizing row the new slack is zero. The other negative rows stay nonnegative
by the ratio comparison, while the remaining rows cannot decrease. The minimizing
row bounds every feasible step above.

A tie in the minimum ratio can bring several rows to zero at once.
A minimum of zero prevents any positive step in this direction.
-/

theorem dual_simplex_ratio_step (a c : I → ℝ) (r : I)
    (ha : a r < 0) (hc : ∀ i, 0 ≤ c i)
    (hmin : ∀ i, a i < 0 → c r / (-a r) ≤ c i / (-a i)) :
    (∀ i, 0 ≤ c i + (c r / (-a r)) * a i) ∧
    c r + (c r / (-a r)) * a r = 0 ∧
    (∀ t : ℝ, (∀ i, 0 ≤ c i + t * a i) → t ≤ c r / (-a r)) := by
  have hr : 0 < -a r := neg_pos.mpr ha
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : a i < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hi)).mp (hmin i hi)
      linarith only [h]
    · exact add_nonneg (hc i) (mul_nonneg (div_nonneg (hc r) hr.le) (le_of_not_gt hi))
  · have hh := div_mul_cancel₀ (c r) hr.ne'
    linarith only [hh]
  · intro t ht
    exact (le_div_iff₀ hr).mpr (by linarith only [ht r])

/-!
Example. Pivot in the kit problem. At four small kits the cutting slack
vanishes, leaving three assembly hours. Exchange the roles of the small
kit variable and the cutting slack. If the cutting slack is s and the
number of large kits is y, the new objective is 20 + 3y/2 − 5s/2 and
the assembly slack is 3 + s/2 − 3y/2. With s fixed at zero the largest
feasible y is two. The resulting plan earns 23.

Proof. Solve 2x + y + s = 8 for x. Substitute x = 4 − (y + s)/2 in
the revenue and in 7 − x − 2y. At s = 0, assembly requires y ≤ 2
and x remains nonnegative through that step. Chapter 2 proves the
global bound that ends this search.
-/

theorem kit_dictionary {x y s : ℝ} (eq : 2*x + y + s = 8) :
    x = 4 - (y+s)/2 ∧ 5*x+4*y = 20 + 3*y/2 - 5*s/2 ∧
    7-x-2*y = 3 + s/2 - 3*y/2 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem kit_second_step (y : ℝ) :
    (0 ≤ y ∧ 0 ≤ 4-y/2 ∧ 0 ≤ 3-3*y/2) ↔ 0 ≤ y ∧ y ≤ 2 := by
  constructor
  · rintro ⟨a, _, b⟩
    exact ⟨a, by linarith⟩
  · rintro ⟨a, b⟩
    exact ⟨a, by linarith, by linarith⟩

/-!
Workshop. Suppose every aᵢ is nonpositive and the reduced cost d is
strictly positive. Show that any target M can be exceeded from an
initial score z without violating a row.

Hint. Choose the step after fixing the target. Allow for M below z.

Solution. Take t to be the larger of zero and (M − z)/d + 1. This is
strictly above (M − z)/d. Multiplying by d gives z + dt > M. Each
aᵢt is nonpositive, so the new row values are at least the old ones.

Scope. These are local tests on one exact dictionary. Unboundedness
uses the assumption that the displayed rows include every restriction
on this step. No assertion about termination of a pivot rule is needed.
-/

theorem improving_ray (a b : I → ℝ) (ha : ∀ i, a i ≤ 0)
    (hb : ∀ i, 0 ≤ b i) (z d : ℝ) (hd : 0 < d) (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ b i - a i * t) ∧ M < z + d*t := by
  let t := max 0 ((M-z)/d + 1)
  have ht : 0 ≤ t := le_max_left _ _
  refine ⟨t, ht, ?_, ?_⟩
  · intro i
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (ha i) ht).trans (hb i))
  · have hs : (M-z)/d + 1 ≤ t := le_max_right _ _
    have hl : (M-z)/d < t := by linarith
    linarith only [(div_lt_iff₀ hd).mp hl]

/-!
## 4. Shipments and networks

Consider two sources and two destinations. Shipping one unit on each of the
four routes costs 2, 5, 4 and 3 respectively in row order. Let the shipments be
a, b, c and d. Row totals are 4 and 6, column totals are 5 and 5.
Every shipment must be nonnegative. The equations count the same ten
units twice. After imposing both rows and the first column, the second
column necessarily receives 4 + 6 − 5 = 5. This is why only three
balance equations appear in the cost identity.

Lemma. Under these balances total cost is 27 + 4b.

Proof. The first row gives a = 4 − b. The first column gives c = 1 + b,
and the second row gives d = 5 − b. Substitution yields the formula.
-/

theorem transport_identity {a b c d : ℝ}
    (r : a + b = 4) (s : c + d = 6) (t : a + c = 5) :
    2*a + 5*b + 4*c + 3*d = 27 + 4*b := by linarith

/-!
Exercise. Exhibit a cheapest feasible plan and certify it against all rivals.

Hint. Avoid the expensive upper-right route.

Solution. Set b to zero. The remaining entries are 4, 1 and 5, which meet
both column demands. Every rival has b nonnegative, so the identity bounds
its cost below by 27. The plan attains that cost.
-/

theorem transport_optimum :
    (4:ℝ) + 0 = 4 ∧ (1:ℝ) + 5 = 6 ∧ (4:ℝ) + 1 = 5 ∧ (0:ℝ) + 5 = 5 ∧
    (2:ℝ)*4 + 5*0 + 4*1 + 3*5 = 27 ∧
    ∀ a b c d : ℝ, 0 ≤ b → a + b = 4 → c + d = 6 → a + c = 5 →
      27 ≤ 2*a + 5*b + 4*c + 3*d := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro a b c d hb r s t
  rw [transport_identity r s t]
  linarith

/-!
What changes if parcels pass through intermediate depots? Represent a
depot by a vertex and an allowed transfer by a directed edge. A walk is
a sequence of transfers, possibly visiting the same vertex twice. Its
cost is the sum of the transfer charges. A potential p assigns one
number to each vertex. Think of p(v) as a proposed lower bound on what
it costs to get from a fixed starting depot to v, with starting value zero.

Theorem. Give each vertex a potential. If each edge cost is at least the potential
increase along it, the cost of a path is at least the difference of endpoint potentials.

Proof. Encode a path by a list of subsequent vertices starting at u. The empty
path costs zero and ends at u. For the first edge add its bound to the inductive
bound for the suffix. The intermediate potential cancels.

In Lean the initial vertex is supplied separately. The empty list means
no transfer. The endpoint operation returns the last listed vertex or,
for the empty list, the initial vertex. The predicate valid records the
price inequalities along the walk.
-/

variable {V : Type*}

noncomputable def pathCost (c : V → V → ℝ) (u : V) : List V → ℝ
  | [] => 0
  | v :: vs => c u v + pathCost c v vs

def valid (c : V → V → ℝ) (p : V → ℝ) (u : V) : List V → Prop
  | [] => True
  | v :: vs => p v - p u ≤ c u v ∧ valid c p v vs

theorem path_bound (c : V → V → ℝ) (p : V → ℝ) (u : V) (vs : List V)
    (h : valid c p u vs) : p (vs.getLastD u) - p u ≤ pathCost c u vs := by
  induction vs generalizing u with
  | nil => simp [pathCost]
  | cons v vs ih =>
    rw [valid] at h
    rw [pathCost, List.getLastD_cons]
    linarith [h.1, ih v h.2]

/-!
Lemma. Under the edge inequalities a closed walk has nonnegative cost.

Proof. Its final and initial potentials coincide. Their difference in
the path bound is zero. In particular a negative cycle prevents any
potential from passing all the tests on that cycle.
-/

theorem closed_walk_bound (c : V → V → ℝ) (p : V → ℝ) (u : V) (vs : List V)
    (h : valid c p u vs) (closed : vs.getLastD u = u) : 0 ≤ pathCost c u vs := by
  have b := path_bound c p u vs h
  rw [closed, sub_self] at b
  exact b

/-!
Workshop. A courier's route attains the potential difference from the
depot to the destination. Compare it with any route ending at the same
destination and satisfying the edge inequalities.

Hint. The proposed route supplies an equality. Use the inequalities
on the rival.

Solution. Replace the proposed cost by the potential difference.
The common endpoint makes this the very difference bounded by the
rival's cost. Thus no tested rival is cheaper.

Scope. Costs may be negative. For a global shortest walk certificate
one needs a feasible proposed walk and the inequalities on every edge
available to a rival. The formal comparison assumes only the endpoint
equality, the stated cost identity and validity along the rival.
-/

theorem path_comparison (c : V → V → ℝ) (p : V → ℝ) (u : V)
    (chosen rival : List V) (same : chosen.getLastD u = rival.getLastD u)
    (tight : pathCost c u chosen = p (chosen.getLastD u) - p u)
    (h : valid c p u rival) : pathCost c u chosen ≤ pathCost c u rival := by
  rw [tight, same]
  exact path_bound c p u rival h

/-!
## 5. Decisions in stages

A route with a deadline has two coordinates of interest, the depot and
the number of remaining moves. Visiting a depot on the last move leaves
different options from visiting it on the first. Dynamic programming
stores the best remaining cost by that smaller description of the past.

Example. A courier must make two moves. The first route costs one now
and seven on the remaining leg. The second costs three now and two on
the remaining leg. Which route minimizes total cost?

Proof. The first move alone favors the first route since 1 < 3.
Working backwards, attach the remaining cost to each possible move.
The first total is 1 + 7 = 8. The second is 3 + 2 = 5. Their minimum
is five, attained only by the route with the more expensive first leg.
-/

theorem two_route_minimum :
    (1 : ℕ) < 3 ∧ (1 : ℕ)+7 = 8 ∧ (3 : ℕ)+2 = 5 ∧
    (3 : ℕ)+2 < 1+7 ∧ min ((1 : ℕ)+7) (3+2) = 5 := by decide

/-!
A state s stores all information needed for future choices. Write step n s t c
when a move from s to t costs c and leaves n further decisions. A trajectory either
stops at zero cost when no decisions remain or takes one move and pays for the tail.
-/

inductive Trajectory {S : Type*} (step : ℕ → S → S → ℕ → Prop) :
    ℕ → S → ℕ → Prop
  | stop (s : S) : Trajectory step 0 s 0
  | advance {n : ℕ} {s t : S} {c tail : ℕ} :
      step n s t c → Trajectory step n t tail → Trajectory step (n + 1) s (c + tail)

/-!
Theorem. A proposed cost function vanishing at the terminal stage and bounded by
the first cost plus the proposed continuation cost for every allowed move gives
a lower bound on every complete trajectory.

Proof. Induct on the trajectory. The terminal assertion is the prescribed zero.
For an advance use the move inequality, then increase the continuation value to
the actual cost of the tail by induction.
-/

theorem bellman_lower_bound {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (lower : ∀ n s t c, step n s t c → value (n + 1) s ≤ c + value n t)
    {n s cost} (path : Trajectory step n s cost) : value n s ≤ cost := by
  induction path with
  | stop s => rw [terminal]
  | @advance n s t c tail edge _ ih =>
    exact (lower n s t c edge).trans (Nat.add_le_add_left ih c)

/-!
Workshop. Show that a tight move at every nonterminal state makes the proposed
values attainable, again assuming zero terminal values.

Hint. Induct on the number of moves with the current state left arbitrary.

Solution. At zero moves stop. Otherwise take a tight move. Apply induction at
its destination and prepend the chosen move. Its equality gives the desired cost.

A local equality selects a move. A local inequality rules out a cheaper
alternative. It is essential to check both.
-/

theorem bellman_attainment {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (value : ℕ → S → ℕ) (terminal : ∀ s, value 0 s = 0)
    (tight : ∀ n s, ∃ t c, step n s t c ∧ value (n + 1) s = c + value n t)
    (n : ℕ) (s : S) : Trajectory step n s (value n s) := by
  induction n generalizing s with
  | zero => rw [terminal]; exact .stop s
  | succ n ih =>
    obtain ⟨t, c, edge, hv⟩ := tight n s
    rw [hv]
    exact .advance edge (ih t)

/-!
Theorem. Any two proposed tables satisfying the terminal, lower bound
and tight move tests assign the same value to every state and horizon.

Proof. Call the tables v and w. Construct a trajectory attaining w.
The lower bound for v implies v ≤ w. Interchange the tables to get
w ≤ v. The choices along the two trajectories need not agree.
-/

theorem bellman_unique {S : Type*} {step : ℕ → S → S → ℕ → Prop}
    (v w : ℕ → S → ℕ)
    (vz : ∀ s, v 0 s = 0) (wz : ∀ s, w 0 s = 0)
    (vl : ∀ n s t c, step n s t c → v (n+1) s ≤ c + v n t)
    (wl : ∀ n s t c, step n s t c → w (n+1) s ≤ c + w n t)
    (vt : ∀ n s, ∃ t c, step n s t c ∧ v (n+1) s = c + v n t)
    (wt : ∀ n s, ∃ t c, step n s t c ∧ w (n+1) s = c + w n t)
    (n : ℕ) (s : S) : v n s = w n s := by
  exact le_antisymm
    (bellman_lower_bound v vz vl (bellman_attainment w wz wt n s))
    (bellman_lower_bound w wz wl (bellman_attainment v vz vt n s))

/-!
Exercise. Each day a rented machine costs either two or five credits,
with all choices available on all days. Determine the minimum cost of n
days, including the case of no rental days.

Hint. Use a single state. Verify a daily inequality and display one tight
choice for every remaining horizon.

Solution. The proposed value 2n starts at zero. Both daily charges are
at least two, so adding either to 2n covers 2(n + 1). Choosing two
makes this exact and therefore constructs a schedule costing 2n.
The trajectory bound excludes every cheaper schedule.

Scope. The example uses a one-element state type called Unit. The
general tests apply to finite horizons and natural costs. They allow
many different states and multiple optimal decisions at a state.
-/

def rentalStep (_ : ℕ) (_ _ : Unit) (c : ℕ) : Prop := c = 2 ∨ c = 5

theorem rental_minimum (n : ℕ) (s : Unit) :
    Trajectory rentalStep n s (2*n) ∧
    ∀ cost, Trajectory rentalStep n s cost → 2*n ≤ cost := by
  let v : ℕ → Unit → ℕ := fun k _ => 2*k
  have vz : ∀ u, v 0 u = 0 := by intro u; rfl
  have vl : ∀ k u t c, rentalStep k u t c → v (k+1) u ≤ c + v k t := by
    intro k u t c h
    change 2*(k+1) ≤ c + 2*k
    unfold rentalStep at h
    rcases h with h | h <;> linarith
  have vt : ∀ k u, ∃ t c, rentalStep k u t c ∧ v (k+1) u = c + v k t := by
    intro k u
    refine ⟨u, 2, Or.inl rfl, ?_⟩
    change 2*(k+1) = 2 + 2*k
    ring
  exact ⟨bellman_attainment v vz vt n s, fun _ path => bellman_lower_bound v vz vl path⟩

/-!
## 6. Switches, exclusions and search

A linear inequality can encode a logical rule once the variables are
restricted to two possible values. A depot may buy a truck only if it
also obtains a permit. The combination truck without permit must be
forbidden, while a permit without a truck remains possible. An entirely
different rule forbids buying both a truck and an exclusive rail contract.

Represent each decision by a Boolean. Its bit is one for true and zero
for false. In a system with continuous variables the bit restriction
must be imposed separately. A value of one half has no such meaning.

Lemma. Requiring a to imply b is equivalent to ordering their bits. Mutual
exclusion is equivalent to the sum of the bits being at most one.

Proof. Of the four possible pairs, only true and false violate the order,
and only two true values violate the sum bound. These are precisely the
forbidden cases for implication and exclusion respectively.
-/

def bit (b : Bool) : ℕ := if b then 1 else 0

theorem contingent_iff (a b : Bool) :
    bit a ≤ bit b ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem mutually_exclusive_iff (a b : Bool) :
    bit a + bit b ≤ 1 ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-!
Exercise. Encode a choice between two rational inequalities using one switch.
Suppose adding M to either right side makes its inequality true.
This is the big M construction. For a model with many possible inputs
the same relaxation must work at all the intended inputs.

Hint. Let the switch and its complement multiply M in opposite rows.

Solution. If the first inequality holds, set the bit to zero. This preserves
the first row and relaxes the second. If the second holds, set the bit to one.
Conversely one of the multipliers is zero, so a feasible switch enforces at
least one original row.
-/

theorem either_or_bigM (lhs₁ rhs₁ lhs₂ rhs₂ M : ℚ)
    (h₁ : lhs₁ ≤ rhs₁ + M) (h₂ : lhs₂ ≤ rhs₂ + M) :
    (lhs₁ ≤ rhs₁ ∨ lhs₂ ≤ rhs₂) ↔
      ∃ y : Bool, lhs₁ ≤ rhs₁ + M * (bit y : ℚ) ∧
        lhs₂ ≤ rhs₂ + M * (1 - (bit y : ℚ)) := by
  constructor
  · rintro (h | h)
    · exact ⟨false, by simpa [bit] using h, by simpa [bit] using h₂⟩
    · exact ⟨true, by simpa [bit] using h₁, by simpa [bit] using h⟩
  · rintro ⟨y, hy₁, hy₂⟩
    cases y
    · exact Or.inl (by simpa [bit] using hy₁)
    · exact Or.inr (by simpa [bit] using hy₂)

/-!
Example. A search heuristic for minimization retains the smaller of its best
cost and the next trial. Appending a trial cannot worsen the result.

Proof. Run through the original list first. Folding the final one-element
list takes a single minimum with the new cost. This is bounded by the previous
best even when the new trial is worse.

The running best feasible cost is called the incumbent. An untried
branch of a search can be ruled out if a lower bound for all its costs
is already at least the incumbent.
-/

def bestSoFar (initial : ℕ) (trials : List ℕ) : ℕ :=
  trials.foldl min initial

theorem bestSoFar_append (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) = min (bestSoFar initial trials) next := by
  simp [bestSoFar, List.foldl_append]

theorem bestSoFar_never_worsens (initial next : ℕ) (trials : List ℕ) :
    bestSoFar initial (trials ++ [next]) ≤ bestSoFar initial trials := by
  rw [bestSoFar_append]
  exact min_le_left _ _

/-!
Theorem. If L is a lower bound on both the initial cost and all the
trial costs, it remains a lower bound on the final incumbent.

Proof. Induct on the list. With no trials the incumbent is the initial
cost. Otherwise both the incumbent and the first trial are at least L,
so their minimum is also at least L. Use that minimum as the new initial
cost and apply the induction hypothesis to the remaining trials.
-/

theorem search_floor (L initial : ℕ) (trials : List ℕ)
    (hi : L ≤ initial) (ht : ∀ t ∈ trials, L ≤ t) :
    L ≤ bestSoFar initial trials := by
  induction trials generalizing initial with
  | nil => exact hi
  | cons a rest ih =>
    change L ≤ bestSoFar (min initial a) rest
    apply ih
    · exact le_min hi (ht a (by simp))
    · intro t h
      exact ht t (by simp [h])

/-!
Workshop. A search has a feasible incumbent k. Every cost in an
unexplored list is at least k. Show that scanning this list cannot
alter the best cost.

Hint. Determine the minimum of k and the first entry.

Solution. The minimum equals k because the entry is at least k.
Repeating the argument by induction discards the entire list, leaving
k. For an empty list this is the definition of the update.

Scope. Pruning preserves the best value here. It can discard alternative
plans that tie at that value. A decreasing list of trial costs alone
does not certify global optimality.
-/

theorem prune_branch (k : ℕ) (trials : List ℕ)
    (ht : ∀ t ∈ trials, k ≤ t) : bestSoFar k trials = k := by
  induction trials with
  | nil => rfl
  | cons a rest ih =>
    change bestSoFar (min k a) rest = k
    rw [min_eq_left (ht a (by simp))]
    exact ih fun t h => ht t (by simp [h])

/-!
## 7. Games and the price of information

A row player wins one unit on matching actions and loses one on a mismatch.
The players act independently. Write p and q for their respective probabilities
of the first action. Both lie between zero and one. For example, the
probability of a first action against a second action is p(1 − q).
The expectation is the sum of each payoff times its probability. This
game is zero sum, so the column player seeks a smaller row payoff.
An equilibrium means neither player benefits by changing alone.

Theorem. The expected reward factors as (2p − 1)(2q − 1). Either player can
force expectation zero by using a fair coin. Thus the fair pair is an equilibrium.

Proof. Add the probabilities of the two matches and subtract those of the two
mismatches. Collect the terms in p and q to get the product. If either factor
vanishes so does the expected reward. In particular with one fair player the
other gains nothing from changing strategy.
-/

noncomputable def gain (p q : ℝ) :=
  p*q + (1-p)*(1-q) - p*(1-q) - (1-p)*q

theorem gain_factor (p q : ℝ) : gain p q = (2*p-1)*(2*q-1) := by
  unfold gain
  ring

theorem fair_pair (p q : ℝ) : gain p (1/2) = 0 ∧ gain (1/2) q = 0 := by
  rw [gain_factor, gain_factor]
  constructor <;> ring

/-!
Exercise. A project pays 6 in good weather and −4 otherwise. Doing nothing
pays zero. Give the investment threshold and bound the advantage of knowing
the weather in advance.

Hint. Write p for the chance of good weather. With perfect information invest
only in good weather.

Solution. The expected project reward is 10p − 4, nonnegative exactly when
p ≥ 2/5. Perfect information pays 6p. This dominates zero since p is nonnegative
and dominates 10p − 4 since p ≤ 1. Its advantage is at most 12/5. Below the
threshold use 6p ≤ 12/5, and above it use 4 − 4p ≤ 12/5.

The value of information compares the best decision after a forecast
with the best decision before learning the outcome. It is the most that
an investor maximizing expected reward would pay for a perfect forecast.
-/

theorem invest_threshold (p : ℝ) :
    0 ≤ 6*p - 4*(1-p) ↔ 2/5 ≤ p := by constructor <;> intro h <;> linarith

theorem information_value (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ 6*p - max 0 (10*p - 4) ∧ 6*p - max 0 (10*p - 4) ≤ 12/5 := by
  rcases le_total 0 (10*p - 4) with h | h
  · rw [max_eq_right h]
    constructor <;> linarith
  · rw [max_eq_left h]
    constructor <;> linarith

/-!
Exercise. Can a biased row strategy guarantee a nonnegative expected
gain against both pure column actions? When is perfect weather
information worth the full 12/5?

Hint. For the game, substitute q = 0 and q = 1. For the project, find
the peak of the two straight pieces of the value function.

Solution. The two game payoffs are 1 − 2p and 2p − 1. Both can be
nonnegative only if p = 1/2, which works against every q. For weather
information, the increasing piece is 6p and the decreasing piece is
4 − 4p. Either equals 12/5 exactly at p = 2/5, the point where the
investor is indifferent without a forecast.

Scope. The algebraic identities also make sense for real arguments
outside the probability interval. Expected gains refer to independent
random choices in the game and a one-period risk-neutral investor in
the project. The two models have different decision makers.
-/

theorem unbiased_security (p : ℝ) :
    (0 ≤ gain p 0 ∧ 0 ≤ gain p 1) ↔ p = 1/2 := by
  rw [gain_factor, gain_factor]
  constructor
  · rintro ⟨h, k⟩
    linarith
  · intro h
    constructor <;> linarith

theorem information_peak (p : ℝ) :
    6*p - max 0 (10*p - 4) = 12/5 ↔ p = 2/5 := by
  rcases le_total 0 (10*p-4) with h | h
  · rw [max_eq_right h]
    constructor <;> intro k <;> linarith
  · rw [max_eq_left h]
    constructor <;> intro k <;> linarith

/-!
## 8. Repeated decisions and state probabilities

A machine is either running or down. Each period a running machine fails
with probability 1/5 and a down machine is repaired with probability 3/5.
The next state depends only on the present state. Such a process is called
a Markov chain. If p is the chance of running now, the next chance is
(4/5)p + (3/5)(1 − p) by conditioning on the current state.

Theorem. The update preserves the unit interval. Its unique fixed point is 3/4,
and after n periods the initial deviation from 3/4 is multiplied by (1/5) to
the power n.

Proof. The update is 3/5 + p/5, between 3/5 and 4/5 for a probability p.
Equating it to p gives 4p = 3. Subtracting 3/4 from the update divides the
previous deviation by five. At zero steps the factor is one. Multiplying it
by another fifth gives the induction step.
-/

noncomputable def running (p : ℝ) := 4/5*p + 3/5*(1-p)

theorem running_probability {p : ℝ} (h : 0 ≤ p) (k : p ≤ 1) :
    0 ≤ running p ∧ running p ≤ 1 := by
  unfold running
  constructor <;> linarith

theorem stationary (p : ℝ) : running p = p ↔ p = 3/4 := by
  unfold running
  constructor <;> intro h <;> linarith

theorem mixing (p : ℝ) (n : ℕ) :
    running^[n] p - 3/4 = (1/5 : ℝ)^n * (p - 3/4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    unfold running at *
    linear_combination ih / 5

/-!
Workshop. Suppose a controller receives reward r now and discounts a future
bound w by a factor β between zero and one. If every action satisfies
r + βw ≤ v, prove that a two-step policy starting from v earns at most v
including the discounted terminal bound.

Hint. Apply the second inequality inside the first with the correct sign.

Solution. Multiply the second bound by the nonnegative discount and add the
first reward. The combined expression is r₀ + βr₁ + β²w₂. The first
inequality bounds it by v. Only nonnegativity of β is used.

The symbol β² accounts for crossing two time intervals. In particular
the terminal estimate must be multiplied twice before addition.
-/

theorem two_stage_bound {β r₀ r₁ v w₁ w₂ : ℝ} (hβ : 0 ≤ β)
    (a : r₀ + β*w₁ ≤ v) (b : r₁ + β*w₂ ≤ w₁) :
    r₀ + β*r₁ + β^2*w₂ ≤ v := by
  linarith only [a, mul_le_mul_of_nonneg_left b hβ]

/-!
Exercise. Two workshops use identical machines, one initially running
and one initially down. Derive a formula for the difference between
any two initial forecasts after n updates. How much does the initial
state matter after three periods in these two workshops?

Hint. Write the two deviations from stationarity on separate lines.

Solution. Subtract the second deviation from the first. The common
stationary term cancels, leaving the initial difference multiplied
by (1/5)ⁿ. Here the initial difference is one. After three periods
the gap is 1/125, or 0.8 percentage points.

Scope. These results concern a fixed transition rule. The policy
inequality is a separate finite calculation with any nonnegative β.
It gives no conclusion about an infinite stream of rewards.
-/

theorem running_gap (p q : ℝ) (n : ℕ) :
    running^[n] p - running^[n] q = (1/5 : ℝ)^n * (p-q) := by
  linear_combination mixing p n - mixing q n

theorem third_period_gap : running^[3] 1 - running^[3] 0 = 1/125 := by
  rw [running_gap]
  norm_num

/-!
## 9. Inventory and nonlinear costs

Demand is d units per time, each order costs K to place, the purchase price
is c per unit and holding costs h per unit per time. With batch size Q and
instant replenishment, d/Q orders are needed per unit time. Stock falls
linearly from Q to zero, with average Q/2. Define q as the positive square
root of 2dK/h. This is the economic order quantity. To see where it
comes from, compare the cost of placing orders with the cost of
carrying stock. One shrinks as Q grows while the other increases.
Equating them gives dK/Q = hQ/2. Clearing the positive denominator
gives the candidate q. We must still show that no other batch costs less.

The units help check the model. Multiplying d/Q orders per unit time
by K gives a cost rate. Multiplying the average inventory by h gives
another rate, and the purchase rate dc is independent of the batch.
-/

noncomputable def eoqCost (d K c h Q : ℝ) : ℝ :=
  d * K / Q + d * c + h * Q / 2

noncomputable def eoq (d K h : ℝ) : ℝ := Real.sqrt (2 * d * K / h)

/-!
Lemma. For positive d, K, h and Q the excess cost over ordering q is
h(Q − q)²/(2Q).

Proof. The purchase terms cancel. Substitute dK = hq²/2 into both remaining
costs. Multiplying their difference by 2Q gives h times q² + Q² − 2Qq.
Factor the square and divide by the positive 2Q.
-/

theorem eoq_cost_gap {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    eoqCost d K c h Q - eoqCost d K c h (eoq d K h) =
      h * (Q - eoq d K h) ^ 2 / (2 * Q) := by
  let q := eoq d K h
  have hr : 0 < 2 * d * K / h := by positivity
  have hq : 0 < q := Real.sqrt_pos.2 hr
  have hsq : q ^ 2 = 2 * d * K / h := Real.sq_sqrt hr.le
  have hbalance : h * q ^ 2 = 2 * d * K := by
    rw [hsq]
    field_simp
  change eoqCost d K c h Q - eoqCost d K c h q = h * (Q - q) ^ 2 / (2 * Q)
  unfold eoqCost
  field_simp
  linear_combination (Q - q) * hbalance

/-!
Exercise. Prove that q is the unique optimal positive batch, for any unit price.

Hint. Determine when the cost gap can be zero.

Solution. The positive radicand gives q > 0. The denominator is positive
and the square is nonnegative, so the gap
is nonnegative. It vanishes exactly when Q − q is zero because h is positive.
Substituting Q = q also gives equality immediately.

The gap formula gives a second use for the optimum. It measures the
penalty for a supplier's choice of package size.
-/

theorem eoq_unique_optimum {d K h Q : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (hQ : 0 < Q) (c : ℝ) :
    0 < eoq d K h ∧ eoqCost d K c h (eoq d K h) ≤ eoqCost d K c h Q ∧
      (eoqCost d K c h Q = eoqCost d K c h (eoq d K h) ↔ Q = eoq d K h) := by
  refine ⟨Real.sqrt_pos.2 (by positivity : 0 < 2 * d * K / h), ?_⟩
  have hgap := eoq_cost_gap hd hK hh hQ c
  constructor
  · have h : 0 ≤ h * (Q - eoq d K h) ^ 2 / (2 * Q) := by positivity
    linarith
  · constructor
    · intro he
      have hz : h * (Q - eoq d K h) ^ 2 / (2 * Q) = 0 := by linarith
      have hsq : (Q - eoq d K h) ^ 2 = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (by positivity))).resolve_left hh.ne'
      nlinarith
    · intro he
      rw [he]

/-!
Workshop. A supplier permits exactly twice or half the preferred batch.
Which restriction costs more? Express both penalties in terms of h and q.

Hint. Evaluate the gap at Q = 2q and at Q = q/2. Retain the Q in the
denominator when comparing the squared deviations.

Solution. For the larger order the squared deviation is q² and the
denominator is 4q. For the smaller order they are q²/4 and q. Both
penalties equal hq/4. The larger order doubles the holding component
and halves the ordering component, while the smaller reverses these
changes.

Scope. The symmetry relies on positive demand, setup and holding costs,
a continuous batch size, immediate replenishment and no backorders.
There is no quantity discount in the purchase price.
-/

theorem reciprocal_batches {d K h : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hh : 0 < h) (c : ℝ) :
    let q := eoq d K h
    eoqCost d K c h (2*q) - eoqCost d K c h q = h*q/4 ∧
    eoqCost d K c h (q/2) - eoqCost d K c h q = h*q/4 := by
  have hq : 0 < eoq d K h := Real.sqrt_pos.2 (by positivity : 0 < 2 * d * K / h)
  dsimp only
  constructor
  · rw [eoq_cost_gap hd hK hh (by positivity : 0 < 2 * eoq d K h) c]
    field_simp
    <;> ring
  · rw [eoq_cost_gap hd hK hh (by positivity : 0 < eoq d K h / 2) c]
    field_simp
    <;> ring

/-!
## 10. Simulating a single server

A discrete simulation can represent the xth of m equal subintervals of the
unit interval by its midpoint (x + 1/2)/m. The cells are numbered from
zero. A midpoint avoids ambiguous endpoints when the simulator assigns
an observation to a cell. Having selected arrivals and service durations,
we will trace the queue with exact rational timestamps.

Lemma. For a natural index x below m the midpoint lies strictly between
the cell boundaries and strictly below one.

Proof. Since 0 ≤ x < m, m is positive. Divide x < x + 1/2 < x + 1 by
m. The upper endpoint is at most one because x + 1 ≤ m.
-/

def intervalMidpoint (m x : ℕ) : ℚ := ((x : ℚ) + 1 / 2) / m

theorem interval_midpoint_bounds {m x : ℕ} (hx : x < m) :
    (x : ℚ) / m < intervalMidpoint m x ∧
      intervalMidpoint m x < ((x : ℚ) + 1) / m ∧ intervalMidpoint m x < 1 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hx)
  have hxm : (x : ℚ) + 1 ≤ m := by exact_mod_cast hx
  unfold intervalMidpoint
  refine ⟨(div_lt_div_iff_of_pos_right hm).2 (by linarith),
    (div_lt_div_iff_of_pos_right hm).2 (by linarith), ?_⟩
  apply (div_lt_iff₀ hm).2
  linarith

/-!
Service follows arrival order. Once started, a job occupies the only
server until it finishes. If a job is waiting when the server becomes
free, it starts immediately.

Exercise. A customer arrives at time a and the server becomes available at
time b. Check the first-come, first-served start and derive the waiting time.

Hint. Consider which event occurs later.

Solution. Service starts at the maximum of a and b, which is at least both
times. If b ≤ a the wait is zero. Otherwise the wait is b − a. These cases
combine as the positive part of b − a.
-/

theorem fcfs_start_constraints (available arrival : ℚ) :
    arrival ≤ max arrival available ∧ available ≤ max arrival available :=
  ⟨le_max_left _ _, le_max_right _ _⟩

theorem fcfs_wait_identity (available arrival : ℚ) :
    max arrival available - arrival = max 0 (available - arrival) := by
  by_cases h : available ≤ arrival
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring
  · have ha : arrival ≤ available := le_of_not_ge h
    rw [max_eq_right ha, max_eq_right (by linarith)]

/-!
Example. Three customers arrive at 0, 1 and 5. Their service times are 3, 1 and 2.
Starting empty at time zero they finish at 3, 4 and 7, with total waiting time 2.

Proof. The first starts immediately. The second waits from 1 to 3, and the third
finds an idle server at 5. Add each service time to its start and sum the waits.

The server works continuously through time 4, then idles for a single unit
before the last arrival.
-/

theorem server_trace :
    let a := max (0:ℚ) 0
    let b := max 1 (a+3)
    let c := max 5 (b+1)
    a+3 = 3 ∧ b+1 = 4 ∧ c+2 = 7 ∧ a + (b-1) + (c-5) = 2 := by norm_num

/-!
Theorem. Suppose the present arrival time is a, the present waiting
time is w, the service time is s, and the next arrival comes g units
later. The next wait is max(0, w + s − g). This is Lindley's recursion.

Proof. The present job finishes at a + w + s. The next customer arrives
at a + g. Apply the waiting identity to these times, then cancel a.
-/

theorem lindley_step (a w s g : ℚ) :
    max (a+g) (a+w+s) - (a+g) = max 0 (w+s-g) := by
  rw [fcfs_wait_identity]
  have h : a+w+s-(a+g) = w+s-g := by ring
  rw [h]

/-!
Workshop. Compare two queues with the same service and arrival gaps.
If the second currently waits between zero and D units longer than the
first, can this difference grow after the next arrival?

Hint. Subtract the same gap from both workloads, then examine the
effect of replacing negative workloads by zero.

Solution. Write u and v for the two workloads before truncation.
Then u ≤ v ≤ u + D. Taking positive parts preserves their order.
For the upper bound both zero and v are at most max(0,u) + D.
Their maximum satisfies the same bound, proving that the difference
cannot increase. The argument includes either server becoming idle.

Scope. Physical arrivals are ordered and durations are nonnegative.
The underlying algebra holds for all rational timestamps. This is a
deterministic comparison of two traces, without a distributional claim
about stationary waiting times.
-/

theorem wait_stability (w v s g D : ℚ) (lo : w ≤ v) (hi : v ≤ w+D) :
    max 0 (w+s-g) ≤ max 0 (v+s-g) ∧
    max 0 (v+s-g) ≤ max 0 (w+s-g) + D := by
  have a : (0 : ℚ) ≤ max 0 (w+s-g) := le_max_left _ _
  have b : w+s-g ≤ max 0 (w+s-g) := le_max_right _ _
  constructor
  · exact max_le (le_max_left _ _) (le_trans (by linarith : w+s-g ≤ v+s-g)
      (le_max_right _ _))
  · exact max_le (by linarith) (by linarith)

/-!
## 11. Reading a feasible polygon

A point (x,y) represents two nonnegative production amounts. To plot a resource
inequality, draw its equality line through its two intercepts and test which
side contains the origin when the right side is positive. A line through
the origin needs another test point off that line. A constraint is
redundant if removing it leaves the feasible set unchanged. The roof
at a given horizontal position is the largest permitted height.

A straight segment between feasible points stays feasible because each
linear inequality holds at a weighted average of its endpoints. This
property is called convexity. A corner is a point that cannot be
strictly between two distinct feasible points. We first construct the
roof, then use weighted inequalities to locate a profitable corner.

Exercise. Combine x + 3y ≤ 6, 4x + 3y ≤ 12 and 4x + y ≤ 8 in the first
quadrant. Which lines actually form the roof of the feasible region?

Hint. Express the height limit as the smaller of two affine functions.

Solution. The separate intercept pairs are (6,2), (3,4) and (2,8), where
each pair lists the intercept on the horizontal and vertical axes respectively.
All three shaded sides contain the origin. Add eight times the first inequality
and nine times the third, then divide by eleven. The second left side is
at most 120/11, strictly below 12. The two remaining caps cross at
(18/11,16/11). The first is lower to the left of the crossing and the last
is lower to the right. Trace the boundary from (0,0) to (2,0), up the
last line to the crossing, along the first to (0,2), then down to the origin.
-/

theorem half_planes (x y : ℝ) :
    (x+3*y ≤ 6 ↔ y ≤ 2-x/3) ∧ (4*x+3*y ≤ 12 ↔ y ≤ 4-4*x/3) ∧
    (4*x+y ≤ 8 ↔ y ≤ 8-4*x) := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

theorem unused_resource {x y : ℝ} (h : x+3*y ≤ 6) (k : 4*x+y ≤ 8) :
    4*x+3*y ≤ 120/11 ∧ 4*x+3*y < 12 := by constructor <;> linarith

theorem exact_roof (x y : ℝ) :
    (0 ≤ x ∧ 0 ≤ y ∧ x+3*y ≤ 6 ∧ 4*x+3*y ≤ 12 ∧ 4*x+y ≤ 8) ↔
    (0 ≤ x ∧ x ≤ 2 ∧ 0 ≤ y ∧ y ≤ min (2-x/3) (8-4*x)) := by
  rw [le_min_iff]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,by linarith,b,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,c,by linarith,by linarith,by linarith⟩

theorem roof_break (x : ℝ) :
    (2-x/3 ≤ 8-4*x ↔ x ≤ 18/11) ∧
    (2-(18/11)/3 : ℝ) = 16/11 ∧ (8-4*(18/11) : ℝ) = 16/11 := by
  exact ⟨by constructor <;> intro h <;> linarith, by norm_num, by norm_num⟩

/-!
Exercise. Compare the levels 6, 12 and 18 of 2x + 3y. How does their
slope differ from that of the resource line 60x + 40y = 600?

Hint. Solve each equality for the vertical coordinate.

Solution. A level z has height z/3 − 2x/3. The intercepts on the y-axis
are 2, 4 and 6. The corresponding horizontal intercepts are 3, 6 and 9.
Each line falls by two units every three units to the right. The resource
line has height 15 − 3x/2, steeper in absolute value. Join (0,15) to (10,0).
-/

theorem level_line (x y z : ℝ) : 2*x+3*y = z ↔ y = z/3-2*x/3 := by
  constructor <;> intro h <;> linarith

theorem three_levels (x y : ℝ) :
    (2*x+3*y = 6 ↔ y = 2-2*x/3) ∧ (2*x+3*y = 12 ↔ y = 4-2*x/3) ∧
    (2*x+3*y = 18 ↔ y = 6-2*x/3) := by
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> linarith

theorem resource_line (x y : ℝ) :
    (60*x+40*y = 600 ↔ y = 15-3*x/2) ∧ (-3/2 : ℝ) < -2/3 := by
  exact ⟨by constructor <;> intro h <;> linarith, by norm_num⟩

/-!
Theorem. Suppose a feasible point achieves value v. If every feasible
point scores at most v and equality fixes both coordinates, this point
is the unique maximizer.

Proof. Each competitor loses or ties by the upper bound. Any maximizer
must tie because it competes with the proposed point. The equality
condition leaves just one possibility. Conversely that point beats every
competitor by the same upper bound.
-/

def BestPair (F : ℝ → ℝ → Prop) (a b x y : ℝ) : Prop :=
  F x y ∧ ∀ u v, F u v → a*u+b*v ≤ a*x+b*y

theorem best_iff {F : ℝ → ℝ → Prop} {a b s t w : ℝ}
    (att : F s t ∧ a*s+b*t = w)
    (bound : ∀ x y, F x y → a*x+b*y ≤ w ∧ (a*x+b*y = w → x = s ∧ y = t))
    (x y : ℝ) : BestPair F a b x y ↔ x = s ∧ y = t := by
  constructor
  · rintro ⟨h,k⟩
    exact (bound x y h).2 (le_antisymm (bound x y h).1 (att.2 ▸ k s t att.1))
  · rintro ⟨rfl,rfl⟩
    exact ⟨att.1,fun u v h ↦ (bound u v h).1.trans_eq att.2.symm⟩

/-!
Exercise. Maximize 2x + y with y ≤ 10, 2x + 5y ≤ 60,
x + y ≤ 18 and 3x + y ≤ 44. Keep x and y nonnegative.

Hint. Translate the objective line until it touches two constraint lines.

Solution. The last two slopes straddle the objective slope. Their intersection
is (13,5), where the other usages are 5 and 51. Averaging the last two
inequalities bounds 2x + y by 31. The intersection reaches that value.
Both constraints have positive weight, so any slack gives a strict loss.
Solving both as equalities therefore proves uniqueness.
-/

def fourLimitsRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ y ≤ 10 ∧ 2*x+5*y ≤ 60 ∧ x+y ≤ 18 ∧ 3*x+y ≤ 44

theorem fourLimits_candidate : fourLimitsRegion (13) (5) ∧
    (2 : ℝ)*(13)+(1)*(5) = 31 := by
  norm_num [fourLimitsRegion]

theorem fourLimits_certificate (x y : ℝ) (h : fourLimitsRegion x y) :
    (2)*x+(1)*y ≤ 31 ∧ ((2)*x+(1)*y = 31 → x = 13 ∧ y = 5) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem fourLimits_optimum (x y : ℝ) :
    BestPair fourLimitsRegion (2) (1) x y ↔ x = 13 ∧ y = 5 :=
  best_iff fourLimits_candidate fourLimits_certificate x y

/-!
Workshop. Maximize 10x + 20y with −x + 2y ≤ 15, x + y ≤ 12
and 5x + 3y ≤ 45. Does a boundary line with positive slope matter?

Hint. Use the increasing height limit as well as a decreasing one.

Solution. The increasing cap (15+x)/2 meets 12−x at (3,9).
The third usage is 42, so the point is feasible. Multiply the first
inequality by 10/3 and the second by 40/3. Their sum gives exactly the
objective on the left and 210 on the right. Both must be tight in a tie,
fixing x and y. The rising edge really does determine the answer.

The optimal points in these last two problems both happen to have
integer coordinates. This is worth checking before using a solution
on a shop floor.
-/

def risingEdgeRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧  -x+2*y ≤ 15 ∧ x+y ≤ 12 ∧ 5*x+3*y ≤ 45

theorem risingEdge_candidate : risingEdgeRegion (3) (9) ∧
    (10 : ℝ)*(3)+(20)*(9) = 210 := by
  norm_num [risingEdgeRegion]

theorem risingEdge_certificate (x y : ℝ) (h : risingEdgeRegion x y) :
    (10)*x+(20)*y ≤ 210 ∧ ((10)*x+(20)*y = 210 → x = 3 ∧ y = 9) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem risingEdge_optimum (x y : ℝ) :
    BestPair risingEdgeRegion (10) (20) x y ↔ x = 3 ∧ y = 9 :=
  best_iff risingEdge_candidate risingEdge_certificate x y

/-!
Exercise. Maximize the earlier score 2x + 3y under the two effective
roof constraints. Can the redundant row alter the maximizing plan?

Hint. Find positive weights on x + 3y and 4x + y that reproduce the
coefficients of the objective.

Solution. Take weights 10/11 and 3/11. They bound the score by 84/11.
Both must be tight in a tie, forcing the crossing (18/11,16/11).
The crossing is nonnegative, earns 84/11 and passes the redundant
row because its middle usage is 120/11. Thus the same plan wins with
or without that row.

Scope. These certificates optimize over real points. The bound also
applies to integral points, but the crossing cannot be implemented as
a pair of integers. Chapter 12 shows how to repair such a gap.
-/

theorem roof_score {x y : ℝ} (a : x + 3*y ≤ 6) (b : 4*x + y ≤ 8) :
    2*x + 3*y ≤ 84/11 ∧ (2*x + 3*y = 84/11 ↔ x = 18/11 ∧ y = 16/11) := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem roof_witness :
    let x := (18/11 : ℝ)
    let y := (16/11 : ℝ)
    0 ≤ x ∧ 0 ≤ y ∧ x+3*y = 6 ∧ 4*x+3*y < 12 ∧ 4*x+y = 8 ∧
    2*x+3*y = 84/11 := by norm_num

/-!
## 12. Turning capacities into decisions

To build a model, choose the time period first. List one decision per
activity and one constraint per limited resource. A column records all
the inputs required to increase one activity by one unit. A row computes
the use of one resource by all activities. Every term in one row must
have the same physical units. Check the resulting plan twice, first
against the capacities and then against a bound on the profit.

Exercise. Plan daily production of wood and metal windows. The frame
shops allow six wood and four metal frames. The shared glass shop supplies
48 square feet. One wood unit uses six square feet and earns 180 dollars.
One metal unit uses eight and earns 90. Formulate and solve the model.

Hint. Use x and y for wood and metal. Each shop gives one row.

Solution. The two frame rows have coefficients (1,0) and (0,1).
The glass row has coefficients (6,8). Maximize 180x + 90y.
Along the glass line, each extra wood unit displaces 3/4 of a metal
unit and thus gains 112.50 dollars net. At x = 6 this gives y = 3/2.
The score is 1215. Adding 112.50 times the wood limit and 11.25
times the glass limit proves the bound, with equality only there.
-/

def framesRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 6 ∧ y ≤ 4 ∧ 6*x+8*y ≤ 48

theorem frames_candidate : framesRegion (6) (3/2) ∧
    (180 : ℝ)*(6)+(90)*(3/2) = 1215 := by
  norm_num [framesRegion]

theorem frames_certificate (x y : ℝ) (h : framesRegion x y) :
    (180)*x+(90)*y ≤ 1215 ∧ ((180)*x+(90)*y = 1215 → x = 6 ∧ y = 3/2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem frames_optimum (x y : ℝ) :
    BestPair framesRegion (180) (90) x y ↔ x = 6 ∧ y = 3/2 :=
  best_iff frames_candidate frames_certificate x y

/-!
Exercise. Lower the wood margin to 120 dollars. Does the plan change?

Hint. Compare the margin with the 67.50 dollars of displaced output.

Solution. There is still a gain of 52.50 per extra wood unit along
the glass edge. Combine the glass inequality at price 11.25 with the
wood limit at 52.50. Both must bind, giving the same (6,3/2) but a
new profit of 855 dollars.
-/

theorem midPrice_candidate : framesRegion (6) (3/2) ∧
    (120 : ℝ)*(6)+(90)*(3/2) = 855 := by
  norm_num [framesRegion]

theorem midPrice_certificate (x y : ℝ) (h : framesRegion x y) :
    (120)*x+(90)*y ≤ 855 ∧ ((120)*x+(90)*y = 855 → x = 6 ∧ y = 3/2) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem midPrice_optimum (x y : ℝ) :
    BestPair framesRegion (120) (90) x y ↔ x = 6 ∧ y = 3/2 :=
  best_iff midPrice_candidate midPrice_certificate x y

/-!
Exercise. Repeat the analysis with wood returning just 60 dollars.

Hint. Try filling the metal shop first.

Solution. The gain has reversed sign. Charge 10 dollars per unit of
glass and 10 dollars per metal frame. This bounds profit by 520.
The metal and glass equalities give (8/3,4), which obeys the wood
limit and realizes that bound uniquely.
-/

theorem lowPrice_candidate : framesRegion (8/3) (4) ∧
    (60 : ℝ)*(8/3)+(90)*(4) = 520 := by
  norm_num [framesRegion]

theorem lowPrice_certificate (x y : ℝ) (h : framesRegion x y) :
    (60)*x+(90)*y ≤ 520 ∧ ((60)*x+(90)*y = 520 → x = 8/3 ∧ y = 4) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem lowPrice_optimum (x y : ℝ) :
    BestPair framesRegion (60) (90) x y ↔ x = 8/3 ∧ y = 4 :=
  best_iff lowPrice_candidate lowPrice_certificate x y

/-!
Exercise. Restore the original margins but restrict wood to five frames.

Hint. Keep the two original resource prices.

Solution. Wood and glass must still bind if the bound is reached.
Their intersection now has x = 5 and y = 9/4, within the metal cap.
The same weighted sum gives 1102.50 dollars, attained at that point.
-/

def shortShiftRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 5 ∧ y ≤ 4 ∧ 6*x+8*y ≤ 48

theorem shortShift_candidate : shortShiftRegion (5) (9/4) ∧
    (180 : ℝ)*(5)+(90)*(9/4) = 2205/2 := by
  norm_num [shortShiftRegion]

theorem shortShift_certificate (x y : ℝ) (h : shortShiftRegion x y) :
    (180)*x+(90)*y ≤ 2205/2 ∧ ((180)*x+(90)*y = 2205/2 → x = 5 ∧ y = 9/4) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem shortShift_optimum (x y : ℝ) :
    BestPair shortShiftRegion (180) (90) x y ↔ x = 5 ∧ y = 9/4 :=
  best_iff shortShift_candidate shortShift_certificate x y

/-!
Exercise. One lamp uses one frame part and two electrical parts.
A second uses three frame parts and two electrical parts. There are 200
frame parts and 300 electrical parts, with at most 60 lamps of the second
type allowed. Maximize the return x + 2y.

Hint. Divide the electrical row by two before averaging.

Solution. The inequalities x + 3y ≤ 200 and x + y ≤ 150 average to
x + 2y ≤ 175. For equality both must bind. Subtraction gives 2y = 50
and then x = 125. Both outputs are nonnegative and y is below 60.
-/

def fixturesRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+3*y ≤ 200 ∧ 2*x+2*y ≤ 300 ∧ y ≤ 60

theorem fixtures_candidate : fixturesRegion (125) (25) ∧
    (1 : ℝ)*(125)+(2)*(25) = 175 := by
  norm_num [fixturesRegion]

theorem fixtures_certificate (x y : ℝ) (h : fixturesRegion x y) :
    (1)*x+(2)*y ≤ 175 ∧ ((1)*x+(2)*y = 175 → x = 125 ∧ y = 25) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem fixtures_optimum (x y : ℝ) :
    BestPair fixturesRegion (1) (2) x y ↔ x = 125 ∧ y = 25 :=
  best_iff fixtures_candidate fixtures_certificate x y

/-!
Exercise. Two insurance quotas earn 5 and 2 per unit. The first
uses three underwriting and two claims hours. The second uses two
underwriting hours and one administration hour. The capacities are
2400 for underwriting, 1200 for claims and 800 for administration.
Find the unique revenue-maximizing pair of nonnegative quotas.

Hint. Price each hour of underwriting and claims at one unit.

Solution. Adding the first two department inequalities gives
5x + 2y ≤ 3600. Equality forces 2x = 1200 and 3x + 2y = 2400.
Thus x = 600 and y = 300. Only 300 administration hours are needed.
-/

def quotasRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 3*x+2*y ≤ 2400 ∧ 2*x ≤ 1200 ∧ y ≤ 800

theorem quotas_candidate : quotasRegion (600) (300) ∧
    (5 : ℝ)*(600)+(2)*(300) = 3600 := by
  norm_num [quotasRegion]

theorem quotas_certificate (x y : ℝ) (h : quotasRegion x y) :
    (5)*x+(2)*y ≤ 3600 ∧ ((5)*x+(2)*y = 3600 → x = 600 ∧ y = 300) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem quotas_optimum (x y : ℝ) :
    BestPair quotasRegion (5) (2) x y ↔ x = 600 ∧ y = 300 :=
  best_iff quotas_candidate quotas_certificate x y

/-!
Workshop. A plant has 800 pounds of meat, 200 of flour and five
40-hour shifts. A sausage uses a quarter pound of meat and three minutes.
A roll uses a tenth pound of flour and two minutes. Maximize weekly
profit at 80 cents per sausage and 30 cents per roll.

Hint. Use minutes and cents. Value one labor minute at 15 cents.

Solution. The limits are 3200 sausages, 2000 rolls and 12000 minutes.
Each sausage earns 35 cents beyond the value of its labor. Consequently
profit is at most 15 times 12000 plus 35 times 3200 cents. Filling the
meat limit and using all minutes gives 3200 sausages and 1200 rolls.
These use only 120 pounds of flour. This unique plan earns 2920 dollars.

The last two examples end at whole amounts. The first window solution
calls for one and a half metal frames. A literal daily schedule changes
the feasible set.
-/

def bakeryRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x/4 ≤ 800 ∧ y/10 ≤ 200 ∧ 3*x+2*y ≤ 12000

theorem bakery_candidate : bakeryRegion (3200) (1200) ∧
    (80 : ℝ)*(3200)+(30)*(1200) = 292000 := by
  norm_num [bakeryRegion]

theorem bakery_certificate (x y : ℝ) (h : bakeryRegion x y) :
    (80)*x+(30)*y ≤ 292000 ∧ ((80)*x+(30)*y = 292000 → x = 3200 ∧ y = 1200) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem bakery_optimum (x y : ℝ) :
    BestPair bakeryRegion (80) (30) x y ↔ x = 3200 ∧ y = 1200 :=
  best_iff bakery_candidate bakery_certificate x y

/-!
Workshop. Return to the original window margins. Require both daily
outputs to be whole numbers and find the unique best plan. Quantify
the cost of this restriction.

Hint. Divide profit by 90. The scaled score is an integer. A bound of
13.5 then leaves only scores of 13 or less.

Solution. The continuous bound of 1215 becomes 13.5 after scaling.
For a direct proof, multiply the glass constraint by one and the wood
limit by ten. This gives 16x + 8y ≤ 108, hence 2x + y ≤ 13 for
integers. In a tie substitute y = 13 − 2x into the glass constraint.
It forces 10x ≥ 56. Integrality and x ≤ 6 give x = 6 and y = 1.
The plan uses 44 square feet of glass and earns 1170 dollars, a loss
of 45 dollars compared with the continuous optimum.

Scope. The earlier problems use divisible activity levels, which may
describe average production. Here natural numbers enforce daily
integrality. Rounding down one coordinate happens to work in this
model. The bound and the feasible witness justify the choice.
-/

theorem integer_frames (x y : ℕ) (wood : x ≤ 6) (_metal : y ≤ 4)
    (glass : 6*x+8*y ≤ 48) :
    180*x+90*y ≤ 1170 ∧ (180*x+90*y = 1170 ↔ x = 6 ∧ y = 1) := by
  omega

theorem integer_frames_witness :
    (6 : ℕ) ≤ 6 ∧ (1 : ℕ) ≤ 4 ∧ (6 : ℕ)*6+8*1 = 44 ∧ (44 : ℕ) ≤ 48 ∧
    (180 : ℕ)*6+90*1 = 1170 ∧ (1215 : ℕ)-1170 = 45 := by decide

/-!
## 13. Reading prices from an optimal basis

Chapters 2 and 3 supply two views of a resource price. One assigns
a weight to a capacity inequality. The other rewrites profit in terms
of unused capacities. To pass from one to the other, solve the active
equations for the product levels in terms of their slacks. An active
constraint holds with equality. Choosing enough independent equations
to determine the basic variables gives a basis. Before interpreting its
prices, check the remaining inequalities at the proposed plan.

Exercise. Allocate three product quantities x, y and z. A mill has 500 hours
and requires 9, 3 and 5 hours per unit. A lathe has 350 hours and requires
5, 4 and 0. A grinder has 150 hours and requires 3, 0 and 2. Sales limit
z to 20 units. Find the maximum of 50x + 20y + 25z with nonnegative outputs.

Hint. Try the basis where milling, turning and the sales limit are tight.
Use the slack variables to express the objective.

Solution. Write m = 500 − 9x − 3y − 5z, l = 350 − 5x − 4y and
s = 20 − z. At zero slacks z = 20 and the equations for x and y become
9x + 3y = 400 and 5x + 4y = 350. Four times the first minus three
times the second gives 21x = 550, hence y = 1150/21. The grinder uses
830/7 hours, below its limit. In the final simplex dictionary the objective
is 61000/21 minus (100m + 30l + 25s)/21. All three deductions have
positive weights. Thus the basic solution is optimal and a tie requires
all three slacks to vanish, proving uniqueness.
-/

def machinePlan (x y z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 9*x+3*y+5*z ≤ 500 ∧ 5*x+4*y ≤ 350 ∧
  3*x+2*z ≤ 150 ∧ z ≤ 20

theorem final_dictionary (x y z : ℝ) :
    50*x+20*y+25*z = 61000/21 -
      (100*(500-9*x-3*y-5*z)+30*(350-5*x-4*y)+25*(20-z))/21 := by ring

theorem machine_candidate :
    machinePlan (550/21) (1150/21) 20 ∧
    (50*(550/21)+20*(1150/21)+25*20 : ℝ) = 61000/21 ∧
    (3*(550/21)+2*20 : ℝ) = 830/7 := by norm_num [machinePlan]

theorem machine_optimum {x y z : ℝ} (h : machinePlan x y z) :
    50*x+20*y+25*z ≤ 61000/21 ∧
    (50*x+20*y+25*z = 61000/21 ↔ x = 550/21 ∧ y = 1150/21 ∧ z = 20) := by
  obtain ⟨_,_,_,a,b,_,c⟩ := h
  refine ⟨by linarith,⟨?_,?_⟩⟩
  · intro he
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

/-!
Exercise. Maximize cx + y over the first quadrant subject to x + y ≤ 6
and x + 2y ≤ 10. Identify every optimum, including ties, as c varies.

Hint. The upper boundary changes slope at (2,4). Express the objective
as a combination of the two left sides.

Solution. If c < 1/2, the reward is at most 5 + (c − 1/2)x.
The only way to reach 5 is (0,5). When c = 1/2 every feasible point
on x + 2y = 10 ties there. Between 1/2 and 1, use weights 2c − 1
and 1 − c on the two constraints. They are positive, sum to c and give
vertical coefficient one. This forces the intersection (2,4). At c = 1
the entire feasible edge x + y = 6 ties. Finally c > 1 makes any positive
y costly compared to x, since cx + y ≤ 6c − (c − 1)y. Only (6,0)
attains 6c. These arguments also prove that no optimum is omitted.
-/

def mixRegion (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 6 ∧ x+2*y ≤ 10

theorem low_margin {c : ℝ} (hc : c < 1/2) (x y : ℝ) :
    BestPair mixRegion c 1 x y ↔ x = 0 ∧ y = 5 := by
  apply best_iff (w := 5) (by norm_num [mixRegion])
  rintro u v ⟨hu,_,_,h⟩
  have K := mul_nonneg (sub_nonneg.mpr hc.le) hu
  refine ⟨by linarith, fun he ↦ ?_⟩
  have h0 : u = 0 := by
    by_contra hn
    linarith [mul_pos (sub_pos.mpr hc) (lt_of_le_of_ne hu (Ne.symm hn))]
  subst u
  simp at he
  exact ⟨rfl,he⟩

theorem first_edge (x y : ℝ) :
    BestPair mixRegion (1/2) 1 x y ↔ mixRegion x y ∧ x+2*y = 10 := by
  constructor
  · rintro ⟨h,k⟩
    have e := k 0 5 (by norm_num [mixRegion])
    exact ⟨h,by linarith [h.2.2.2]⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun u v g ↦ by linarith [g.2.2.2]⟩

theorem interior_margin {c : ℝ} (hl : 1/2 < c) (hr : c < 1) (x y : ℝ) :
    BestPair mixRegion c 1 x y ↔ x = 2 ∧ y = 4 := by
  apply best_iff (w := c*2+1*4) (by norm_num [mixRegion])
  rintro u v ⟨_,_,a,b⟩
  have hp : 0 < 2*c-1 := by linarith
  have hq := sub_pos.mpr hr
  have m := mul_nonneg hp.le (sub_nonneg.mpr a)
  have n := mul_nonneg hq.le (sub_nonneg.mpr b)
  refine ⟨by linarith, fun h ↦ ?_⟩
  have ha : u+v = 6 := by
    by_contra e
    linarith [mul_pos hp (sub_pos.mpr (lt_of_le_of_ne a e))]
  have hb : u+2*v = 10 := by
    by_contra e
    linarith [mul_pos hq (sub_pos.mpr (lt_of_le_of_ne b e))]
  exact ⟨by linarith,by linarith⟩

theorem second_edge (x y : ℝ) :
    BestPair mixRegion 1 1 x y ↔ mixRegion x y ∧ x+y = 6 := by
  constructor
  · rintro ⟨h,k⟩
    have e := k 6 0 (by norm_num [mixRegion])
    exact ⟨h,by linarith [h.2.2.1]⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun u v g ↦ by linarith [g.2.2.1]⟩

theorem high_margin {c : ℝ} (hc : 1 < c) (x y : ℝ) :
    BestPair mixRegion c 1 x y ↔ x = 6 ∧ y = 0 := by
  apply best_iff (w := c*6) (by norm_num [mixRegion])
  rintro u v ⟨_,hv,a,_⟩
  have hpos : 0 < c := by linarith
  have K := mul_le_mul_of_nonneg_left a hpos.le
  have L := mul_nonneg (sub_nonneg.mpr hc.le) hv
  refine ⟨by linarith, fun he ↦ ?_⟩
  have h0 : v = 0 := by
    by_contra hn
    linarith [mul_pos (sub_pos.mpr hc) (lt_of_le_of_ne hv (Ne.symm hn))]
  subst v
  exact ⟨mul_left_cancel₀ hpos.ne' (by linarith),rfl⟩

/-!
Workshop. Keep the point (2,3) fixed and rotate a constraint around it.
For k ≥ 0 take −x + y ≤ 2, y ≤ 3 and kx + y ≤ 2k + 3, in the first
quadrant. For which k does the point maximize x + 2y?

Hint. For small k try moving one unit to the right along the rotating line.

Solution. At (2,3) the score is 8. When k < 1/2, the point (3,3 − k)
is feasible and earns 9 − 2k, which exceeds 8. Conversely suppose k ≥ 1/2.
For x ≤ 2 use y ≤ 3. For x above 2 the price of increasing x is
a loss of at least (x − 2)/2 in y, by the rotating constraint. Thus
the score never exceeds 8. Equality at the threshold is allowed.

The threshold answers the question for one point. At the threshold
the objective line coincides with the rotating line, which suggests
that more points may be optimal.
-/

def rotating (k x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ -x+y ≤ 2 ∧ y ≤ 3 ∧ k*x+y ≤ 2*k+3

theorem tilt_witness {k : ℝ} (hk : 0 ≤ k) (h : k < 1/2) :
    rotating k 3 (3-k) ∧ 8 < 3+2*(3-k) := by
  unfold rotating
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> linarith

theorem tilt_criterion {k : ℝ} (hk : 0 ≤ k) :
    BestPair (rotating k) 1 2 2 3 ↔ 1/2 ≤ k := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨g,gg⟩ := tilt_witness hk e
    linarith [h.2 _ _ g]
  · intro h
    refine ⟨by unfold rotating; refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith, ?_⟩
    rintro x y ⟨_,_,_,a,b⟩
    rcases le_total x 2 with e|e
    · linarith
    · linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]

/-!
Exercise. At k = 1/2 identify all points tying with (2,3). Parametrize
the resulting set by x alone.

Hint. On the score line of height 8, write y in terms of x and test
every remaining inequality.

Solution. Substituting y = 4 − x/2 into y ≤ 3 gives x ≥ 2. Requiring
y ≥ 0 gives x ≤ 8. Throughout this interval the inequality −x + y ≤ 2
holds because −x + y = 4 − 3x/2 ≤ 1. The rotating row is tight, so
the entire segment from (2,3) to (8,0) attains 8. Every other feasible
point scores less, since the rotating row bounds every score by 8.

Scope. Each sensitivity test varies the specified parameter and holds
the rest of its model fixed. A price at the boundary can be compatible
with several different optimal outputs.
-/

theorem tilt_segment (x y : ℝ) :
    BestPair (rotating (1/2)) 1 2 x y ↔ 2 ≤ x ∧ x ≤ 8 ∧ y = 4-x/2 := by
  constructor
  · rintro ⟨h, best⟩
    have e := best 2 3 (by norm_num [rotating])
    obtain ⟨_, a, _, b, c⟩ := h
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, d⟩
    constructor
    · unfold rotating
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro u v ⟨_, _, _, _, h⟩
      linarith

/-!
## 14. A finite test for an entire set of optima

A linear score need not distinguish two different plans. If two plans
are tied at the optimum, every feasible mixture scores just as much.
The example below turns a list of four numbers into a description of
all winners, even if they fill an entire edge.

A convex combination assigns nonnegative weights summing to one.
Its coordinates are the corresponding weighted sums. To reconstruct
a point of a triangle from its vertices, find two weights by matching
the two coordinates. For a triangle with a vertex at the origin, the
remaining weight simply makes the sum one.

Exercise. Determine all maximizers of ax + by over nonnegative pairs
satisfying 2x + y ≤ 11 and −x + 2y ≤ 2, for arbitrary real a and b.

Hint. Split along the diagonal from the origin to (4,3).
In each triangle write the score in terms of its vertex scores.

Solution. The four corners are (0,0), (11/2,0), (4,3) and (0,1).
Compute M as the largest of 0, 11a/2, 4a + 3b and b. Return exactly
the feasible points on ax + by = M. This rule includes all ties and
returns the entire polygon for a = b = 0.

Proof. Below the diagonal, use weight y/3 at (4,3) and weight
2(3x − 4y)/33 at (11/2,0). Their sum is (2x + y)/11, leaving
nonnegative weight at the origin. Above it use x/4 at (4,3) and
y − 3x/4 at (0,1). The sum is (−x + 2y)/2. Each score is thus a
weighted average bounded by M. Conversely any maximizer must beat
all four corners, which forces its score to equal M.
-/

def wedge (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ 2*x+y ≤ 11 ∧ -x+2*y ≤ 2

noncomputable def cornerMax (a b : ℝ) : ℝ := max (max 0 (11*a/2)) (max (4*a+3*b) b)

theorem wedge_bound {x y : ℝ} (h : wedge x y) (a b : ℝ) :
    a*x+b*y ≤ cornerMax a b := by
  let M := cornerMax a b
  have hm : 0 ≤ M ∧ 11*a/2 ≤ M ∧ 4*a+3*b ≤ M ∧ b ≤ M := by
    have hh : max (max 0 (11*a/2)) (max (4*a+3*b) b) ≤ M := le_rfl
    simp only [max_le_iff] at hh
    exact ⟨hh.1.1, hh.1.2, hh.2.1, hh.2.2⟩
  obtain ⟨hx,hy,h₁,h₂⟩ := h
  obtain ⟨h0,hA,hB,hC⟩ := hm
  change a*x+b*y ≤ M
  rcases le_total (4*y) (3*x) with e|e
  · linarith only [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr e),
      mul_le_mul_of_nonneg_left hB hy, mul_le_mul_of_nonneg_left h₁ h0]
  · linarith only [mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr e),
      mul_le_mul_of_nonneg_left hB hx, mul_le_mul_of_nonneg_left h₂ h0]

theorem wedge_optima (a b x y : ℝ) :
    BestPair wedge a b x y ↔ wedge x y ∧ a*x+b*y = cornerMax a b := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,le_antisymm (wedge_bound h a b) ?_⟩
    unfold cornerMax
    simp only [max_le_iff]
    exact ⟨⟨by linarith [k 0 0 (by norm_num [wedge])],
      by linarith [k (11/2) 0 (by norm_num [wedge])]⟩,
      by linarith [k 4 3 (by norm_num [wedge])],by linarith [k 0 1 (by norm_num [wedge])]⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun _ _ g ↦ (wedge_bound g a b).trans_eq k.symm⟩

/-!
Exercise. One unit of A consumes (2,1,3) and one unit of B consumes
(1,2,3) of three resources available in quantities (2,2,4).
Maximize 3x + 2y.

Hint. The sum of the first two usage vectors already gives the third row.

Solution. The first two constraints meet at (2/3,2/3). Adding them gives
the third inequality. Multiplying them instead by 4/3 and 1/3 bounds the
objective by 10/3. Both weights are positive so only their intersection
can attain the bound.
-/

def threeRowsRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 2*x+y ≤ 2 ∧ x+2*y ≤ 2 ∧ 3*x+3*y ≤ 4

theorem threeRows_candidate : threeRowsRegion (2/3) (2/3) ∧
    (3 : ℝ)*(2/3)+(2)*(2/3) = 10/3 := by
  norm_num [threeRowsRegion]

theorem threeRows_certificate (x y : ℝ) (h : threeRowsRegion x y) :
    (3)*x+(2)*y ≤ 10/3 ∧ ((3)*x+(2)*y = 10/3 → x = 2/3 ∧ y = 2/3) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem threeRows_optimum (x y : ℝ) :
    BestPair threeRowsRegion (3) (2) x y ↔ x = 2/3 ∧ y = 2/3 :=
  best_iff threeRows_candidate threeRows_certificate x y

/-!
Workshop. Two partnerships may be purchased in fractions up to one.
The first costs 5000 and takes 400 hours. The second costs 4000 and
takes 500 hours. Both earn 4500 for a full share. You have 6000 and
600 hours. Choose the most profitable participation.

Hint. Scale the money row by 1000 and the time row by 100.

Solution. The two rows become 5x + 4y ≤ 6 and 4x + 5y ≤ 6.
Adding yields 9(x + y) ≤ 12, hence profit is at most 6000.
Equality needs both rows tight, so subtraction gives equal shares
and substitution gives 2/3 each. Both fractions are allowed.

Each of the two constraints has positive weight in the upper bound.
The need to satisfy both as equalities explains why the optimum is
unique even though the two partnerships pay the same full-share reward.
-/

def partnersRegion (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 1 ∧ y ≤ 1 ∧ 5000*x+4000*y ≤ 6000 ∧ 400*x+500*y ≤ 600

theorem partners_candidate : partnersRegion (2/3) (2/3) ∧
    (4500 : ℝ)*(2/3)+(4500)*(2/3) = 6000 := by
  norm_num [partnersRegion]

theorem partners_certificate (x y : ℝ) (h : partnersRegion x y) :
    (4500)*x+(4500)*y ≤ 6000 ∧ ((4500)*x+(4500)*y = 6000 → x = 2/3 ∧ y = 2/3) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨by linarith, fun he ↦ ?_⟩
  constructor <;> linarith

theorem partners_optimum (x y : ℝ) :
    BestPair partnersRegion (4500) (4500) x y ↔ x = 2/3 ∧ y = 2/3 :=
  best_iff partners_candidate partners_certificate x y

/-!
Workshop. Suppose instead that each partnership must be purchased in
full or declined. Determine every optimal choice and the difference
between the best fractional and indivisible profits.

Hint. Retain the scaled budget and time rows. Use the two bits from
Chapter 6 to express the choices.

Solution. Buying neither earns zero. Either single choice fits both
limits and earns 4500. Buying both costs 9000 and needs 900 hours,
violating both limits. Thus a pair is feasible exactly when its bit
sum is at most one. A feasible pair attains 4500 exactly when its bit
sum is one. The restriction costs 1500 compared with the fractional
optimum of 6000.

Scope. The binary calculation exhausts four decisions. The polygon
argument covers a continuum of decisions using linearity. In both
cases the certificate must refer to the same feasible set as the
proposed plan. That is the assumption with which Chapter 1 began.
-/

theorem whole_partnerships (x y : Bool) :
    let a := bit x
    let b := bit y
    ((5*a+4*b ≤ 6 ∧ 4*a+5*b ≤ 6) ↔ a+b ≤ 1) ∧
    (a+b ≤ 1 → 4500*a+4500*b ≤ 4500) ∧
    (4500*a+4500*b = 4500 ↔ a+b = 1) ∧
    (6000 : ℕ)-4500 = 1500 := by
  cases x <;> cases y <;> decide

end MathBooks.Operations
