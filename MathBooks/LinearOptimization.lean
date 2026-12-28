import Std

namespace MathBooks.LinearOptimization

/-!
# Linear Optimization

[Open book](books/LinearOptimization.pdf#page=1) · [Reading routes](books/LinearOptimization.pdf#page=3)

Why should anyone believe a proposed maximum? A production plan earning ten
shows that ten is possible. A price for each resource can show that eleven
is impossible and even that no positive fraction above ten can be earned.
The two arguments together certify an optimum.

Prerequisites. Use fractions, signed inequalities and simultaneous equations.
All decisions and coefficients are rational unless a lesson specifies whole
numbers. A feasible plan satisfies every constraint. Its objective is the
quantity being maximized or minimized. An optimum is a feasible plan at
least as good as every competitor. A certificate lets another person check
a claim without repeating the search.

Reading routes. For geometry follow 1–6, 10–11, 21 and 24. For certificates
read 1–9 and 14–20. For applications take 1–3, 10–13 and 20–25 after
studying 17–19 for matrix notation. Each route ends with a solved problem.
-/

/-!
## 1. Choosing a production plan

[Page 4](books/LinearOptimization.pdf#page=4)

Two products use one hour each on a shared machine with four hours available.
Individual production limits are two units of the first product and three of
the second. Unit profits are three and two. Fractions of a unit are allowed.

Scope. All five inequalities matter, including the two lower bounds. We solve
this model globally before studying how to discover such a solution.
-/

def Plant (x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 4 ∧ x ≤ 2 ∧ y ≤ 3

def profit (x y : Rat) : Rat := 3*x + 2*y

/-!
Example. Producing two units of each product is feasible and earns ten.

Proof. Both amounts are nonnegative. They use all four hours, the first
amount meets its limit, and the second leaves one unit of spare capacity.
Profit is six plus four.
-/

theorem plantCandidate : Plant 2 2 ∧ profit 2 2 = 10 := by
  unfold Plant profit
  grind

/-!
Theorem. No feasible plan earns more than ten.

Proof. Count machine time twice and the first product once more. This yields
exactly the profit. Twice the time limit plus the first production limit is
eight plus two, an upper bound attained by the example.
-/

theorem plantBound (x y : Rat) (h : Plant x y) : profit x y ≤ 10 := by
  unfold Plant at h
  unfold profit
  grind

/-!
Exercise. Could a different plan also earn ten?

Hint. Identify the two nonnegative contributions to lost profit.

Solution. The gap is twice the unused machine time plus the unused capacity
of the first product. To get zero both must vanish. Hence x is two and the
total is four, forcing y to be two as well. Conversely this pair earns ten.
-/

theorem plantUnique (x y : Rat) (h : Plant x y) :
    profit x y = 10 ↔ x = 2 ∧ y = 2 := by
  unfold Plant at h
  unfold profit
  grind

/-!
## 2. Turning a fitting problem into inequalities

[Page 6](books/LinearOptimization.pdf#page=6)

Fit a single level t to two readings a and b. The worst absolute error is at
most r if each signed error lies between {lit}`-r` and r. This replaces a minimax
problem by minimizing r under four linear inequalities.

Definition. The absolute value of a number is the larger of that number
and its negative. Bounding it above by r is exactly the same as bounding
both signs by r. This explains the four rows in the definition below.

Scope. The readings are ordered {lit}`a ≤ b` when we construct the fit. Ties
are allowed. We do not need an explicit absolute value operation.
-/

def Covers (a b t r : Rat) : Prop :=
  a - t ≤ r ∧ t - a ≤ r ∧ b - t ≤ r ∧ t - b ≤ r

/-!
Lemma. Twice any feasible radius bounds the signed difference b minus a
from above. For ordered readings this difference is their separation.

Proof. Add the upper bounds on {lit}`b - t` and {lit}`t - a`. The fitted level
cancels, leaving {lit}`b - a ≤ 2r`.
-/

theorem radiusBound (a b t r : Rat) (h : Covers a b t r) : b - a ≤ 2*r := by
  unfold Covers at h
  grind

/-!
Theorem. The midpoint attains the smallest possible radius.

Proof. At the midpoint the two signed errors have opposite signs and magnitude
half the separation. Since the separation is nonnegative, the four inequalities
hold. Dividing the preceding lower bound by two rules out any smaller radius.
-/

theorem midpointOptimal (a b : Rat) (hab : a ≤ b) :
    Covers a b ((a+b)/2) ((b-a)/2) ∧
    ∀ t r, Covers a b t r → (b-a)/2 ≤ r := by
  constructor
  · unfold Covers
    grind
  · intro t r h
    have := radiusBound a b t r h
    grind

/-!
Workshop. Prove uniqueness of the fitted level, even for equal readings.

Hint. Inspect the two inequalities used to prove the lower bound.

Solution. At the optimal radius, the inequality involving b forces t to be
at least the midpoint. The one involving a bounds t above by that same number.
The two bounds coincide even when the interval has length zero.
-/

theorem midpointUnique (a b t : Rat) (h : Covers a b t ((b-a)/2)) :
    t = (a+b)/2 := by
  unfold Covers at h
  grind

/-!
## 3. Projecting away a variable

[Page 8](books/LinearOptimization.pdf#page=8)

Fourier–Motzkin elimination removes an unknown by combining each lower bound
with each upper bound. The remaining inequalities describe exactly which
choices of the other variables can be extended to a full solution.

Scope. We eliminate one unknown with two lower and two upper bounds already
in solved form. These bounds may depend on the remaining variables.
-/

/-!
Lemma. If a number z lies above both a and b and below both c and d, each
lower bound is at most each upper bound.

Proof. For every pairing, insert z between the bounds and use transitivity.
There are two choices on each side, so we obtain four comparisons.
-/

theorem crossBounds (a b c d z : Rat) (h : a ≤ z ∧ b ≤ z ∧ z ≤ c ∧ z ≤ d) :
    a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d := by
  grind

/-!
Theorem. The four comparisons are also sufficient to recover a feasible z.

Proof. Necessity follows from the lemma. For sufficiency choose the larger
lower bound. It dominates the other lower bound and both of its comparisons
with c and d appear among the four hypotheses.
-/

theorem eliminate (a b c d : Rat) :
    (∃ z, a ≤ z ∧ b ≤ z ∧ z ≤ c ∧ z ≤ d) ↔
      a ≤ c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d := by
  constructor
  · rintro ⟨z, h⟩
    exact crossBounds a b c d z h
  · intro h
    by_cases hab : a ≤ b
    · exact ⟨b, by grind⟩
    · exact ⟨a, by grind⟩

/-!
Exercise. Project {lit}`0 ≤ y`, {lit}`2 - x ≤ y`, {lit}`y ≤ 3` and {lit}`y ≤ 4 - x` onto
the x axis.

Hint. Some pairings impose no condition at all.

Solution. Comparing zero to the upper bounds gives a true inequality and
{lit}`x ≤ 4`. Comparing {lit}`2 - x` to them gives {lit}`-1 ≤ x` and the constant
comparison {lit}`2 ≤ 4`. Elimination proves that every x in this interval works.
-/

theorem projectedInterval (x : Rat) :
    (∃ y : Rat, 0 ≤ y ∧ 2-x ≤ y ∧ y ≤ 3 ∧ y ≤ 4-x) ↔ -1 ≤ x ∧ x ≤ 4 := by
  rw [eliminate]
  grind

/-!
## 4. Half-planes and convex combinations

[Page 10](books/LinearOptimization.pdf#page=10)

A row records two coefficients and a capacity. Its load is the linear
expression obtained by multiplying each coefficient by its decision variable
and adding. A feasible point meets every row in a finite list. A convex
combination mixes two points with weights t and {lit}`1 - t` between zero and one.

Definition. A row is the inequality a x plus b y at most the capacity.
The line of equality bounds a half-plane when at least one coefficient
is nonzero. A set is convex if it contains the entire segment joining
any two of its points. We use rational points and rational segment weights.

Scope. The list may be empty and may contain duplicates. A nonnegativity
restriction such as {lit}`x ≥ 0` can be encoded as the row {lit}`-x ≤ 0`.
-/

structure Row where
  a : Rat
  b : Rat
  cap : Rat

def load (r : Row) (x y : Rat) : Rat := r.a*x + r.b*y

def Feasible (rows : List Row) (x y : Rat) : Prop :=
  ∀ r ∈ rows, load r x y ≤ r.cap

def mix (t u v : Rat) : Rat := t*u + (1-t)*v

/-!
Lemma. A row evaluates a mixture to the same mixture of its two loads.

Proof. Distribute each coefficient over its two weighted coordinates.
Collect terms multiplying t, then collect those multiplying {lit}`1 - t`.
This identity works for any t.
-/

theorem mixedLoad (r : Row) (t x y u v : Rat) :
    load r (mix t x u) (mix t y v) = mix t (load r x y) (load r u v) := by
  unfold mix load
  grind

/-!
Theorem. Every convex combination of two feasible points is feasible.

Proof. Fix a row. Multiply the first load bound by t and the second by
{lit}`1 - t`. Neither weight is negative, so both inequalities keep their direction.
The right sides sum to the original capacity and the left sides to the mixed
load. This holds for every row.
-/

theorem feasibleSegment (rows : List Row) (t x y u v : Rat)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (p : Feasible rows x y) (q : Feasible rows u v) :
    Feasible rows (mix t x u) (mix t y v) := by
  intro r hr
  rw [mixedLoad]
  have h₁ := Rat.mul_le_mul_of_nonneg_left (p r hr) ht
  have h₂ := Rat.mul_le_mul_of_nonneg_left (q r hr) (show 0 ≤ 1-t by grind)
  unfold mix
  grind

/-!
Workshop. Test whether the upper restriction on the mixing weight can be
dropped.

Hint. Try moving beyond a boundary point along the horizontal axis.

Solution. The single constraint {lit}`x ≤ 1` permits both one and zero. Mixing
them with weight two on the first gives two, violating the constraint.
-/

theorem extrapolationFails :
    let rows : List Row := [⟨1, 0, 1⟩]
    Feasible rows 1 0 ∧ Feasible rows 0 0 ∧ ¬Feasible rows (mix 2 1 0) 0 := by
  simp only [Feasible, List.mem_singleton, forall_eq, load, mix]
  grind

/-!
## 5. Tight constraints and vertices

[Page 12](books/LinearOptimization.pdf#page=12)

A row is tight when its load reaches capacity. A face cut out by that row
consists of the feasible points where it is tight. To test whether a point is
a vertex we ask whether it can be the midpoint of two different feasible points.

Scope. We prove the midpoint property for a tight inequality and use it to
certify a particular vertex. We do not enumerate all vertices.
-/

/-!
Lemma. Two numbers at most c whose sum equals twice c must both equal c.

Proof. If the first fell short of c, the second would have to exceed c.
Thus the first equals c. Subtracting it leaves c for the second as well.
-/

theorem tightAverage (a b c : Rat) (ha : a ≤ c) (hb : b ≤ c)
    (h : a+b = 2*c) : a = c ∧ b = c := by
  grind

/-!
Theorem. If the midpoint of two feasible points lies on a specified face,
both endpoints belong to that face.

Proof. For the defining row, twice the midpoint load is the sum of the two
endpoint loads. Each endpoint satisfies the row bound. Applying the lemma
shows that both loads meet the capacity.
-/

theorem faceEndpoints (rows : List Row) (r : Row) (hr : r ∈ rows)
    (x y u v : Rat) (p : Feasible rows x y) (q : Feasible rows u v)
    (h : load r ((x+u)/2) ((y+v)/2) = r.cap) :
    load r x y = r.cap ∧ load r u v = r.cap := by
  apply tightAverage _ _ _ (p r hr) (q r hr)
  unfold load at *
  grind

/-!
Exercise. Certify the production optimum as a vertex using only the two
tight upper bounds.

Hint. First fix the first coordinate of each endpoint.

Solution. The two first coordinates sum to four and each is at most two,
so both equal two. Each endpoint now permits at most two units of the
second product. The second coordinates also sum to four and must equal two.
-/

theorem plantVertex (x y u v : Rat) (p : Plant x y) (q : Plant u v)
    (hx : (x+u)/2 = 2) (hy : (y+v)/2 = 2) :
    x = 2 ∧ y = 2 ∧ u = 2 ∧ v = 2 := by
  unfold Plant at *
  grind

/-!
## 6. Recession and unbounded profit

[Page 14](books/LinearOptimization.pdf#page=14)

A direction is a pair of changes per unit step. A recession direction has
nonpositive load in every row. Starting at a feasible point, movement along
such a direction cannot use more of any constrained resource.

Scope. Unboundedness means that for every rational target a feasible plan
earns strictly more. We require both a feasible start and a direction of
strictly positive profit for the fixed objective three x plus two y.
-/

def Recession (rows : List Row) (u v : Rat) : Prop :=
  ∀ r ∈ rows, load r u v ≤ 0

/-!
Lemma. A nonnegative step along a recession direction preserves feasibility.

Proof. The new load is the initial load plus the step times the directional
load. The added term is nonpositive. As the initial load was within capacity,
so is the new one.
-/

theorem feasibleRay (rows : List Row) (x y u v t : Rat)
    (p : Feasible rows x y) (d : Recession rows u v) (ht : 0 ≤ t) :
    Feasible rows (x + t*u) (y + t*v) := by
  intro r hr
  have hp := p r hr
  have hd := Rat.mul_le_mul_of_nonneg_left (d r hr) ht
  unfold load at hp hd ⊢
  grind

/-!
Theorem. A feasible starting point and a recession direction with positive
profit certify unboundedness.

Proof. For a target below the initial profit use the initial point. Otherwise
divide the shortfall plus one by the positive profit per step. The resulting
step is nonnegative, so the lemma applies. By linearity the new profit is
exactly one above the target.
-/

theorem unboundedProfit (rows : List Row) (x y u v : Rat)
    (p : Feasible rows x y) (d : Recession rows u v) (gain : 0 < profit u v) :
    ∀ goal : Rat, ∃ a b, Feasible rows a b ∧ goal < profit a b := by
  intro goal
  by_cases h : goal < profit x y
  · exact ⟨x, y, p, h⟩
  let t := (goal - profit x y + 1) / profit u v
  have he : t * profit u v = goal - profit x y + 1 :=
    Rat.div_mul_cancel (by grind)
  have ht : 0 ≤ t := by
    by_cases hn : t ≤ 0
    · have hprod := Rat.mul_le_mul_of_nonneg_right hn
        (show 0 ≤ profit u v by grind)
      grind
    · grind
  refine ⟨_, _, feasibleRay rows x y u v t p d ht, ?_⟩
  unfold profit at he ⊢
  grind

/-!
Workshop. Keep the lower bounds on both products but cap only the first at
two. Is profit still bounded?

Hint. Hold the first coordinate at zero.

Solution. The origin is feasible and the direction {lit}`(0, 1)` has loads zero,
minus one and zero. Its profit is two. The theorem supplies a feasible point
above every target.
-/

theorem missingCap :
    let rows : List Row := [⟨-1, 0, 0⟩, ⟨0, -1, 0⟩, ⟨1, 0, 2⟩]
    ∀ goal : Rat, ∃ a b, Feasible rows a b ∧ goal < profit a b := by
  apply unboundedProfit _ 0 0 0 1
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst r <;> unfold load <;> dsimp <;> grind
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h <;> subst r <;> unfold load <;> dsimp <;> grind
  · unfold profit
    grind

/-!
## 7. Adding inequalities and pricing resources

[Page 16](books/LinearOptimization.pdf#page=16)

A price assigns a nonnegative multiplier to each row. The total price of a
column is the sum of its entries times the row prices. The dot product of
capacities with prices is the cost of the available resources.

Notation. Repeated identical rows share a price because the price is a
function of the row itself. The sum counts that price once per occurrence.
Lesson 18 uses indexed rows, which can carry different prices even if their
coefficients and capacities agree.

Scope. We allow any finite number of inequalities in two unrestricted
variables. Dual feasibility will therefore require exact matching of the
two objective coefficients.
-/

def total (w f : Row → Rat) : List Row → Rat
  | [] => 0
  | r :: rs => w r * f r + total w f rs

def Priced (rows : List Row) (w : Row → Rat) : Prop :=
  ∀ r ∈ rows, 0 ≤ w r

/-!
Lemma. The total price of all loads is the first column price times x plus
the second column price times y.

Proof. For an empty list both sides vanish. In the induction step distribute
the first row price over its load. Combine each term with the corresponding
column contribution from the remaining rows using the induction hypothesis.
-/

theorem columnTotals (rows : List Row) (w : Row → Rat) (x y : Rat) :
    total w (fun r => load r x y) rows =
      total w Row.a rows * x + total w Row.b rows * y := by
  induction rows with
  | nil => simp only [total]; grind
  | cons r rs ih =>
    simp only [total, ih]
    unfold load
    grind

/-!
Theorem. Nonnegative prices make the price of feasible loads at most the
price of capacities.

Proof. For an empty list the two sums agree. For a nonempty list multiply
the first inequality by its nonnegative price. Add the weighted bound from
the induction hypothesis for the remaining rows. The tail inherits both
feasibility and price nonnegativity.
-/

theorem weightedBound (rows : List Row) (w : Row → Rat) (x y : Rat)
    (p : Feasible rows x y) (hw : Priced rows w) :
    total w (fun r => load r x y) rows ≤ total w Row.cap rows := by
  induction rows with
  | nil => simp only [total]; grind
  | cons r rs ih =>
    have head := Rat.mul_le_mul_of_nonneg_left (p r (by simp)) (hw r (by simp))
    have tail := ih (fun s hs => p s (List.mem_cons_of_mem _ hs))
      (fun s hs => hw s (List.mem_cons_of_mem _ hs))
    simp only [total]
    grind

/-!
Exercise. Prove weak duality. If the total prices of the two columns match
the objective coefficients c and d, bound {lit}`c x + d y` for all feasible plans.

Hint. Eliminate the total price of loads between the two results.

Solution. The weighted bound limits the price of loads by the cost of
capacities. The column identity makes its left side the objective after
substitution of the two matching equations.
-/

theorem weakDuality (rows : List Row) (w : Row → Rat) (x y c d : Rat)
    (p : Feasible rows x y) (hw : Priced rows w)
    (ha : total w Row.a rows = c) (hb : total w Row.b rows = d) :
    c*x + d*y ≤ total w Row.cap rows := by
  have h := weightedBound rows w x y p hw
  rw [columnTotals, ha, hb] at h
  exact h

/-!
## 8. Certificates of inconsistency

[Page 18](books/LinearOptimization.pdf#page=18)

Suppose we can add nonnegative multiples of the constraints so that the
decision variables disappear. Then only a numerical comparison remains.
A negative right side yields an immediate contradiction.

Scope. We prove that a Farkas certificate rules out feasibility and derive
the corresponding exclusion in the other direction. Existence of a
certificate for every infeasible system is a separate question.
-/

/-!
Theorem. A nonnegative price with zero column totals and negative capacity
total proves that no feasible point exists.

Proof. Use weak duality with both objective coefficients zero. If any feasible
point existed, the zero objective would be bounded by a negative number.
-/

theorem farkasExclusion (rows : List Row) (w : Row → Rat)
    (hw : Priced rows w) (ha : total w Row.a rows = 0)
    (hb : total w Row.b rows = 0) (hc : total w Row.cap rows < 0) :
    ¬∃ x y, Feasible rows x y := by
  rintro ⟨x, y, p⟩
  have := weakDuality rows w x y 0 0 p hw ha hb
  grind

/-!
Lemma. If a feasible point is known, every nonnegative price cancelling both
columns has nonnegative capacity total.

Proof. A negative total would invoke the exclusion theorem and contradict
the given point. The rational order leaves only a nonnegative total.
-/

theorem feasibleExclusion (rows : List Row) (x y : Rat) (p : Feasible rows x y)
    (w : Row → Rat) (hw : Priced rows w) (ha : total w Row.a rows = 0)
    (hb : total w Row.b rows = 0) : 0 ≤ total w Row.cap rows := by
  have hn : ¬total w Row.cap rows < 0 :=
    fun h => farkasExclusion rows w hw ha hb h ⟨x, y, p⟩
  grind

/-!
Workshop. A contract requires {lit}`x + y ≥ 6`, but the individual limits are
two and three. Produce a certificate.

Hint. Write all rows with upper bounds and try unit prices.

Solution. Add {lit}`x ≤ 2`, {lit}`y ≤ 3` and {lit}`-x - y ≤ -6`. The left sides cancel,
and the right sides sum to minus one. Unit prices meet all requirements,
so the contract cannot be fulfilled.
-/

theorem impossibleContract :
    let rows : List Row := [⟨1, 0, 2⟩, ⟨0, 1, 3⟩, ⟨-1, -1, -6⟩]
    ¬∃ x y, Feasible rows x y := by
  apply farkasExclusion _ (fun _ => 1)
  · intro r _
    grind
  all_goals simp only [total] <;> grind

/-!
## 9. Complementary slackness

[Page 20](books/LinearOptimization.pdf#page=20)

Slack is capacity minus load. Weighted slack measures the cost of unused
resources. A point and a pricing are complementary when every row is either
free or fully used.

Scope. We characterize zero gap for a given feasible point and a given
nonnegative pricing. Column matching is needed only to interpret the gap
as the difference between dual cost and the objective.
-/

/-!
Lemma. At a single row with any price, the weighted load
equals the weighted capacity exactly when the price is zero or the row is
tight.

Proof. Subtract the weighted quantities and factor out the price. A product
of rationals is zero precisely when one factor vanishes. The second factor
vanishes exactly when load equals capacity.
-/

theorem rowEquality (w a b : Rat) :
    w*a = w*b ↔ w = 0 ∨ a = b := by
  have h := Rat.mul_eq_zero (a := w) (b := a-b)
  grind

/-!
Theorem. The total weighted load equals the cost of capacities if and only
if the pricing and the plan are complementary.

Proof. Proceed by induction on the list. An empty list satisfies both sides.
At the first row and on the tail the weighted loads are each bounded above
by their costs. Equality of the sums forces equality in both bounds. Apply
the single-row lemma and the induction hypothesis. Conversely, row equality
and equality on the tail give equality after addition.
-/

theorem complementary (rows : List Row) (w : Row → Rat) (x y : Rat)
    (p : Feasible rows x y) (hw : Priced rows w) :
    total w (fun r => load r x y) rows = total w Row.cap rows ↔
      ∀ r ∈ rows, w r = 0 ∨ load r x y = r.cap := by
  induction rows with
  | nil => simp [total]
  | cons r rs ih =>
    have pt : Feasible rs x y := fun s hs => p s (List.mem_cons_of_mem _ hs)
    have wt : Priced rs w := fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have head := Rat.mul_le_mul_of_nonneg_left (p r (by simp)) (hw r (by simp))
    have tail := weightedBound rs w x y pt wt
    simp only [total, List.forall_mem_cons]
    rw [← rowEquality, ← ih pt wt]
    grind

/-!
Exercise. Deduce optimality for a complementary feasible plan with prices
matching the objective.

Hint. Compare another feasible point with the same prices.

Solution. Weak duality bounds the competing profit by capacity cost. By
complementarity that cost equals the proposed plan's weighted load.
The column identity and matching equations turn it into the proposed profit.
-/

theorem certifyOptimal (rows : List Row) (w : Row → Rat) (x y c d : Rat)
    (p : Feasible rows x y) (hw : Priced rows w)
    (ha : total w Row.a rows = c) (hb : total w Row.b rows = d)
    (hc : ∀ r ∈ rows, w r = 0 ∨ load r x y = r.cap) :
    ∀ u v, Feasible rows u v → c*u + d*v ≤ c*x + d*y := by
  intro u v q
  have eq := (complementary rows w x y p hw).mpr hc
  rw [columnTotals, ha, hb] at eq
  rw [eq]
  exact weakDuality rows w u v c d q hw ha hb

/-!
## 10. Two simplex pivots

[Page 22](books/LinearOptimization.pdf#page=22)

A dictionary expresses some variables in terms of the others. The variables
on the left are basic. At a basic solution the remaining, nonbasic
variables are set to zero. A pivot trades
one of them for a variable that hits zero as we move. In the production model
the three slacks are {lit}`4 - x - y`, {lit}`2 - x` and {lit}`3 - y`.

Definition. For each basic variable that decreases, divide its current
value by its decrease per unit step. The first variable to hit zero
is one with the smallest ratio. A tie is possible, as Lesson 24 shows.

Scope. We carry out two feasible pivots on the production model and certify
the final objective bound. These steps illustrate a pivot rule on one input.
-/

/-!
Lemma. Starting from the origin with y held at zero, increasing x is feasible
up to and including two, with profit three times the step.

Proof. The step must be nonnegative and cannot exceed either four or two.
The smaller upper bound is two. Conversely every step in this interval meets
all constraints. Substitution of zero for y gives the profit formula.
-/

theorem firstPivot (t : Rat) :
    (Plant t 0 ↔ 0 ≤ t ∧ t ≤ 2) ∧ profit t 0 = 3*t := by
  unfold Plant profit
  grind

/-!
Theorem. At the endpoint of the first pivot, increasing y while keeping the
first product fixed allows a further step of two. Each unit adds two to profit.

Proof. The machine slack is now two and the second product limit is three.
Thus machine time runs out first. Substituting x equal to two leaves a
constant profit of six and a variable term twice the new step.
-/

theorem secondPivot (t : Rat) :
    (Plant 2 t ↔ 0 ≤ t ∧ t ≤ 2) ∧ profit 2 t = 6 + 2*t := by
  unfold Plant profit
  grind

/-!
Workshop. Use the final two zero slacks as the independent variables and
recover an optimality certificate from the objective row.

Hint. Write s for unused machine time and r for unused first-product capacity.

Solution. Solving for production gives {lit}`x = 2 - r` and {lit}`y = 2 + r - s`.
Substitute these expressions into profit to obtain {lit}`10 - r - 2s`. Both
slacks are nonnegative, so increasing either from zero cannot improve profit.
-/

theorem finalDictionary (x y r s : Rat) (p : Plant x y)
    (hr : r = 2-x) (hs : s = 4-x-y) :
    x = 2-r ∧ y = 2+r-s ∧ profit x y = 10-r-2*s ∧ profit x y ≤ 10 := by
  unfold Plant at p
  unfold profit
  grind

/-!
## 11. The value of another hour

[Page 24](books/LinearOptimization.pdf#page=24)

Replace the time budget four by a variable h. A shadow price describes the
change in the optimal value per unit of extra resource while the same
constraints remain tight.

Scope. We determine the optimal value for all nonnegative rational budgets.
At transition points the adjacent formulas agree.
-/

def Budget (h x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ h ∧ x ≤ 2 ∧ y ≤ 3

def Best (h value : Rat) : Prop :=
  (∃ x y, Budget h x y ∧ profit x y = value) ∧
  ∀ x y, Budget h x y → profit x y ≤ value

/-!
Example. With at most two hours, the optimal value is three times the budget.

Proof. Each unit of either product earns at most three, hence the profit is
at most three times total time. Assign all available time to the first
product. Its limit is respected throughout this range and the bound is met.
-/

theorem scarce (h : Rat) (hl : 0 ≤ h) (hu : h ≤ 2) : Best h (3*h) := by
  refine ⟨⟨h, 0, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
Theorem. Between two and five hours the optimal value is {lit}`2h + 2`.

Proof. Double the time budget and add the first product limit to bound profit.
Fill the first product limit and allocate the remaining {lit}`h - 2` hours to the
second. This amount is between zero and three. The two tight constraints
make the bound exact.
-/

theorem intermediate (h : Rat) (hl : 2 ≤ h) (hu : h ≤ 5) : Best h (2*h + 2) := by
  refine ⟨⟨2, h-2, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
Exercise. Show that every budget of at least five hours has value twelve.

Hint. Ignore the shared machine for an upper bound.

Solution. The two individual limits yield profit at most six plus six.
Producing at both limits requires five hours, so from five hours onward
twelve is both attainable and optimal. The formulas just proved
give a smaller value at every nonnegative budget below five.
-/

theorem saturated (h : Rat) (hl : 5 ≤ h) : Best h 12 := by
  refine ⟨⟨2, 3, ?_⟩, ?_⟩
  · unfold Budget profit
    grind
  · intro x y p
    unfold Budget at p
    unfold profit
    grind

/-!
## 12. Protecting a plan against uncertainty

[Page 26](books/LinearOptimization.pdf#page=26)

Suppose the first unit price is an unknown p between l and h. An exposure
x may be positive for inventory or negative for a short position. We want
an inequality {lit}`p x + y ≤ b` to hold for every admissible price.

Scope. One scalar coefficient varies over a closed interval. The decision is
fixed before the price becomes known.
-/

def Protected (l h x y b : Rat) : Prop :=
  ∀ p : Rat, l ≤ p → p ≤ h → p*x + y ≤ b

/-!
Lemma. With nonnegative exposure, checking the upper endpoint suffices.

Proof. Multiply the price bound {lit}`p ≤ h` by nonnegative x. Adding the fixed
term y preserves the comparison, so any upper bound at h holds at p.
-/

theorem protectLong (l h x y b : Rat) (hx : 0 ≤ x) (hh : h*x+y ≤ b) :
    Protected l h x y b := by
  intro p _ hp
  have := Rat.mul_le_mul_of_nonneg_left hp hx
  grind

/-!
Theorem. For either sign of exposure and an ordered interval, protection is
equivalent to checking just the two endpoint inequalities.

Proof. Protection includes both endpoints. Conversely use the upper endpoint
for a nonnegative exposure. For a negative exposure multiply {lit}`l ≤ p` by
{lit}`-x` and negate the result to obtain {lit}`p x ≤ l x`. The lower endpoint now
provides the required bound.
-/

theorem endpointTest (l h x y b : Rat) (hl : l ≤ h) :
    Protected l h x y b ↔ l*x+y ≤ b ∧ h*x+y ≤ b := by
  constructor
  · intro hp
    exact ⟨hp l (by grind) hl, hp h hl (by grind)⟩
  · rintro ⟨left, right⟩
    by_cases hx : 0 ≤ x
    · exact protectLong l h x y b hx right
    · intro p hp _
      have := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ -x by grind)
      grind

/-!
Workshop. Can a nominal price test at the midpoint miss a violation?

Hint. Choose the price interval from minus one to one and a positive exposure.

Solution. With exposure two, fixed term zero and allowance one, the midpoint
price gives load zero. At the upper endpoint the load is two, which exceeds
the allowance. The nominal test accepts an unprotected plan.
-/

theorem nominalFails : (0 : Rat)*2+0 ≤ 1 ∧ ¬Protected (-1) 1 2 0 1 := by
  rw [endpointTest _ _ _ _ _ (by grind)]
  grind

/-!
## 13. A zero-sum game

[Page 28](books/LinearOptimization.pdf#page=28)

Two players each choose heads or tails. The first earns one for matching and
loses one otherwise. Each independently chooses heads with probability p or q,
respectively. The first player seeks to maximize the expected payoff and the
second seeks to minimize it.

Scope. Probabilities are rational numbers in the unit interval. The algebraic
identities extend to arbitrary rationals. A guarantee is required against
every admissible strategy of the opponent.
-/

def payoff (p q : Rat) : Rat :=
  p*q + (1-p)*(1-q) - p*(1-q) - (1-p)*q

/-!
Lemma. Expected payoff factors as {lit}`(2p - 1)(2q - 1)`.

Proof. The two positive terms represent the matching outcomes. Subtract the
two mismatch probabilities and collect terms. The resulting expression is
{lit}`4pq - 2p - 2q + 1`, which factors as claimed.
-/

theorem biasProduct (p q : Rat) : payoff p q = (2*p-1)*(2*q-1) := by
  unfold payoff
  grind

/-!
Theorem. Fair play by either participant forces a zero payoff, giving
matching lower and upper guarantees.

Proof. Set either probability to one half in the product formula. Its factor
vanishes, independently of the opposing choice. Thus the first can guarantee
at least zero and the second can limit the first to at most zero.
-/

theorem fairSaddle (p q : Rat) : payoff (1/2) q = 0 ∧ payoff p (1/2) = 0 := by
  rw [biasProduct, biasProduct]
  grind

/-!
Exercise. Can a biased first player guarantee a nonnegative payoff?

Hint. The opponent can choose either pure strategy.

Solution. Against tails the payoff is {lit}`1 - 2p` and against heads it is
{lit}`2p - 1`. Both can be nonnegative only when p is one half. Conversely fair
play forces zero against every strategy by the previous theorem.
-/

theorem uniqueGuarantee (p : Rat) :
    (∀ q : Rat, 0 ≤ q → q ≤ 1 → 0 ≤ payoff p q) ↔ p = 1/2 := by
  constructor
  · intro h
    have low := h 0 (by grind) (by grind)
    have high := h 1 (by grind) (by grind)
    rw [biasProduct] at low high
    grind
  · intro h q _ _
    rw [h, (fairSaddle p q).1]
    grind

/-!
## 14. A finite list of bounds

[Page 30](books/LinearOptimization.pdf#page=30)

A shift can start at or after every delivery and at or before every
crew departure. List the arrival times in L and the departure times in U.
An admissible start z lies above every entry of L and below every entry
of U. This is the elimination step of Lesson 3 with no limit on list length.

Scope. Both lists are finite and may be empty. Endpoints are included.
Restricting to rational times ensures that a chosen endpoint is admissible.
-/

def Window (L U : List Rat) (z : Rat) : Prop :=
  (∀ a ∈ L, a ≤ z) ∧ (∀ b ∈ U, z ≤ b)

/-!
Lemma. Every nonempty list has a largest entry.

Proof. Retain one entry as a candidate and inspect the others in turn.
With none left, the candidate wins. Otherwise find the winner among the
remaining entries and compare it with the candidate. Keep the larger.
A tie permits either choice. The winner belongs to the original list,
a fact we will need when selecting a constraint to price.
-/

theorem largest (L : List Rat) (ne : L ≠ []) :
    ∃ a ∈ L, ∀ b ∈ L, b ≤ a := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    obtain ⟨y, hy, top⟩ := ih h
    by_cases e : x ≤ y
    · exact ⟨y, by simp [hy], by simpa only [List.forall_mem_cons] using And.intro e top⟩
    refine ⟨x, by simp, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · grind
    · have := top b hb
      grind

/-!
Exercise. Prove the corresponding assertion for a smallest entry without
a second induction.

Hint. What happens to the order when a time is negated?

Solution. Negate each entry. A largest entry of that new list is the
negative of some original entry b. For any original a, the comparison
between their negatives gives b at most a. Membership in the original
list follows by unpacking membership in the mapped list.
-/

theorem smallest (U : List Rat) (ne : U ≠ []) :
    ∃ b ∈ U, ∀ a ∈ U, b ≤ a := by
  obtain ⟨k, hk, top⟩ := largest (U.map (fun x => -x)) (by simp [ne])
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
  refine ⟨b, hb, ?_⟩
  intro a ha
  have := top (-a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
  grind

/-!
## 15. Elimination and a theorem of alternatives

[Page 32](books/LinearOptimization.pdf#page=32)

A scheduler can defend an answer in two ways. Supply a start time that
works, or name a delivery that arrives after some crew must leave.
A certificate of failure should still be convincing to someone who has
never run the scheduling algorithm.

Scope. This is the complete alternative for one variable in solved form.
An inequality with zero coefficient must be checked separately as a
constant condition before one forms the two lists.
-/

/-!
Theorem. A start exists exactly when every lower bound is at most every
upper bound.

Proof. Given a start, compare any lower and upper bound through it.
Conversely, if there are lower bounds, use their largest member.
Every upper bound covers it by the assumed comparisons. If only upper
bounds exist, their smallest member works. When both lists are empty
zero will do. In particular, an empty family of comparisons causes no
exception to the criterion.
-/

theorem projectWindow (L U : List Rat) :
    (∃ z, Window L U z) ↔ ∀ a ∈ L, ∀ b ∈ U, a ≤ b := by
  constructor
  · rintro ⟨z, lo, hi⟩ a ha b hb
    have := lo a ha
    have := hi b hb
    grind
  · intro h
    by_cases el : L = []
    · subst L
      by_cases eu : U = []
      · subst U
        exact ⟨0, by simp [Window]⟩
      obtain ⟨b, _, low⟩ := smallest U eu
      exact ⟨b, by simp, low⟩
    obtain ⟨a, ha, top⟩ := largest L el
    exact ⟨a, top, h a ha⟩

/-!
Corollary. A window is infeasible exactly when some lower bound a exceeds
some upper bound b. The two offending rows alone give a Farkas certificate.

Proof. Negate the preceding criterion. A failed universal comparison
provides a pair with b strictly below a. In upper-bound form the rows
are minus z at most minus a and z at most b. Adding with unit prices gives
zero at most a negative number. Conversely such a pair contradicts
any proposed start by transitivity.
-/

theorem conflict (L U : List Rat) :
    (¬∃ z, Window L U z) ↔
      ∃ a ∈ L, ∃ b ∈ U, b < a ∧ (-a) + b < 0 := by
  rw [projectWindow]
  grind

/-!
Workshop. Find a minimal conflict when deliveries arrive at 1, 5 and 3
and crews leave at 7 and 4. Show that each selected bound alone works.

Hint. Look at the latest arrival and earliest departure.

Solution. Arrival at five conflicts with departure at four. Taken alone
the first admits five and the second admits four. Thus neither of the
two selected inequalities can be deleted from this certificate.
-/

theorem missedShift :
    (¬∃ z, Window [1,5,3] [7,4] z) ∧
      Window [5] [] 5 ∧ Window [] [4] 4 := by
  refine ⟨(conflict _ _).mpr ⟨5, by simp, 4, by simp, ?_⟩, ?_⟩
  · grind
  · simp [Window]

/-!
## 16. Attainment and a matching price

[Page 34](books/LinearOptimization.pdf#page=34)

Now pay one unit per hour of delay. Maximizing z rewards the latest possible
start. A feasible point alone gives a lower bound on the optimum. Any crew
departure gives an upper bound because z cannot exceed it. When these two
numbers agree, the schedule and the price certify each other.

Scope. We prove strong duality for feasible windows with objective z
and at least one upper bound.
A price certificate here selects one upper row with weight one and
assigns zero to every other row. The formal witness is the value of
a binding departure. If it occurs twice, choose either occurrence. Lesson 18 treats general matrix bounds.
-/

/-!
Theorem. If the upper list is nonempty and the window is feasible,
some upper entry is itself feasible and dominates every feasible start.

Proof. Take the earliest departure b. All lower bounds precede some
known feasible start, which itself precedes or equals b. Thus the
lower bounds hold at b. The definition of earliest supplies the other
half of feasibility. Any competing start must obey the row for b. This
also constructs the promised unit price on an active constraint.
-/

theorem windowDuality (L U : List Rat) (ok : ∃ z, Window L U z)
    (ne : U ≠ []) : ∃ b ∈ U, Window L U b ∧
      ∀ t, Window L U t → t ≤ b := by
  obtain ⟨b, hb, low⟩ := smallest U ne
  refine ⟨b, hb, ⟨?_, low⟩, fun _ ht => ht.2 b hb⟩
  exact fun a ha => (projectWindow L U).mp ok a ha b hb

/-!
Exercise. What if no crew leaves? Prove that any target can be beaten.

Hint. Adjoin a new lower bound strictly above the target.

Solution. Put the target plus one at the front of the lower list.
There are still no upper bounds, so every required pairwise comparison
holds. A start in this new window respects the original list and beats
the target by at least one.
-/

theorem noDeadline (L : List Rat) (goal : Rat) :
    ∃ z, Window L [] z ∧ goal < z := by
  obtain ⟨z, lo, hi⟩ :=
    (projectWindow ((goal+1) :: L) []).mpr (by simp)
  have := lo (goal+1) (by simp)
  exact ⟨z, ⟨fun a ha => lo a (by simp [ha]), hi⟩, by grind⟩

/-!
Example. For arrivals at two and five and departures at nine, six
and eight, the unique latest start is six.

Proof. Six respects all five inequalities. The middle departure
supplies a bound of six for every competitor. A competitor reaches
that bound precisely by starting at six.
-/

theorem latestShift :
    Window [2,5] [9,6,8] 6 ∧
    ∀ z, Window [2,5] [9,6,8] z → z ≤ 6 := by
  exact ⟨by simp [Window] <;> grind, fun _ h => h.2 6 (by simp)⟩

/-!
## 17. Finite sums and a change of order

[Page 36](books/LinearOptimization.pdf#page=36)

For a factory with many products, write A i j for the amount of resource i
needed by one unit of product j. To value all consumption, one accountant
works down each column and another across each row. Their agreement
will let us turn many individual constraints into a single bound.

Notation. A list I contains the row labels and J the column labels. A sum
over a list adds the first contribution to the sum over the remaining
labels. The empty sum is zero. In Lean, {lit}`fun i => f i + g i` denotes
the function taking i to the indicated sum.

Scope. Labels are natural numbers. A repeated label contributes once
per occurrence. Use distinct labels for independently adjustable rows
or columns. Every sum below is finite.
-/

def sigma (I : List Nat) (f : Nat → Rat) : Rat :=
  match I with
  | [] => 0
  | i :: is => f i + sigma is f

/-!
Lemma. Summing a pointwise sum gives the sum of the two totals.

Proof. The identity starts with three zero totals. When we prepend i,
the left total gains the sum of the two new contributions. The right
totals gain exactly those contributions separately. Reassociating and
commuting the middle two terms puts the expressions in the same order.
-/

theorem sumPair (I : List Nat) (f g : Nat → Rat) :
    sigma I (fun i => f i + g i) = sigma I f + sigma I g := by
  induction I with
  | nil => simp only [sigma]; grind
  | cons i is ih => simp only [sigma, ih]; grind

/-!
Exercise. Move a constant factor outside a finite sum. Does the factor
need a sign condition?

Hint. Separate equality from the order argument in Lesson 7.

Solution. Both sides vanish for no terms. For a first term and a tail,
apply the induction hypothesis to the tail and distribute the constant
over their sum. Distributivity is valid for factors of either sign.
-/

theorem sumScale (I : List Nat) (k : Rat) (f : Nat → Rat) :
    sigma I (fun i => k * f i) = k * sigma I f := by
  induction I with
  | nil => simp [sigma]
  | cons i is ih => simp only [sigma, ih]; grind

/-!
Theorem. Summing a rectangular table by rows gives the same answer
as summing by columns.

Proof. Induct on the row list. With no rows each column contributes
zero, so adding the columns gives zero by induction on their number.
Prepend one row. Each column now has two contributions, from that row
and the rest. Split their sum by the lemma. The first total is exactly
the new row sum. The second agrees with the remaining row sums by
induction.
-/

theorem exchange (I J : List Nat) (F : Nat → Nat → Rat) :
    sigma I (fun i => sigma J (F i)) =
      sigma J (fun j => sigma I (fun i => F i j)) := by
  induction I with
  | nil =>
    simp only [sigma]
    induction J with
    | nil => rfl
    | cons j js ih => simp only [sigma, ← ih]; grind
  | cons i is ih =>
    simp only [sigma]
    rw [sumPair, ih]

/-!
## 18. Weak duality in any finite dimension

[Page 38](books/LinearOptimization.pdf#page=38)

The primal problem chooses nonnegative quantities x to maximize their
total revenue at unit prices c. Its row loads must fit capacities b.
The dual problem chooses nonnegative resource prices w to minimize
the total price of capacity. Each product must consume resources worth
at least its revenue.

Definition. Write Ax for the vector of row loads. The transpose exchanges
rows with columns, so the jth entry of the transposed matrix applied to
w is the resource cost of one unit of j. A dot product sums products of
corresponding coordinates. In Lean we pass the index list explicitly.

Scope. All coefficients are rational. Each side has finitely many
nonnegative decision variables. Unlike the unrestricted variables of
Lesson 7, these allow a one-sided comparison in each dual constraint.
-/

def dot (I : List Nat) (x y : Nat → Rat) : Rat :=
  sigma I (fun i => x i * y i)

def cost (I : List Nat) (A : Nat → Nat → Rat) (w : Nat → Rat)
    (j : Nat) : Rat := dot I w (fun i => A i j)

def Primal (I J : List Nat) (A : Nat → Nat → Rat)
    (b x : Nat → Rat) : Prop :=
  (∀ j ∈ J, 0 ≤ x j) ∧ (∀ i ∈ I, dot J x (A i) ≤ b i)

def Dual (I J : List Nat) (A : Nat → Nat → Rat)
    (c w : Nat → Rat) : Prop :=
  (∀ i ∈ I, 0 ≤ w i) ∧ (∀ j ∈ J, c j ≤ cost I A w j)

/-!
Lemma. The cost of the resources used equals the sum of unit resource
costs times quantities produced.

Proof. Expand each row load and move its price inside the sum. The
contribution at position i,j is the product of the price, the quantity
and the matrix entry. Exchange the sums, reorder the three factors
and take each quantity outside the sum over rows.
-/

theorem accounting (I J : List Nat) (A : Nat → Nat → Rat)
    (x w : Nat → Rat) :
    dot I w (fun i => dot J x (A i)) = dot J x (cost I A w) := by
  let F := fun i j => w i * (x j * A i j)
  have col (j : Nat) : sigma I (fun i => F i j) =
      x j * cost I A w j := by
    unfold cost dot
    rw [← sumScale]
    congr 1
    funext i
    unfold F
    grind
  unfold dot
  simp only [← sumScale]
  exact (exchange I J F).trans (congrArg (sigma J) (funext col))

/-!
Exercise. Show that increasing entries cannot decrease a dot product
when the other vector is nonnegative.

Hint. Induct on the list of entries, restricting both hypotheses to
its tail.

Solution. There is no change in an empty sum. At the first entry,
multiply the comparison by the nonnegative weight. Add that result to
the tail inequality. The sign matters exactly at the multiplication.
-/

theorem dotBound (I : List Nat) (w f g : Nat → Rat)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h : ∀ i ∈ I, f i ≤ g i) :
    dot I w f ≤ dot I w g := by
  unfold dot
  induction I with
  | nil => simp [sigma]
  | cons i is ih =>
    simp only [List.forall_mem_cons] at hw h
    have := Rat.mul_le_mul_of_nonneg_left h.1 hw.1
    have := ih hw.2 h.2
    simp only [sigma]
    grind

/-!
Theorem. Any feasible primal revenue is at most any feasible dual cost.

Proof. Replace each product revenue by its resource cost. The dot
product can only increase because quantities are nonnegative. By the
accounting lemma the result equals the price of resources used. Replacing
their loads by capacities can only increase that price because the
resource prices are nonnegative. The two comparisons give the bound.
-/

theorem matrixWeakDuality (I J : List Nat) (A : Nat → Nat → Rat)
    (b c x w : Nat → Rat) (p : Primal I J A b x) (q : Dual I J A c w) :
    dot J x c ≤ dot I w b := by
  have left := dotBound J x c (cost I A w) p.1 q.2
  have right := dotBound I w (fun i => dot J x (A i)) b q.1 p.2
  rw [accounting] at right
  exact Rat.le_trans left right

/-!
## 19. When the two accounts agree

[Page 40](books/LinearOptimization.pdf#page=40)

Read the two comparisons of Lesson 18 backwards. If the final bill
equals revenue, neither comparison can have lost anything. A resource
with spare capacity must be free. A product whose cost exceeds its
revenue must be absent. These are the two complementary slackness rules.

Scope. The two matrix conclusions assume primal and dual feasibility. This test
checks a supplied pair. It does not construct an optimal pair for every
matrix. General existence would require an additional argument.
-/

/-!
Lemma. For nonnegative weights and ordered entries, equal dot products
are equivalent to equality at every entry with nonzero weight.

Proof. Split off the first term. Its contribution and the tail total
can each only increase. The increases can sum to zero only if both
are zero. Apply the single-row identity from Lesson 9 and the induction
hypothesis. Conversely those two equalities add to the desired equality.
The empty list gives zero on both sides and has no conditions to check.
-/

theorem dotTight (I : List Nat) (w f g : Nat → Rat)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h : ∀ i ∈ I, f i ≤ g i) :
    dot I w f = dot I w g ↔ ∀ i ∈ I, w i = 0 ∨ f i = g i := by
  induction I with
  | nil => simp [dot, sigma]
  | cons i is ih =>
    simp only [List.forall_mem_cons] at hw h ⊢
    have head := Rat.mul_le_mul_of_nonneg_left h.1 hw.1
    have tail := dotBound is w f g hw.2 h.2
    rw [← rowEquality, ← ih hw.2 h.2]
    unfold dot at *
    simp only [sigma]
    grind

/-!
Theorem. A feasible pair has equal objective values exactly when each
positive quantity earns its unit resource cost and each positive price
belongs to a fully used resource.

Proof. Put the cost of the actual loads between the two objectives.
By weak duality's two comparisons, the endpoints coincide precisely
when both intermediate comparisons are equalities. Apply the lemma to
the quantities and to the prices. The accounting identity identifies
the two expressions for the intermediate value.
-/

theorem matrixSlackness (I J : List Nat) (A : Nat → Nat → Rat)
    (b c x w : Nat → Rat) (p : Primal I J A b x) (q : Dual I J A c w) :
    dot J x c = dot I w b ↔
      (∀ j ∈ J, x j = 0 ∨ c j = cost I A w j) ∧
      (∀ i ∈ I, w i = 0 ∨ dot J x (A i) = b i) := by
  have l := dotBound J x c (cost I A w) p.1 q.2
  have r := dotBound I w (fun i => dot J x (A i)) b q.1 p.2
  rw [← dotTight J x c (cost I A w) p.1 q.2,
    ← dotTight I w (fun i => dot J x (A i)) b q.1 p.2]
  rw [accounting] at r ⊢
  grind

/-!
Workshop. Given a feasible pair with matching values, prove that no
other feasible plan earns more and no other feasible pricing costs less.

Hint. Apply weak duality twice, changing just one member of the pair
at a time.

Solution. Price a competing plan with the original prices. Its revenue
is bounded by the original bill, which equals the original revenue.
Next hold the original plan fixed. Any competing bill covers that
revenue, so it must reach at least the original bill.
-/

theorem bothOptimal (I J : List Nat) (A : Nat → Nat → Rat)
    (b c x w : Nat → Rat) (p : Primal I J A b x) (q : Dual I J A c w)
    (matchValue : dot J x c = dot I w b) :
    (∀ y, Primal I J A b y → dot J y c ≤ dot J x c) ∧
    (∀ v, Dual I J A c v → dot I w b ≤ dot I v b) := by
  constructor
  · intro y h
    rw [matchValue]
    exact matrixWeakDuality I J A b c y w h q
  · intro v h
    rw [← matchValue]
    exact matrixWeakDuality I J A b c x v p h

/-!
## 20. A primal and dual pair for every budget

[Page 42](books/LinearOptimization.pdf#page=42)

Return to the factory. The three resources are machine time, capacity
for the first product and capacity for the second. In that order the
rows of the matrix are (1,1), (1,0) and (0,1). Unit revenues are 3 and 2.
We will construct optimal plans and prices simultaneously for every
nonnegative machine budget h.

Notation. Row and column labels start at zero. The two helper functions
below store a pair or triple in a function on natural numbers. Only the
listed indices participate in the calculations.

Scope. Strong duality here covers this entire one-parameter family,
including zero and both transition budgets. It does not assert uniqueness
of the resource prices.
-/

def pair (x y : Rat) (j : Nat) := if j = 0 then x else y

def triple (t r s : Rat) (i : Nat) :=
  if i = 0 then t else if i = 1 then r else s

def factory (i j : Nat) : Rat :=
  if i = 0 then 1 else if i = 1 then pair 1 0 j else pair 0 1 j

def MatchPlan (h x y t r s : Rat) : Prop :=
  Primal [0,1,2] [0,1] factory (triple h 2 3) (pair x y) ∧
  Dual [0,1,2] [0,1] factory (pair 3 2) (triple t r s) ∧
  dot [0,1] (pair x y) (pair 3 2) =
    dot [0,1,2] (triple t r s) (triple h 2 3)

/-!
Lemma. A match means budget feasibility, nonnegative prices t,r,s,
unit costs at least 3 and 2 respectively, and equality of revenue and
the capacity bill.

Proof. Each column consumes one machine hour. The first uses one
unit of the first capacity and none of the second, so it costs t plus r.
The other costs t plus s. The three row loads are x plus y, x and y.
Multiplying prices by the corresponding capacities and adding gives
the bill. Expanding the revenue in the same order gives the criterion.
-/

theorem matchTest (h x y t r s : Rat) :
    MatchPlan h x y t r s ↔ Budget h x y ∧
      0 ≤ t ∧ 0 ≤ r ∧ 0 ≤ s ∧ 3 ≤ t+r ∧ 2 ≤ t+s ∧
      3*x + 2*y = t*h + 2*r + 3*s := by
  simp [MatchPlan, Primal, Dual, cost, dot, sigma,
    Budget, pair, triple, factory]
  grind

/-!
Theorem. For every nonnegative time budget a matching primal and dual
pair exists.

Proof. Up to two hours produce only the first product. At prices
(3,0,0) the machine alone covers both revenues and costs three times
the hours. Between two and five, keep the first product at two and use
the remaining time for the second. Prices (2,1,0) give the exact bill
twice the hours plus two. Above five, saturate both individual capacities.
At (0,3,2) the bill is twelve. All prices are nonnegative and each plan
meets the limits in its range. Lesson 19 now certifies both sides.
-/

theorem factoryDuality (h : Rat) (hh : 0 ≤ h) :
    ∃ x y t r s, MatchPlan h x y t r s := by
  by_cases a : h ≤ 2
  · exact ⟨h, 0, 3, 0, 0, (matchTest ..).mpr (by unfold Budget; grind)⟩
  by_cases b : h ≤ 5
  · exact ⟨2, h-2, 2, 1, 0, (matchTest ..).mpr (by unfold Budget; grind)⟩
  exact ⟨2, 3, 0, 3, 2, (matchTest ..).mpr (by unfold Budget; grind)⟩

/-!
Workshop. At two hours keep production at (2,0) and the last price zero.
Determine all machine prices t and first-capacity prices r giving a match.

Hint. A positive first quantity forces equality in the first column.

Solution. The bill must equal six, so t plus r is three. The second
column requires t at least two. Nonnegativity of r forces t at most
three. Conversely each t in this interval with r equal to three minus
t meets both column bounds and produces the right bill. The kink in
the value graph therefore admits an interval of machine prices.
-/

theorem kinkPrices (t r : Rat) :
    MatchPlan 2 2 0 t r 0 ↔ 2 ≤ t ∧ t ≤ 3 ∧ r = 3-t := by
  rw [matchTest]
  unfold Budget
  grind

/-!
## 21. What changes when the selling price moves?

[Page 44](books/LinearOptimization.pdf#page=44)

A buyer now offers p for the first product. The second still earns two.
At the old optimum (2,2), the first capacity and the machine are tight.
Does the same plan still win? Instead of solving a new problem for each
price, look for a formula that proves an entire range at once.

Scope. The feasible region remains Plant. The offered price is any
rational number. Tied optima count as optimal.
-/

def revenue (p x y : Rat) : Rat := p*x + 2*y

/-!
Lemma. The loss relative to (2,2) equals twice the unused machine
time plus the first product's unused capacity multiplied by (p − 2).

Proof. Expand both slack terms. The two contributions involving twice
the first quantity cancel, leaving twice p plus four minus the actual
revenue. The identity requires no sign assumptions.
-/

theorem lossIdentity (p x y : Rat) :
    revenue p 2 2 - revenue p x y = 2*(4-x-y) + (p-2)*(2-x) := by
  unfold revenue
  grind

/-!
Theorem. The old plan maximizes revenue exactly when p is at least two.

Proof. The candidate is feasible by Lesson 1. Both slacks are
nonnegative. At any price at least two, the loss
formula is a sum of nonnegative terms. For necessity compare with
(1,3), which trades one first unit for one second unit. It gains two
and loses p. If the old plan is optimal that trade cannot gain money.
-/

theorem priceRange (p : Rat) :
    (∀ x y, Plant x y → revenue p x y ≤ revenue p 2 2) ↔ 2 ≤ p := by
  constructor
  · intro h
    have := h 1 3 (by unfold Plant; grind)
    unfold revenue at this
    grind
  · intro hp x y h
    unfold Plant at h
    have := Rat.mul_le_mul_of_nonneg_left
      (show 0 ≤ 2-x by grind) (show 0 ≤ p-2 by grind)
    have := lossIdentity p x y
    grind

/-!
Exercise. Find the entire set of winning plans at the threshold.

Hint. One term in the loss vanishes for every feasible plan.

Solution. At price two revenue is twice total output, giving eight
at (2,2). The winning
plans exhaust the four hours. Substitute four minus x for y. The
second cap forces x at least one, the first forces x at most two,
and every point on that segment satisfies the remaining inequalities.
-/

theorem winningEdge (x y : Rat) :
    (Plant x y ∧ revenue 2 x y = 8) ↔
      1 ≤ x ∧ x ≤ 2 ∧ y = 4-x := by
  unfold Plant revenue
  grind

/-!
## 22. A transportation table

[Page 46](books/LinearOptimization.pdf#page=46)

Two depots supply five and four crates. Two shops need three and six.
Let a,b be the shipments from the first depot to the first and second
shops, and c,d those from the second. Route costs in that order are
one, four, three and two. The objective here is to minimize expense.

Scope. Shipments are nonnegative rationals. The optimum happens to be
integral. The argument does not assume that all transportation models
have an integral solution.
-/

def Ships (a b c d : Rat) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a+b = 5 ∧ c+d = 4 ∧ a+c = 3 ∧ b+d = 6

def expense (a b c d : Rat) := a + 4*b + 3*c + 2*d

/-!
Lemma. The northwest shipment determines the whole table. Its possible
values form the interval from zero to three.

Proof. The first depot gives b equal to five minus a. The first shop
gives c equal to three minus a. The second depot now gives d equal to
one plus a. The remaining shop equation follows by adding. The only
effective bounds are nonnegativity of a and of c. Substitution verifies
that these formulas also build a feasible table.
-/

theorem shipmentLine (a b c d : Rat) :
    Ships a b c d ↔ 0 ≤ a ∧ a ≤ 3 ∧ b = 5-a ∧ c = 3-a ∧ d = 1+a := by
  unfold Ships
  grind

/-!
Theorem. The minimum expense is nineteen, achieved uniquely by
shipping (3,2,0,4).

Proof. Substitute the three recovered entries. Expense is 31 minus
four times a. Each extra northwest crate saves four, so take a as
large as possible. Three is attainable and gives nineteen. Equality
forces a to equal three and fixes all remaining entries.
-/

theorem shippingOptimum :
    (Ships 3 2 0 4 ∧ expense 3 2 0 4 = 19) ∧
    ∀ a b c d, Ships a b c d →
      19 ≤ expense a b c d ∧
      (expense a b c d = 19 ↔ a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 4) := by
  unfold Ships expense
  grind

/-!
Workshop. Give a second certificate. Price the two depots at 4 and 2
and the two shops at minus 3 and zero. How much does that leave unpaid?

Hint. Add the two endpoint prices on each route.

Solution. The route prices are 1, 4, minus 1 and 2. They are at most
the route costs. The only difference is four on the southwest route.
The endpoint bill is four times five plus two times four minus three
times three, or nineteen. Thus actual expense is nineteen plus four
times c, which also explains why that route must be empty at optimum.
-/

theorem transportGap (a b c d : Rat) (p : Ships a b c d) :
    ((4 : Rat)-3 ≤ 1 ∧ (4 : Rat)+0 ≤ 4 ∧
      (2 : Rat)-3 ≤ 3 ∧ (2 : Rat)+0 ≤ 2) ∧
    expense a b c d = 4*5 + 2*4 - 3*3 + 4*c ∧
    (expense a b c d = 19 ↔ c = 0) := by
  unfold Ships at p
  unfold expense
  grind

/-!
## 23. Flows and cuts

[Page 48](books/LinearOptimization.pdf#page=48)

A source sends a units to an upper station and b to a lower one.
The upper station forwards c to the lower station and d to the sink.
The lower station sends e to the sink. Capacities for a,b,c,d,e are
3,2,2,2,4. A flow conserves material at each intermediate station.
Its value is the amount leaving the source.

Definition. A cut separates the source from the sink. Its capacity
adds the capacities of the arrows crossing from the source side to
the sink side. Reverse crossings subtract from net flow.

Scope. We prove equality of a maximum flow and a specific cut capacity
on this network. We do not assume the general max-flow min-cut theorem.
-/

def Flow (a b c d e : Rat) : Prop :=
  0 ≤ a ∧ a ≤ 3 ∧ 0 ≤ b ∧ b ≤ 2 ∧ 0 ≤ c ∧ c ≤ 2 ∧
  0 ≤ d ∧ d ≤ 2 ∧ 0 ≤ e ∧ e ≤ 4 ∧ a = c+d ∧ b+c = e

/-!
Lemma. Net flow across each of the four possible cuts is the source
value.

Proof. Keep the source alone, then include just the upper station,
just the lower station, or both. The resulting net flows are a plus b,
b plus c plus d, a plus e minus c, and d plus e. Substitute the two
balance equations to recover the same value every time. The outgoing
capacities in this order are five, six, seven and six. In the third
case the transfer points back across the cut, so its capacity is omitted.
The source cut therefore has the smallest capacity.
-/

theorem fourCuts (a b c d e : Rat) (h : Flow a b c d e) :
    a+b = b+c+d ∧ a+b = a+e-c ∧ a+b = d+e ∧
    (3+2 : Rat) ≤ 2+2+2 ∧ (3+2 : Rat) ≤ 3+4 ∧ (3+2 : Rat) ≤ 2+4 := by
  unfold Flow at h
  grind

/-!
Example. A feasible flow of value five saturates the source cut.

Proof. Send three along the upper branch and two along the lower.
Transfer one unit from upper to lower. The sink receives two and
three. These choices satisfy both balances and every capacity.
The two source arcs together carry their full capacity of five.
-/

theorem fullFlow : Flow 3 2 1 2 3 ∧ (3 : Rat)+2 = 5 := by
  unfold Flow
  grind

/-!
Workshop. Prove optimality of the example and characterize every
maximum flow. Is the transfer between stations determined?

Hint. Saturate the source cut first, then use conservation.

Solution. The source cut has capacity five. Attaining it forces
a and b to be three and two. Then d is three minus c and e is two
plus c. The upper exit limits c from below by one and the transfer
and lower exit limit it from above by two. Conversely the whole
interval works, so the transfer can vary.
-/

theorem optimalFlows (a b c d e : Rat) :
    (Flow a b c d e → a+b ≤ 5) ∧
    ((Flow a b c d e ∧ a+b = 5) ↔
      a = 3 ∧ b = 2 ∧ 1 ≤ c ∧ c ≤ 2 ∧ d = 3-c ∧ e = 2+c) := by
  unfold Flow
  grind

/-!
## 24. A pivot with no motion

[Page 50](books/LinearOptimization.pdf#page=50)

Maximize x plus y subject to nonnegative quantities and three upper
bounds. The first product is capped at one, the second is capped at
one and their sum is capped at one. Write r, s and t for the respective
slacks. The last bound makes both individual limits redundant. Keeping
them reveals a danger in the simplex method.

Definition. In a dictionary, the basic variables appear on the left,
each expressed in the nonbasic variables on the right. Setting every
nonbasic variable to zero gives the basic solution. It is degenerate
when a basic variable also vanishes. A pivot exchanges a basic and a
nonbasic variable by solving one equation and substituting in the others.

Scope. We exhibit a tied ratio test and a zero step in a particular
dictionary. These events alone do not prove cycling.
-/

def Corner (x y r s t : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧
  r = 1-x ∧ s = 1-y ∧ t = 1-x-y

/-!
Example. Raise x from zero with y fixed at zero. At the maximum
step of one both r and t vanish.

Proof. The first and third slacks both equal one minus the step,
while the second stays one. Neither decreasing slack can go negative.
At one both are zero. If r leaves the basis, x, s and t are basic,
so the zero value of t witnesses degeneracy.
-/

theorem ratioTie (x : Rat) :
    (Corner x 0 (1-x) 1 (1-x) ↔ 0 ≤ x ∧ x ≤ 1) ∧
    Corner 1 0 0 1 0 := by
  unfold Corner
  grind

/-!
Theorem. Holding r at zero prevents any positive step of y, even
though the objective written in r and y is one minus r plus y.

Proof. The first slack equation forces x to equal one. Then t equals
minus y. Nonnegativity of both t and y forces them both to vanish.
Pivoting y in and t out replaces y by r minus t in the dictionary.
At r and t equal to zero the new solution is the same point.
-/

theorem zeroStep (x y r s t : Rat) (h : Corner x y r s t) :
    x+y = 1-r+y ∧ y = r-t ∧
    (r = 0 → x = 1 ∧ y = 0 ∧ s = 1 ∧ t = 0) := by
  unfold Corner at h
  grind

/-!
Exercise. After the exchange, certify the optimal objective and
describe exactly which feasible points attain it.

Hint. Eliminate y from the old objective using the new dictionary.

Solution. Substitute r minus t for y. The terms in r cancel, giving
one minus t. Thus the objective cannot exceed one and it reaches one
exactly when the shared slack is zero. The example already supplies
one such point.
-/

theorem zeroReducedCost (x y r s t : Rat) (h : Corner x y r s t) :
    x+y = 1-t ∧ x+y ≤ 1 ∧ (x+y = 1 ↔ t = 0) := by
  unfold Corner at h
  grind

/-!
## 25. When crates must be whole

[Page 52](books/LinearOptimization.pdf#page=52)

Two types of sealed crates consume (2,1) and (1,2) units of two
resources. Each resource has four units available. Each crate earns
one. The relaxed model permits fractional crates. The original model
requires whole nonnegative counts. Maximizing over the larger region
gives a way to bound the smaller problem.

Scope. The relaxation uses rational variables and the discrete model
uses natural numbers. The final rounding step relies on unit revenues
and therefore on the integrality of the objective.
-/

def Relax (x y : Rat) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 2*x+y ≤ 4 ∧ x+2*y ≤ 4

def Crates (x y : Nat) : Prop := 2*x+y ≤ 4 ∧ x+2*y ≤ 4

/-!
Lemma. Every whole-crate plan is feasible in the relaxation after
converting its counts to rational numbers.

Proof. Natural counts are nonnegative. Their embedding preserves
addition, multiplication and comparison, so each resource inequality
remains true after conversion.
-/

theorem relaxCrates (x y : Nat) (h : Crates x y) :
    Relax (x : Rat) (y : Rat) := by
  unfold Relax
  unfold Crates at h
  refine ⟨Rat.natCast_nonneg, Rat.natCast_nonneg, ?_, ?_⟩
  · simpa using Rat.natCast_le_natCast.mpr h.1
  · simpa using Rat.natCast_le_natCast.mpr h.2

/-!
Theorem. The relaxation has optimal value eight thirds, attained
when each quantity is four thirds.

Proof. Add the two inequalities. Three times the objective is at
most eight. At the proposed point each resource is exhausted and
the two quantities sum to eight thirds. This meets the bound.
-/

theorem fractionalBest :
    (Relax (4/3) (4/3) ∧ (4/3 : Rat)+4/3 = 8/3) ∧
    ∀ x y, Relax x y → x+y ≤ 8/3 := by
  unfold Relax
  grind

/-!
Workshop. Find the integer optimum. Can both coordinates of the
fractional winner be rounded up independently?

Hint. Round the bound on total revenue before looking for a plan.

Solution. The summed inequality still gives three times the total
at most eight. A whole total of at least three would require at
least nine, so the total is at most two. One crate of each type
uses three units of each resource and achieves two. Rounding both
coordinates up gives (2,2), which needs six units of each resource.
-/

theorem wholeBest :
    Crates 1 1 ∧ (1 : Nat)+1 = 2 ∧ ¬Crates 2 2 ∧
    ∀ x y, Crates x y → x+y ≤ 2 := by
  unfold Crates
  refine ⟨by decide, rfl, by decide, ?_⟩
  intro x y h
  omega

/-!
[Verification and proof index](books/LinearOptimization.pdf#page=55)
-/

end MathBooks.LinearOptimization
