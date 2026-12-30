import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

noncomputable section
namespace C33
open Matrix
open scoped BigOperators Matrix

/-!
# Integer Programming

## What is an answer worth?

A production engineer hands you a spreadsheet. The first sheet specifies how much to make. The second says the proposed plan is the best possible. Which sheet do you check first?

A feasibility check follows the plan through the rows of the model. An optimality check must account for every feasible alternative, including those no one chose to list. This book studies the mathematical objects that make that second check possible. They include convex combinations, weighted inequalities, cuts in networks, prices on resources and trees of local arguments.

The two sheets come together in Chapter 24. Two products share a pair of resources. A continuous plan earns 21 and an integer plan earns 19. The difference is small enough to tempt a quick rounding argument. We will account for it exactly and determine how far a profit rate can move before a different plan is needed.

## From C7 to integer models

The prerequisite is C7, Combinatorial Optimization. We use finite sets, graphs, linear inequalities, elementary real arithmetic and the geometry of convex combinations. Readers new to Lean can first follow the mathematical pages and return to the paired formal pages later.

An integer linear program optimizes a linear expression among vectors satisfying linear restrictions and integrality requirements. A binary coordinate takes value zero or one. A mixed model also has continuous coordinates. Relaxation keeps the linear restrictions and allows specified discrete decisions to vary continuously within their bounds. A feasible point of that larger model can be operationally meaningless.

A valid inequality holds at every intended integer plan. A feasible integer witness and a matching upper bound certify a maximization claim. For minimization the directions reverse. Each chapter specifies the direction it uses. Look for the exact place where a proof relies on a discrete domain.

## The structure of the evidence

The four parts contain 24 chapters. Each chapter begins with a research question, a linked reading and a figure. Six numbered theorems follow, then an exercise with a complete solution. Each argument has a named Lean proof on the next page. The proof finder occupies pages 395–400. Its entries link to the formal pages.

The 144 theorems and 24 solutions make up the proof inventory. Each is stated with its own assumptions. The book develops established mathematics through finite examples and general statements. References place that mathematics in the research literature. Claims from the cited papers, modeling interpretations, figures and suggestions for further study are outside the formal inventory.

A statement in Lean can be checked precisely even when the wrong quantities have been modeled. When reviewing an argument, first compare its domains and inequalities with the intended decision. Then inspect the proof. These two checks answer different questions.

## Formulations

Give every auxiliary variable a physical interpretation. A product of two bits, an activation flag, a choice of technology and a depot assignment can each be represented in several ways. Compare how these representations treat fractional plans. Follow the difference between local and global strength from the first gate to a network of facilities.

## Valid inequalities

A useful cut has two obligations. Show that intended plans satisfy it and find out what the continuous relaxation was allowing. Trace the role of integrality through a rounded aggregate. Then follow the combinatorics of covers and conflicts to inequalities with coefficients larger than one.

## Networks and integrality

When can a continuous model deliver a whole shipment? Start with one price assigned to each vertex. Then use cuts to read individual coordinates and signed transfers to test independence. Transportation, matching and assignment provide three ways to connect local structure with a global certificate.

## Optimality certificates

What must accompany a numerical answer before another person can check it? Read a price vector as a claim about inequalities. Follow errors through bounded variables and follow witnesses through changes of model. Finally reconstruct a global upper bound from local assertions on a tree.

## Reading the formal pages

A definition introduces a quantity or predicate. A theorem begins with a name, followed by its parameters and its conclusion. The type of each variable is part of the claim. The integers and reals admit different division operations, and a bound that holds for one domain can fail in the other.

The tactic intro brings an assumption or variable into the proof. A rewrite replaces one side of an equality by the other. The ring tactic checks polynomial identities. The tactic linarith combines arithmetic comparisons. The tactic omega handles systems of linear integer and natural number constraints. Each successful proof produces a term checked by Lean.

Follow a branch by writing out all active hypotheses. In a finite sum, look at the type of the index before interpreting an individual coefficient. In an existence statement, try to identify the constructed witness before reading the verification of its properties.

## Shared environment

The module begins with the following imports and settings. Read definitions in their printed order. The project archive contains the complete source, dependency versions and an audit of the type and axiom dependencies of every result.

The audit allows the standard foundations of classical choice, propositional extensionality and quotient soundness. The text introduces no extra mathematical axioms. The companion proof index points to each theorem in the source and to both pages of its argument.
-/

/-!
# 1. Decisions that must agree

A factory pays a shared inspection fee if two production lines both operate. Its accounting system records the two lines separately. Should the model add a third binary decision for the fee, or can ordinary linear inequalities enforce the right charge? Start by separating two tests. First ask what happens when the original decisions are zero or one. Then ask which intermediate points appear if those restrictions are relaxed. The second test matters because a fractional model can be used to bound the cost of any implementable plan.

Glover and Woolsey study this conversion in [Converting the 0-1 Polynomial Programming Problem to a 0-1 Linear Program](https://pubsonline.informs.org/doi/10.1287/opre.22.1.180). We will keep the decisions as real numbers with explicit endpoint conditions and the accounting variable continuous. A four-state calculation gives us a way to check linear inequalities, followed by a three-line example where checking each pair separately misses a conflict.
-/

/-!
## Plate Inside a logical gate

The horizontal coordinate counts how much the first line operates. The vertical coordinate counts the second. Read the value beside a corner as the required joint output. Only the top right corner carries a joint output of one.

A point in the square gives two marginal operating shares. To find out how much joint operation it allows, keep those shares fixed and vary the time spent at each corner. The first results describe the interval of possible answers. The weights in the reconstruction have a direct interpretation as the fractions of a shift spent in the four states.
-/

/-!
## 1.1 Charging only when both lines run

Call $`x` a bit when $`x=0` or $`x=1`. For two line decisions $`x,y`, let $`z` record their simultaneous operation. Write $`J(x,y,z)` for the four inequalities

$$`0\le z,\quad z\le x,\quad z\le y,\quad x+y-1\le z.`

**Theorem.** For bits $`x,y` and any real $`z`, these inequalities hold if and only if $`z=xy`.

**Proof.** When $`x=0`, the first two inequalities force $`z=0`. With $`x=1` the lower bound $`x+y-1` is $`y` and the other upper bound is $`y`, forcing $`z=y`. Each case gives precisely the product. Conversely, substitute the product into all four inequalities. With either input zero the upper bounds are nonnegative and the lower bound is at most zero. With both inputs one, the product and both upper bounds equal one, as does the final lower bound. Thus the inequalities hold without a separate bit restriction on the charge. The four inequalities are independent of how the fee enters the objective.
-/

def iABit (x : ℝ) : Prop := x = 0 ∨ x = 1

def iAJoint (x y z : ℝ) : Prop :=
  0 ≤ z ∧ z ≤ x ∧ z ≤ y ∧ x+y-1 ≤ z

theorem iAProduct (x y z : ℝ)
    (hx : iABit x) (hy : iABit y) :
    iAJoint x y z ↔ z = x*y := by
  constructor
  · rintro ⟨a, b, c, d⟩
    rcases hx with h | h
    · rw [h, zero_mul]
      linarith
    · rw [h, one_mul]
      linarith
  · intro h
    subst z
    rcases hx with rfl | rfl <;>
      rcases hy with rfl | rfl <;> norm_num [iAJoint]

/-!
The two directions use the endpoint assumptions differently. For the forward direction a split on the first bit is enough to pin down the real variable. In the converse the proof enumerates both bits and checks feasibility after substitution. The equivalence quantifies over the continuous output, so it establishes sufficiency and necessity for every proposed charge.
-/

/-!
## 1.2 A fee for either line

Suppose instead that the inspectors visit whenever at least one line runs. Counting each running line separately would double the fee when both operate. One can reuse the same accounting variable $`z` to correct the readout.

**Theorem.** For bits $`x,y` and a real $`z` satisfying $`J(x,y,z)`, the number $`u=x+y-z` is a bit. It equals one exactly when $`x=1` or $`y=1`.

**Proof.** The joint-operation result replaces $`z` by $`xy`. If both lines are idle, the expression is zero. If only the first operates, the sum is one and the product vanishes. The same computation applies when only the second operates. If both operate, the sum is two and the product is one, giving one after subtraction. These four possibilities establish both the endpoint condition and the activation rule. The last case is important because the word “or” here permits simultaneous operation and the client pays for only one visit.
-/

theorem iAEither (x y z : ℝ)
    (hx : iABit x) (hy : iABit y)
    (h : iAJoint x y z) :
    iABit (x+y-z) ∧
    (x+y-z = 1 ↔ x = 1 ∨ y = 1) := by
  have hz := (iAProduct x y z hx hy).mp h
  rw [hz]
  rcases hx with rfl | rfl <;>
    rcases hy with rfl | rfl <;>
      norm_num [iABit]

/-!
The earlier equivalence is applied before the cases are opened. This removes the auxiliary variable from both conclusions at the same time. The final numerical checks therefore deal with the readout itself. The first conjunct is a domain certificate, while the second specifies exactly which physical situations trigger payment. The disjunction includes the case of two active lines.
-/

/-!
## 1.3 One authorization for many tasks

A permit $`y` authorizes a collection of task levels $`x_i` in the unit interval. Let $`I` be a finite index set. Consider the separate links $`x_i\le y` and their aggregate version $`\sum_i x_i\le |I|y`.

**Theorem.** If $`y` is a bit and $`0\le x_i\le1` for every task, the two versions are equivalent.

**Proof.** Add the separate links and sum the constant right side to obtain the aggregate inequality. Conversely, suppose the aggregate bound holds. If the permit is off, the sum of the nonnegative levels is at most zero. Any individual level is bounded by this sum because all the others are nonnegative. Hence every level is zero. If the permit is on, each level already has upper bound one by assumption. These two cases recover the separate links. The argument treats any finite number of tasks and does not require the task levels themselves to be integral.
-/

theorem iAPermit {I : Type} [Fintype I]
    (x : I → ℝ) (y : ℝ) (hy : iABit y)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    (∀ i, x i ≤ y) ↔
      ∑ i, x i ≤ (Fintype.card I : ℝ)*y := by
  constructor
  · intro h
    calc
      _ ≤ ∑ _i : I, y :=
        Finset.sum_le_sum (fun i _ => h i)
      _ = _ := by simp
  · intro h i
    rcases hy with rfl | rfl
    · rw [mul_zero] at h
      have a := Finset.single_le_sum
        (f := x) (fun j _ => (hx j).1)
        (Finset.mem_univ i)
      exact a.trans h
    · exact (hx i).2

/-!
The index set is an arbitrary finite type. The single-term estimate uses a membership proof for the selected task and the lower bound for all tasks. Only the enabled case uses the individual upper bounds. This separation makes it possible to audit which physical restrictions justify aggregation in a particular model.
-/

/-!
## 1.4 Reading fractions as operating plans

A convex combination uses nonnegative weights that sum to one. Interpret the four states $`00,10,01,11` as daily plans, and write $`a,b,c,d` for the shares assigned to them. The averages of the first, second and joint indicators should be $`b+d,c+d,d`.

**Theorem.** Every real triple satisfying $`J(x,y,z)` admits such shares, with

$$`(a,b,c,d)=(1-x-y+z,x-z,y-z,z).`

**Proof.** The proposed share for joint activity must reproduce the joint variable, so start with $`d=z`. Subtract it from each individual activity to obtain $`b` and $`c`. The upper bounds on $`z` make both shares nonnegative. Its lower bounds give $`d\ge0` and $`1-x-y+z\ge0`. Summing the four expressions cancels the individual and joint contributions, leaving one. Finally $`b+d=x`, $`c+d=y` and $`d=z`. Thus the averages reproduce all three coordinates of the proposed point, even when one or more plans receive zero weight. The idle share is the residual after the two exclusive shares and simultaneous operation have been counted once each.
-/

def iAShares (x y z a b c d : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧
  a+b+c+d = 1 ∧ b+d = x ∧ c+d = y ∧ d = z

theorem iADecompose (x y z : ℝ)
    (h : iAJoint x y z) :
    iAShares x y z (1-x-y+z) (x-z) (y-z) z := by
  obtain ⟨u, v, w, s⟩ := h
  unfold iAShares
  refine ⟨?_, ?_, ?_, u, ?_, ?_, ?_, rfl⟩
  · linarith
  · linarith
  · linarith
  · ring
  · ring
  · ring

/-!
The four coefficients are supplied explicitly in the conclusion. The first obligations check their signs using the four original rows. The remaining calculations verify normalization and the reconstruction map. No rounding operation enters this representation. Each equality concerns a weighted average of precisely the decisions recorded by the model. All four states appear in the same fixed order.
-/

/-!
## 1.5 From schedules back to inequalities

Suppose a manager provides a mixture of the four daily plans directly. If the accounting formulation excludes even one such average, it cannot be the convex hull of the operational triples. We need to check the reverse direction.

**Theorem.** Suppose $`a,b,c,d\ge0`, $`a+b+c+d=1` and $`(x,y,z)=(b+d,c+d,d)`. Then $`J(x,y,z)` holds.

**Proof.** The joint share $`d` is nonnegative, so $`z\ge0`. The differences $`x-z` and $`y-z` are the shares $`b,c` respectively. They are nonnegative, proving the two upper bounds on $`z`. For the last row compute $`1-x-y+z=1-b-c-d`. Normalization makes this equal to $`a`, the share of days when neither line operates. Its nonnegativity gives $`x+y-1\le z`. Combined with the explicit decomposition, this checks both inclusions in the convex hull description. The calculation imposes no restriction on the order in which different types of days would occur. It concerns weighted activity levels over the entire schedule, without any assumption that the weights are rational.
-/

theorem iAReconstruct (x y z a b c d : ℝ)
    (h : iAShares x y z a b c d) :
    iAJoint x y z := by
  obtain ⟨ha, hb, hc, hd, total, hx, hy, hz⟩ := h
  unfold iAJoint
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hz ▸ hd
  · linarith
  · linarith
  · linarith

/-!
The share predicate records normalization separately from reconstruction. Only the last bound needs the normalization equality. The joint lower bound follows by replacing the last coordinate by an equal number known to be nonnegative. The other two rows follow by linear combinations of the coordinate relations and individual signs. Those signs are fields of the same share predicate.
-/

/-!
## 1.6 Certifying a bound on joint cost

Let the cost of an activity triple be $`ux+vy+wz`. The coefficients can be positive charges or negative credits. Suppose accounting has checked a lower bound $`L` on each of the four physical plans separately.

**Theorem.** If $`L\le0`, $`L\le u`, $`L\le v` and $`L\le u+v+w`, then every point satisfying $`J(x,y,z)` has cost at least $`L`.

**Proof.** Use the explicit nonnegative shares $`a,b,c,d` for the triple. Multiply the four lower bounds by their respective shares, preserving each inequality, and add. On the left the shares sum to one, so the result is $`L`. On the right the total is $`bu+cv+d(u+v+w)`. Collecting coefficients of $`u,v,w` gives $`u(b+d)+v(c+d)+wd`. By the reconstruction identities this is $`ux+vy+wz`. The cost bound is therefore valid throughout the relaxation as well as at the individual operating plans. Notice that the idle state contributes zero cost even though its share multiplies the proposed bound on the left.
-/

theorem iAPrice (x y z u v w L : ℝ)
    (h : iAJoint x y z)
    (a : L ≤ 0) (b : L ≤ u) (c : L ≤ v)
    (d : L ≤ u+v+w) :
    L ≤ u*x+v*y+w*z := by
  obtain ⟨p, q, r, s, _⟩ := iADecompose x y z h
  have A := mul_le_mul_of_nonneg_left a p
  have B := mul_le_mul_of_nonneg_left b q
  have C := mul_le_mul_of_nonneg_left c r
  have D := mul_le_mul_of_nonneg_left d s
  linarith

/-!
The proof uses the numerical expressions in the decomposition theorem. Their explicit form allows polynomial normalization inside linear arithmetic to perform the final collection of coefficients. The four multiplications are kept visible because the coefficients of the objective itself have no sign constraints, whereas the shares are known to be nonnegative.
-/

/-!
## 1.7 Pairwise consistency can fail globally

**Exercise.** Three lines must never operate together in pairs. Model each pair with $`J` and set its joint variable to zero. Prove that any binary schedule satisfying the three restrictions obeys $`x+y+z\le1`. Give a fractional schedule satisfying the same pairwise constraints while violating this sum bound.

**Solution.** If the first line is on, the two restrictions involving it force the other two off. Indeed, a joint variable of zero makes the sum of either pair at most one, and bits are nonnegative. If the first line is off, the remaining pair already satisfies the required sum bound. For the fractional schedule set all three individual levels to one half. Each pair then has sum one, and a zero joint value meets both upper bounds and both lower bounds. The total individual activity is three halves, strictly above one. The three local convex hulls thus allow a common fractional vector excluded by the binary scheduling rule.
-/

theorem iAConflict :
    (∀ x y z : ℝ, iABit x → iABit y → iABit z →
      iAJoint x y 0 → iAJoint x z 0 →
      iAJoint y z 0 → x+y+z ≤ 1) ∧
    (∃ x y z : ℝ, iAJoint x y 0 ∧
      iAJoint x z 0 ∧ iAJoint y z 0 ∧ 1 < x+y+z) := by
  constructor
  · intro x y z hx _ _ p q r
    have a := p.2.2.2
    have b := q.2.2.2
    have c := r.2.2.2
    rcases hx with h | h <;> linarith
  · refine ⟨1/2, 1/2, 1/2, ?_⟩
    norm_num [iAJoint]

/-!
In the upper bound the proof splits only on the first bit. The two pair inequalities already bound both remaining coordinates from above in the active branch. The explicit counterexample is checked separately over the reals, so it is never passed to a theorem that requires endpoint values. The witness assigns equal levels to all three lines.
-/

/-!
# 2. On/off production and energy

A furnace is either idle or running within a specified throughput range. The plant pays a setup cost for running, a cost proportional to output and a second charge reflecting energy consumption. A modeler must decide which quantities to force to zero when the unit is off, which capacities to use as bounds and how to represent the energy of an averaged plan.

The analysis of [mixed integer programs with on/off constraints](https://www.sciencedirect.com/science/article/pii/S1571065310001472) provides a general setting. The paper [Ideal formulations for constrained convex optimization problems with indicator variables](https://arxiv.org/abs/2007.00107) studies related convexification questions. We examine one bounded machine directly. Throughout, a convex mixture represents an average of complete plans. The fraction of time a machine runs and the rate at which it runs during that time are two different quantities. Confusing them is particularly costly for a quadratic energy law.
-/

/-!
## Plate The visible and the hidden rate

The activation fraction runs from zero to one. At full activation a vertical segment represents the allowed rates. At partial activation both bounds scale towards the origin. A vertical slice through the shaded region therefore describes the possible average outputs at that duration.

The marked point is on a ray through the origin. Follow the ray to the right boundary to read the rate while the machine is running. The budget exercise asks what goes wrong when a cost calculation uses the lower average instead.
-/

/-!
## 2.1 The physical alternatives

Let $`y` record operation and let $`q` be average production. A running machine must produce between $`l` and $`u`, where $`0\le l\le u`. Define the continuous on/off region $`B(l,u;y,q)` by

$$`0\le y\le1,\qquad ly\le q\le uy.`

**Theorem.** If $`y` is a bit, membership in $`B` is equivalent to either $`y=0,q=0` or $`y=1,l\le q\le u`.

**Proof.** In the off state, both bounds on output multiply their rates by zero. They therefore force output to equal zero. The two bounds on the operating decision also hold. In the on state, multiplication by one restores the original throughput limits and the decision again satisfies the unit bounds. Reading each calculation in reverse shows that either physical alternative satisfies the continuous inequalities. The validity of the description at a zero minimum is included, even though the minimum then allows an active machine with no production. In that situation the decision distinguishes two states with identical output.
-/

def iABox (l u y q : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ 1 ∧ l*y ≤ q ∧ q ≤ u*y

theorem iAStates (l u y q : ℝ) (h : iABit y) :
    iABox l u y q ↔
      (y = 0 ∧ q = 0) ∨ (y = 1 ∧ l ≤ q ∧ q ≤ u) := by
  rcases h with rfl | rfl
  · simp only [iABox, mul_zero]
    constructor
    · rintro ⟨_, _, a, b⟩
      exact Or.inl ⟨trivial, le_antisymm b a⟩
    · rintro (⟨_, rfl⟩ | ⟨e, _⟩)
      · norm_num
      · norm_num at e
  · norm_num [iABox]

/-!
The formal statement needs only the bit property. Comparing the two branches remains a valid logical equivalence even for inconsistent throughput bounds. The physical ordering of the bounds will matter when a later construction explicitly chooses an admissible rate for the unused branch. Here the output alone is pinned down in the inactive state.
-/

/-!
## 2.2 Recovering the rate of a running machine

An intermediate point of the continuous region reports average production over an entire shift. To interpret this as a mixture, one needs a rate for the active part of the shift. Division by the operating fraction is meaningful only when that fraction is positive.

**Theorem.** Suppose $`l\le u` and $`B(l,u;y,q)` holds. There is a rate $`r` with $`l\le r\le u` and $`q=yr`.

**Proof.** If $`y=0`, both bounds on $`q` reduce to zero. Take $`r=l`, which belongs to the prescribed interval and gives zero average production. If $`y>0`, choose $`r=q/y`. Dividing the lower throughput bound by positive $`y` yields $`l\le r`. Dividing the upper bound gives $`r\le u`. Multiplying back by $`y` recovers $`q`. Thus even the endpoint with zero operating time can be represented by an admissible active plan carrying zero weight, while any positive operating time has an explicit active rate. The rate is expressed per full shift of operation.
-/

theorem iARecover (l u y q : ℝ)
    (lu : l ≤ u) (h : iABox l u y q) :
    ∃ r : ℝ, l ≤ r ∧ r ≤ u ∧ q = y*r := by
  obtain ⟨hy, _, a, b⟩ := h
  rcases hy.eq_or_lt with e | p
  · subst y
    rw [mul_zero] at a b
    refine ⟨l, le_rfl, lu, ?_⟩
    rw [zero_mul]
    exact le_antisymm b a
  · refine ⟨q/y, (le_div_iff₀ p).mpr a,
      (div_le_iff₀ p).mpr b, ?_⟩
    field_simp

/-!
The nonnegative fraction is split into equality with zero and strict positivity. Only the latter permits the two division comparisons. The existential rate precedes all three obligations, requiring the same witness to satisfy both limits and the reconstruction equation. The inactive branch obtains that witness from the lower endpoint of the interval.
-/

/-!
## 2.3 Checking the converse mixture

Consider a shift plan with an idle portion of length $`1-y` and an active portion of length $`y`. The active portion follows a single operating rate $`r`. We measure time in units where the entire shift lasts one.

**Theorem.** If $`0\le y\le1` and $`l\le r\le u`, the averaged pair $`(y,yr)` belongs to $`B(l,u;y,yr)`.

**Proof.** The two bounds on the first coordinate are the assumed bounds on the duration. Multiply $`l\le r` and $`r\le u` by the nonnegative duration $`y`. The results are $`ly\le ry` and $`ry\le uy`. Commutativity identifies the middle quantity with the reported average $`yr`, proving both output rows. Together with recovery of the active rate, this identifies the continuous region exactly as mixtures between the idle point and the active interval. At full duration the same argument returns the original interval without any loss in its bounds. When duration vanishes, the same multiplication scales both limits to zero.
-/

theorem iARun (l u y r : ℝ)
    (hy : 0 ≤ y ∧ y ≤ 1)
    (hr : l ≤ r ∧ r ≤ u) :
    iABox l u y (y*r) := by
  have a := mul_le_mul_of_nonneg_right hr.1 hy.1
  have b := mul_le_mul_of_nonneg_right hr.2 hy.1
  unfold iABox
  rw [mul_comm y r]
  exact ⟨hy.1, hy.2, a, b⟩

/-!
The conclusion is a membership predicate whose first two conjuncts are copied from the duration hypothesis. The final two are obtained by monotone multiplication on the right. An explicit commutation resolves the choice of writing averaged output as duration times rate while leaving the two capacity rows unchanged. This avoids changing either interval hypothesis.
-/

/-!
## 2.4 How large must the linking coefficient be?

A proposed model replaces $`q\le uy` by $`q\le My` for a constant $`M`. The planner would like to preserve every legitimate schedule, including operation at the physical maximum. Assume the active interval is nonempty.

**Theorem.** If $`l\le u`, then $`q\le My` holds throughout $`B(l,u;y,q)` exactly when $`u\le M`.

**Proof.** For necessity, take the specific feasible schedule $`y=1`, $`q=u`. The lower throughput bound holds by $`l\le u`, and the upper one is attained. Applying the proposed inequality to this schedule gives $`u\le M`. Conversely, suppose $`u\le M`. At any point in the continuous region the duration is nonnegative. Multiplication therefore preserves $`uy\le My`. Combine this with the physical upper bound $`q\le uy` to establish the proposed link. The proof checks every possible schedule in the region and exhibits a single schedule that detects a coefficient smaller than capacity. A trial at reduced output could fail to reveal that particular loss of feasible production.
-/

theorem iABigM (l u M : ℝ) (h : l ≤ u) :
    (∀ y q : ℝ, iABox l u y q → q ≤ M*y) ↔
      u ≤ M := by
  constructor
  · intro valid
    have p : iABox l u 1 u := by
      unfold iABox
      rw [mul_one, mul_one]
      exact ⟨zero_le_one, le_rfl, h, le_rfl⟩
    simpa using valid 1 u p
  · intro m y q p
    exact p.2.2.2.trans
      (mul_le_mul_of_nonneg_right m p.1)

/-!
The universal quantifier over schedules is inside the left side of the equivalence. This matters for interpreting necessity. A coefficient smaller than capacity might pass a check on a particular schedule. The proof instantiates the universal property at full load before deriving any comparison of the two coefficients. The chosen point attains the required maximum.
-/

/-!
## 2.5 Charging energy at the active rate

Suppose a running machine at rate $`r` consumes at least $`r^2` units of energy per unit time, while the idle state consumes zero. Let $`e` be the active energy rate, and let $`t=ye` be the average energy budget.

**Theorem.** For any $`0\le y\le1` and $`e\ge r^2`, the averages $`q=yr` and $`t=ye` satisfy

$$`t\ge0,\qquad q^2\le yt.`

**Proof.** A square is nonnegative, so the active energy rate is nonnegative. Multiplying by the nonnegative duration gives the first claim. Multiply the active energy inequality by $`y^2`. Its left side in the form $`y^2r^2` equals $`(yr)^2=q^2`. Its right side $`y^2e` is $`y(ye)=yt`. This proves the second claim. The comparison keeps the duration in the energy calculation even after passing from active rates to averages, including the case of an entirely idle shift. A useful way to check the formula is to keep one factor of duration on each side until the final substitution.
-/

theorem iAEnergy (y r e : ℝ)
    (hy : 0 ≤ y) (he : r^2 ≤ e) :
    0 ≤ y*e ∧ (y*r)^2 ≤ y*(y*e) := by
  have hn : 0 ≤ e := (sq_nonneg r).trans he
  refine ⟨mul_nonneg hy hn, ?_⟩
  calc
    _ = y^2*r^2 := mul_pow _ _ _
    _ ≤ y^2*e := mul_le_mul_of_nonneg_left he
      (sq_nonneg y)
    _ = y*(y*e) := by ring

/-!
The formal proof uses only the lower endpoint of the duration interval. Multiplication by a square preserves the energy inequality for any duration, while the budget sign also needs the duration itself to be nonnegative. These two obligations are handled separately in the conjunction. No production bounds enter either comparison.
-/

/-!
## 2.6 Reading a quadratic budget backward

For positive duration, the inequality $`q^2\le yt` should contain exactly the information needed to choose active production and energy rates. The lower and upper output limits still have to hold at those same rates.

**Theorem.** Suppose $`B(l,u;y,q)` holds, $`y>0` and $`q^2\le yt`. There exist $`r,e` with $`l\le r\le u`, $`r^2\le e`, $`q=yr` and $`t=ye`.

**Proof.** Choose $`r=q/y` and $`e=t/y`. Dividing the two output bounds by positive $`y` places $`r` in its permitted interval. To verify the energy inequality, multiply $`(q/y)^2\le t/y` by $`y^2>0`. This is equivalent to $`q^2\le ty`, exactly the assumed budget after exchanging the factors. Both average identities follow by cancellation. The strict duration condition belongs in this recovery result because the energy rate is being reconstructed by division, including whenever the production quantity itself is zero. In particular, no division by the average production quantity is needed in either part of the construction.
-/

theorem iAEnergyBack (l u y q t : ℝ)
    (box : iABox l u y q) (p : 0 < y)
    (energy : q^2 ≤ y*t) :
    ∃ r e : ℝ, l ≤ r ∧ r ≤ u ∧ r^2 ≤ e ∧
      q = y*r ∧ t = y*e := by
  obtain ⟨_, _, a, b⟩ := box
  refine ⟨q/y, t/y, (le_div_iff₀ p).mpr a,
    (div_le_iff₀ p).mpr b, ?_, ?_, ?_⟩
  · rw [div_pow]
    apply (div_le_iff₀ (pow_pos p 2)).mpr
    calc
      q^2 ≤ y*t := energy
      _ = t/y*y^2 := by field_simp
  · field_simp
  · field_simp

/-!
The proof first rewrites the square of the quotient and then invokes the comparison rule for a strictly positive divisor. That order makes the sign evidence explicit before cancellation. Each recovered rate is used twice, first in a physical inequality and then in an equation for its average. Both identities share the same positive denominator.
-/

/-!
## 2.7 The cost of ignoring duration

**Exercise.** Assume $`0<y<1` and $`q\ne0`. A planner budgets only $`t=q^2`, treating the average production as if it were the active rate over the entire shift. Show that this violates the quadratic budget inequality. Quantify the additional budget required for the active-rate model.

**Solution.** Since $`q` is nonzero, $`q^2>0`. Multiplying $`y<1` by this positive square gives $`yq^2<q^2`. Hence the planner's choice fails $`q^2\le yt`. The rate-based threshold on $`t` after division by $`y` is $`q^2/y`. Subtract the proposed budget and put the two terms over the common positive denominator $`y`. The difference is $`(1-y)q^2/y`. This expression retains both sources of the discrepancy, the idle fraction and the square of the required average production. Neither multiplication nor division needs to assume a sign for $`q` beyond its being nonzero. The algebra compares two budgets at a fixed output and duration, without deciding whether the equipment can attain that output.
-/

theorem iAEnergyGap (y q : ℝ)
    (lo : 0 < y) (hi : y < 1) (nz : q ≠ 0) :
    y*q^2 < q^2 ∧
    (∀ t : ℝ, q^2 ≤ y*t ↔ q^2/y ≤ t) ∧
    q^2/y - q^2 = (1-y)*q^2/y := by
  refine ⟨?_, ?_, ?_⟩
  · have e := mul_lt_mul_of_pos_right hi
      (sq_pos_of_ne_zero nz)
    simpa using e
  · intro t
    rw [div_le_iff₀ lo, mul_comm t y]
  · field_simp

/-!
The three clauses separate a failed inequality, the precise feasible threshold for any proposed budget and a numerical expression for the difference. The formal statement deliberately retains the universal budget variable inside the second clause, so the threshold is justified independently of the particular failing example. Only the strict failure uses nonzero production.
-/

/-!
# 3. Two operating modes

A blending line has two certified operating recipes. The low-temperature recipe can produce any quantity in one interval. The high-temperature recipe can use a different interval and a different marginal cost. The scheduler chooses one recipe for a batch. How can a linear model record the choice without mistakenly allowing a quantity in the gap? What should happen to cost when someone relaxes the choice to a fraction?

The basic device is to give each recipe its own production variable, then add the two contributions. The construction belongs to the disjunctive programming framework described in Balas's [Disjunctive Programming](https://www.sciencedirect.com/science/article/pii/S016750600870342X). Vielma treats broader unions in [Small and Strong Formulations for Unions of Convex Sets from the Cayley Embedding](https://arxiv.org/abs/1704.03954). We will prove the projection for two intervals constructively and keep track of how much of the disaggregated information is needed to recover a price.
-/

/-!
## Plate Halfway between technologies

Each solid interval belongs to a different mode. The open gap between the nearest endpoints contains no output attainable by choosing either mode alone. The marker above the gap is the mean of those two endpoints.

The lower strip draws the two contributions to an equal mixture separately. They use the same half shares as the selector in the model. A fractional selector describes such a mixture correctly. The operating decision still has to choose which of the two technologies will actually be available for the whole run.
-/

/-!
## 3.1 Choosing between two intervals

Let the first recipe allow $`[l,u]` and the second allow $`[v,w]`. Use a bit $`y` to indicate the second recipe. Define the projected bounds $`P(y,q)` by

$$`l(1-y)+vy\le q\le u(1-y)+wy.`

**Theorem.** If $`y` is a bit, $`P(y,q)` holds exactly when either $`y=0` and $`l\le q\le u`, or $`y=1` and $`v\le q\le w`.

**Proof.** With $`y=0` the coefficient of the first recipe is one. The second recipe contributes zero to both bounds. The inequalities reduce to the first interval, while the alternative requiring $`y=1` is impossible. With $`y=1` the situation reverses. The zero coefficient removes both limits of the first recipe, leaving exactly the second interval and excluding the alternative with $`y=0`. Each substitution is reversible. No assumption about a gap between the two intervals is needed for the stated conditional description of the allowed production. The selector identifies which limits to enforce even when a particular quantity belongs to both recipes.
-/

def iAProjected (l u v w y q : ℝ) : Prop :=
  l*(1-y)+v*y ≤ q ∧ q ≤ u*(1-y)+w*y

theorem iARecipe (l u v w y q : ℝ) (bit : iABit y) :
    iAProjected l u v w y q ↔
      (y = 0 ∧ l ≤ q ∧ q ≤ u) ∨
      (y = 1 ∧ v ≤ q ∧ q ≤ w) := by
  rcases bit with h | h
  · rw [h]
    norm_num [iAProjected]
  · rw [h]
    norm_num [iAProjected]

/-!
The two endpoint choices simplify the same projected predicate. The proof keeps the selector in both alternatives, so a point in the intersection of the intervals can be discussed with either permitted choice explicitly recorded. Endpoint simplification uses no strict separation assumption and no positivity assumption on the rates. The inactive bounds vanish at each endpoint.
-/

/-!
## 3.2 What survives aggregation

Write $`a` for production attributed to the first recipe and $`b` for production attributed to the second. For a possibly fractional selector the split description imposes

$$`l(1-y)\le a\le u(1-y),`

$$`vy\le b\le wy,\qquad a+b=q.`

**Theorem.** Every point of this split description satisfies the projected bounds $`P(y,q)`.

**Proof.** Add the two lower bounds in the order of the recipes. Their right sides sum to $`a+b`, which equals the required total $`q`. This gives the lower projected bound. Add the two upper bounds in the same order. The left sides sum to $`q`, giving the matching upper bound. Neither step divides by a duration, so both endpoint choices are covered. The conclusion refers only to the selector and total output. It provides a necessary condition for a proposed total before any effort is spent deciding how the two recipe contributions should be reported separately. This direction uses only addition of inequalities.
-/

def iASplit (l u v w y q a b : ℝ) : Prop :=
  l*(1-y) ≤ a ∧ a ≤ u*(1-y) ∧
  v*y ≤ b ∧ b ≤ w*y ∧ a+b = q

theorem iAProject (l u v w y q a b : ℝ)
    (h : iASplit l u v w y q a b) :
    iAProjected l u v w y q := by
  obtain ⟨p, s, r, t, total⟩ := h
  unfold iAProjected
  rw [← total]
  exact ⟨add_le_add p r, add_le_add s t⟩

/-!
The equality for total production is used backward so that addition of inequalities matches the target literally. There is no separate domain condition on the selector in this direction. The order of the scaled intervals becomes important when trying to reverse the projection. The present proof consumes the four scaled bounds exactly as supplied.
-/

/-!
## 3.3 Lifting any feasible total

Given only the projected rows, we can recover a split by taking the smallest first contribution compatible with the second recipe's upper limit. This also has an economic interpretation if the first contribution is more expensive.

**Theorem.** Suppose $`l\le u`, $`v\le w`, $`0\le y\le1` and $`P(y,q)`. Define

$$`a=\max(l(1-y),q-wy),\qquad b=q-a.`

These values satisfy the entire split description.

**Proof.** The maximum gives $`a\ge l(1-y)` and $`a\ge q-wy`. The latter gives $`b\le wy`. To check $`a\le u(1-y)`, bound the first candidate by the interval ordering and the second by the upper projected row. To check $`a\le q-vy`, bound the first candidate by the lower projected row and the second by $`vy\le wy`. This final comparison gives $`b\ge vy`. Both uses of interval ordering preserve direction because the durations are nonnegative. The total equation follows from the definition of $`b`. Consequently the split meets both capacity limits for each of the two recipes at the chosen selector.
-/

theorem iALift (l u v w y q : ℝ)
    (lu : l ≤ u) (vw : v ≤ w)
    (hy : 0 ≤ y ∧ y ≤ 1)
    (h : iAProjected l u v w y q) :
    let a := max (l*(1-y)) (q-w*y)
    iASplit l u v w y q a (q-a) := by
  obtain ⟨lo, hi⟩ := h
  have p := mul_le_mul_of_nonneg_right lu
    (sub_nonneg.mpr hy.2)
  have r := mul_le_mul_of_nonneg_right vw hy.1
  have z : max (l*(1-y)) (q-w*y) ≤ q-v*y :=
    max_le (by linarith) (by linarith)
  have t := le_max_right (l*(1-y)) (q-w*y)
  refine ⟨le_max_left _ _, max_le p ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · ring

/-!
The proposed maximum is part of the theorem's conclusion. One use of the maximum comparison is made explicit in the auxiliary inequality for the second lower limit, and another appears in the first upper limit. The total equation is checked separately by polynomial normalization. The construction never divides by the selector.
-/

/-!
## 3.4 Recovering complete recipe plans

A feasible split gives contributions attributed to each recipe. A physical recipe plan must instead specify the rate that would be produced if the whole batch used that recipe. The difference is essential when one selector share vanishes.

**Theorem.** Assume $`l\le u`, $`v\le w`, $`0\le y\le1` and the split description. Then there are $`r\in[l,u]`, $`s\in[v,w]` such that

$$`a=(1-y)r,\quad b=ys,\quad q=(1-y)r+ys.`

**Proof.** The selector restrictions place both $`1-y` and $`y` in the unit interval. The inequalities on $`a` form the on/off region for duration $`1-y` and active limits $`l,u`. Apply the earlier rate recovery theorem to obtain $`r`. Repeat for $`b` with duration $`y` and limits $`v,w` to obtain $`s`. The recovery theorem already handles an inactive recipe by assigning a permissible unused rate. Substituting the two identities into the total production equation gives the last equality. The two rates describe separate admissible batches before any averaging takes place.
-/

theorem iAPlans (l u v w y q a b : ℝ)
    (lu : l ≤ u) (vw : v ≤ w)
    (hy : 0 ≤ y ∧ y ≤ 1)
    (h : iASplit l u v w y q a b) :
    ∃ r s : ℝ, (l ≤ r ∧ r ≤ u) ∧
      (v ≤ s ∧ s ≤ w) ∧ a = (1-y)*r ∧ b = y*s ∧
      q = (1-y)*r + y*s := by
  obtain ⟨p, t, f, g, total⟩ := h
  have h₁ : iABox l u (1-y) a :=
    ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1, p, t⟩
  have h₂ : iABox v w y b := ⟨hy.1, hy.2, f, g⟩
  obtain ⟨r, c, d, ha⟩ := iARecover l u _ a lu h₁
  obtain ⟨s, i, j, hb⟩ := iARecover v w _ b vw h₂
  refine ⟨r, s, ⟨c, d⟩, ⟨i, j⟩, ha, hb, ?_⟩
  rw [← ha, ← hb, total]

/-!
The earlier on/off predicate is instantiated twice with different limits and durations. Its reconstruction equalities are returned as part of the new result. This keeps the two original contribution variables available to a later objective calculation, even when several active rates could represent the same inactive contribution. The total uses both witness rates simultaneously.
-/

/-!
## 3.5 Mixing two priced recipes

Suppose the first pure plan produces $`r` at total cost $`F+cr`, and the second produces $`s` at cost $`G+ds`. A planner averages them with shares $`1-y` and $`y`. We want the split variables to carry the correct information for both production and cost.

**Theorem.** If $`0\le y\le1`, $`l\le r\le u` and $`v\le s\le w`, set $`a=(1-y)r` and $`b=ys`. The split description holds for $`q=a+b`, and the average cost is

$$`F(1-y)+Gy+ca+db.`

**Proof.** Apply the duration multiplication result to the two active rates with their respective shares. This supplies all four bounds on the contributions. Their sum gives the required total by definition. The average of the two full costs is $`(1-y)(F+cr)+y(G+ds)`. Distribute the shares over the fixed and variable terms. The variable terms are exactly $`ca` and $`db`, giving the stated expression. Each fixed fee is weighted by the share of its recipe, even if that recipe could operate at zero output.
-/

theorem iAPricedPlans (l u v w y r s : ℝ)
    (F G c d : ℝ) (hy : 0 ≤ y ∧ y ≤ 1)
    (hr : l ≤ r ∧ r ≤ u) (hs : v ≤ s ∧ s ≤ w) :
    let a := (1-y)*r
    let b := y*s
    iASplit l u v w y (a+b) a b ∧
    (1-y)*(F+c*r)+y*(G+d*s) =
      F*(1-y)+G*y+c*a+d*b := by
  have p := iARun l u (1-y) r
    ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩ hr
  have t := iARun v w y s hy hs
  constructor
  · exact ⟨p.2.2.1, p.2.2.2,
      t.2.2.1, t.2.2.2, rfl⟩
  · ring

/-!
The two let-bound quantities specify a unique candidate split before the pair of conclusions is stated. The first clause uses the two lower and two upper bounds supplied by the on/off theorem. The second is an identity of real numbers and therefore needs no sign assumptions on any of the cost coefficients.
-/

/-!
## 3.6 Pricing the least first contribution

Fix the selector and total quantity. The first recipe has marginal cost $`c`, the second $`d`. Assume $`d\le c`. A feasible split with the smallest possible first contribution should therefore be attractive.

**Theorem.** For any feasible split $`(a,b)` and

$$`a_*=\max(l(1-y),q-wy),`

the cost $`ca_*+d(q-a_*)` is at most $`ca+db`.

**Proof.** The first lower bound gives $`a\ge l(1-y)`. Since $`b\le wy` and $`a+b=q`, we also have $`a\ge q-wy`. Thus $`a\ge a_*`. Subtract the proposed cost from the cost of the given split. Replacing $`b` by $`q-a` yields $`(c-d)(a-a_*)`, a product of two nonnegative factors. This proves the comparison. Under the interval ordering and selector bounds of the lifting theorem the proposed split is itself feasible, so that theorem supplies the candidate whose cost is compared here. Fixed recipe charges are constant when the selector is fixed. This is why the difference of the two bills involves only the marginal rates.
-/

theorem iALeast (l u v w y q a b c d : ℝ)
    (order : d ≤ c)
    (h : iASplit l u v w y q a b) :
    let z := max (l*(1-y)) (q-w*y)
    c*z+d*(q-z) ≤ c*a+d*b := by
  obtain ⟨lo, _, _, hi, total⟩ := h
  have e : max (l*(1-y)) (q-w*y) ≤ a :=
    max_le lo (by linarith)
  have p := mul_nonneg (sub_nonneg.mpr order)
    (sub_nonneg.mpr e)
  rw [← total]
  rw [← total] at p
  linarith

/-!
The minimum comparison is expressed universally over the competing feasible split. Its proof uses only the lower limit of the more expensive recipe and the upper limit of the cheaper one. The previous lifting result is separate because constructing a feasible optimizer also needs the other two limits. Both steps use the same explicit maximum.
-/

/-!
## 3.7 A batch that cannot be split

**Exercise.** Suppose $`l\le u<v\le w`. A fractional solution uses the two pure plans with outputs $`u` and $`v` equally. Verify the projected inequalities for the resulting selector and total. Prove that no bit selector supports that same total.

**Solution.** With selector $`1/2`, the lower projected limit is $`(l+v)/2` and the upper one is $`(u+w)/2`. The chosen total $`(u+v)/2` lies between these limits by the ordering of the two intervals. A selector of zero would impose the upper bound $`u`. But the positive gap $`v-u` makes the chosen total strictly larger than $`u`. A selector of one would impose the lower bound $`v`, strictly larger than the total. Both physical choices are excluded. The example distinguishes averaging across separately schedulable batches from requiring a particular output in a single indivisible batch, even with the exact convex description of the allowed recipe choices. The required selector is part of that description.
-/

theorem iABatch (l u v w : ℝ)
    (lu : l ≤ u) (gap : u < v) (vw : v ≤ w) :
    iAProjected l u v w (1/2) ((u+v)/2) ∧
    ∀ y, iABit y →
      ¬ iAProjected l u v w y ((u+v)/2) := by
  constructor
  · unfold iAProjected
    constructor <;> linarith
  · intro y bit h
    have k := (iARecipe l u v w y _ bit).mp h
    rcases k with ⟨_, _, a⟩ | ⟨_, b, _⟩ <;>
      linarith

/-!
The first conjunct verifies a particular fractional schedule. The second rules out every integral schedule at exactly the same quantity. The proof uses the endpoint equivalence to obtain the original disjunction, then obtains a contradiction from one relevant bound in each alternative. The ordering assumptions give a strict gap in both cases.
-/

/-!
# 4. Paying for capacity across sites

A manufacturer can dispatch an order from several plants. Each plant quotes a fixed opening charge and a price per unit produced. If the opening decision is relaxed, a partly used plant can pay only a fraction of its opening charge. This raises two questions. Which unit prices remain valid lower bounds for a fractional order? How much can a shared demand constraint weaken the interpretation of an otherwise exact description of each individual site?

Van Roy and Wolsey's [Valid inequalities and separation for uncapacitated fixed charge networks](https://www.sciencedirect.com/science/article/pii/0167637785900124) places this issue in a wider distribution setting. Here we keep a single commodity and write every relevant payment explicitly. A plan is feasible if it respects all production limits and supplies the required order. A lower bound will be certified for every feasible plan, and where we identify an exact value we will also give a plan that attains it.
-/

/-!
## Plate The cost of the tenth unit

The existing site can provide the first nine units of a ten-unit order. The remaining unit must be provided at a site whose activation costs twenty and releases capacity for ten. The upper bar shows where production occurs.

Below it are two bills for the same physical quantities. In the relaxation the opening variable can take the value one tenth. In the binary model any positive output requires an entire opening. The exercise checks both bills against all admissible allocations, including those using less than the full existing capacity.
-/

/-!
## 4.1 The cheapest fractional purchase at one site

Fix capacity $`U>0`, a nonnegative fixed charge $`F`, marginal rate $`c` and a desired quantity $`q\in[0,U]`. The fractional opening decision $`y` must satisfy $`0\le y\le1` and $`q\le Uy`.

**Theorem.** Opening the fraction $`q/U` is feasible and minimizes the cost $`Fy+cq` at this fixed output.

**Proof.** Since $`q\ge0` and $`U>0`, the ratio is nonnegative. It is at most one by the upper bound on $`q`. Multiplying by $`U` recovers the required output exactly, so the capacity inequality holds at equality. Now take any proposed feasible opening. Dividing its capacity bound by positive $`U` gives $`q/U\le y`. Multiply this comparison by the nonnegative charge and add the same variable payment $`cq` to both sides. The cost comparison follows. When the fixed charge is zero the argument still certifies a minimizer without claiming that it is the unique one. The ordering concerns decisions for the same physical quantity throughout.
-/

theorem iABuy (U F c q : ℝ)
    (cap : 0 < U) (fee : 0 ≤ F)
    (size : 0 ≤ q ∧ q ≤ U) :
    iABox 0 U (q/U) q ∧
    ∀ y, iABox 0 U y q →
      F*(q/U)+c*q ≤ F*y+c*q := by
  constructor
  · refine ⟨div_nonneg size.1 cap.le,
      (div_le_one cap).mpr size.2, ?_, ?_⟩
    · rw [zero_mul]
      exact size.1
    · exact le_of_eq (by field_simp)
  · intro y h
    have s : q/U ≤ y :=
      (div_le_iff₀ cap).mpr (by
        rw [mul_comm y U]
        exact h.2.2.2)
    linarith [mul_le_mul_of_nonneg_left s fee]

/-!
The first clause verifies all four constraints for the proposed purchase, using the existing predicate with zero minimum throughput. The second quantifies over every competitor at the same output. It places no sign restriction on the variable rate because that payment agrees exactly across this comparison. Only the fixed payment changes with duration here.
-/

/-!
## 4.2 A price that every unit must cover

Suppose a candidate unit price $`\lambda` passes a full-capacity test. At maximum output the combined fixed and variable bill must cover $`\lambda` per unit. Does this guarantee the same lower price for partially loaded plants?

**Theorem.** Suppose $`U>0`, $`F\ge0`, $`q\ge0`, $`q\le Uy` and $`U\lambda\le F+Uc`. Then $`\lambda q\le Fy+cq`.

**Proof.** Multiply the slack $`Uy-q` by $`F`. Multiply the slack $`F+Uc-U\lambda` by $`q`. Both products are nonnegative by the stated sign conditions. On adding them the terms $`-Fq` and $`Fq` cancel, leaving

$$`U(Fy+cq-\lambda q)\ge0.`

Cancel the positive capacity to obtain the claimed bound. The calculation allows the candidate price to fall below the marginal rate at some plants. It also covers an idle plant without introducing a quotient by its actual output. This makes the test usable uniformly across many potential suppliers. Both slacks can be read directly from the candidate price and the existing capacity row.
-/

theorem iAUnitPrice (U F c q y p : ℝ)
    (cap : 0 < U) (fee : 0 ≤ F) (qty : 0 ≤ q)
    (link : q ≤ U*y) (test : U*p ≤ F+U*c) :
    p*q ≤ F*y+c*q := by
  have a := mul_nonneg fee (sub_nonneg.mpr link)
  have b := mul_nonneg qty (sub_nonneg.mpr test)
  have s := add_nonneg a b
  apply le_of_mul_le_mul_left _ cap
  linarith

/-!
The cost identity is checked by expanding the two products in the final linear comparison. The order of factors in each product is free because the scalars are real. Dividing by a potentially zero realized quantity would require extra cases. Instead the formal cancellation uses the strictly positive nameplate capacity.
-/

/-!
## 4.3 A lower bound for the whole order

Consider a finite set $`I` of suppliers. At each $`i` the production $`q_i` is nonnegative and at most $`U_i y_i`, where $`U_i>0`. Fixed charges $`F_i` are nonnegative. Suppose the total output covers demand $`D`.

**Theorem.** If a common price $`\lambda\ge0` satisfies $`U_i\lambda\le F_i+U_i c_i` at every site, then

$$`\lambda D\le\sum_i(F_i y_i+c_i q_i).`

**Proof.** The order constraint states $`D\le\sum_i q_i`. Multiplying by the nonnegative candidate price preserves the comparison. Distribute that price over the sum of outputs. At each site the full-capacity test and production link put $`\lambda q_i` below the actual bill by the preceding result. Sum those individual bounds and join the two inequalities. The proof is independent of the number of suppliers and of whether opening shares are fractional or binary. The nonnegative price is needed for the step from demand to possibly larger total output. Individual marginal costs themselves may have either sign.
-/

theorem iAOrder {I : Type} [Fintype I]
    (U F c q y : I → ℝ) (D p : ℝ)
    (price : 0 ≤ p) (demand : D ≤ ∑ i, q i)
    (cap : ∀ i, 0 < U i) (fee : ∀ i, 0 ≤ F i)
    (qty : ∀ i, 0 ≤ q i)
    (link : ∀ i, q i ≤ U i*y i)
    (test : ∀ i, U i*p ≤ F i+U i*c i) :
    p*D ≤ ∑ i, (F i*y i + c i*q i) := by
  calc
    _ ≤ p * ∑ i, q i :=
      mul_le_mul_of_nonneg_left demand price
    _ = ∑ i, p*q i := Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact iAUnitPrice _ _ _ _ _ _ (cap i)
        (fee i) (qty i) (link i) (test i)

/-!
The family of price tests shares a single scalar across all indices. This makes distribution over total production possible. The finite sum comparison instantiates the earlier one-site theorem at each index. No enumeration of chosen suppliers or assumption that a plant operates at its limit occurs in the proof. The demand comparison occurs only once.
-/

/-!
## 4.4 The integer bill for a compulsory plant

Now assume there is only one supplier. The demand is positive and at most its capacity. A bit $`y` controls whether it opens, while production $`q` can be any real quantity meeting demand and satisfying the on/off bounds.

**Theorem.** For $`0<D\le U` and marginal rate $`c\ge0`, opening fully and producing $`D` attains the minimum cost $`F+cD` for any fixed charge $`F`.

**Proof.** The proposed plan uses an admissible bit, and its output lies between zero and the capacity. Thus it meets demand and pays the stated bill. Consider another feasible plan. With $`y=0` the capacity row would force $`q\le0`, incompatible with $`q\ge D>0`. Therefore the plant opens fully. Its fixed payment is the same as in the proposed plan, and $`cq\ge cD` by the sign of the marginal rate. Add the common fixed payment to finish. Positivity of demand is essential to the argument excluding shutdown.
-/

theorem iAMustOpen (D U F c : ℝ)
    (pos : 0 < D) (fits : D ≤ U) (rate : 0 ≤ c) :
    (iABit 1 ∧ iABox 0 U 1 D) ∧
    ∀ y q, iABit y → iABox 0 U y q → D ≤ q →
      F+c*D ≤ F*y+c*q := by
  constructor
  · refine ⟨Or.inr rfl, ?_⟩
    unfold iABox
    rw [zero_mul, mul_one]
    exact ⟨zero_le_one, le_rfl, pos.le, fits⟩
  · intro y q bit h need
    have e := h.2.2.2
    rcases bit with z | z
    · rw [z, mul_zero] at e
      linarith
    · rw [z, mul_one]
      linarith [mul_le_mul_of_nonneg_left need rate]

/-!
The universal comparison allows surplus output while the proposed plan produces demand exactly. The coefficient of the fixed charge becomes one for every feasible integer competitor. For that reason the formal statement can leave the fixed charge unrestricted, even though the earlier fractional price calculation required a nonnegative charge. The sign of the marginal rate still matters.
-/

/-!
## 4.5 Measuring the relaxation gap

Use a unit opening fee and zero marginal cost. Fix the demand $`D>0` and a capacity $`U\ge D`. The earlier integer argument gives a bill of one. We now compare it to a model in which the opening variable is continuous.

**Theorem.** The fractional minimum opening is $`D/U`. The ratio of the full fee to that minimum equals $`U/D`.

**Proof.** Since $`U\ge D>0`, capacity is strictly positive. The purchase result at output $`D` certifies feasibility of the opening $`D/U`. For any fractional plan meeting the demand, the two inequalities $`D\le q` and $`q\le Uy` combine to give $`D\le Uy`. Divide by positive $`U` to bound its opening below by the proposed value. This proves optimality even among plans producing a surplus. Both demand and capacity are positive, so the ratio $`1/(D/U)` simplifies to $`U/D`. This is a comparison of two optimization values under the same demand requirement.
-/

theorem iARatio (D U : ℝ) (pos : 0 < D)
    (fits : D ≤ U) :
    iABox 0 U (D/U) D ∧
    (∀ y q, iABox 0 U y q → D ≤ q → D/U ≤ y) ∧
      1/(D/U) = U/D := by
  have cap : 0 < U := pos.trans_le fits
  have p := iABuy U 1 0 D cap zero_le_one
    ⟨pos.le, fits⟩
  refine ⟨p.1, ?_, ?_⟩
  · intro y q h d
    apply (div_le_iff₀ cap).mpr
    rw [mul_comm y U]
    exact d.trans h.2.2.2
  · field_simp

/-!
The two universal variables describe the opening and output of a competing plan. The proof first uses the fixed-output theorem only for its feasibility clause, then uses the actual demand inequality to compare with all outputs. The last clause checks the ratio independently of how that minimum was obtained. Its arithmetic uses positivity of both parameters.
-/

/-!
## 4.6 Tightening capacity using exact demand

Suppose a single order is split among a finite set of plants without overproduction. The order itself can cap every supplier, even if a particular plant has equipment capable of serving much larger orders.

**Theorem.** Let $`q_i\ge0` with $`\sum_i q_i=D`. Suppose $`y_i` is binary and $`q_i\le U_i y_i` for each site. Then each satisfies

$$`q_i\le\min(U_i,D)y_i.`

**Proof.** Choose one site. Its output is at most the total output since all remaining quantities are nonnegative. Thus $`q_i\le D`. If the site is closed the original upper bound is zero, as is the proposed right side. If it is open, we have both $`q_i\le U_i` and $`q_i\le D`. Taking the smaller upper bound gives the claimed row. The result explicitly uses equality in the demand equation. A lower bound on total output alone would not provide the individual upper comparison used in the open case. The strengthened coefficient depends on the particular order.
-/

theorem iATighten {I : Type} [Fintype I]
    (q U y : I → ℝ) (D : ℝ)
    (nonneg : ∀ i, 0 ≤ q i)
    (total : ∑ i, q i = D)
    (bit : ∀ i, iABit (y i))
    (link : ∀ i, q i ≤ U i*y i) (i : I) :
    q i ≤ min (U i) D * y i := by
  have b := link i
  have e := Finset.single_le_sum
    (f := q) (fun j _ => nonneg j)
    (Finset.mem_univ i)
  rw [total] at e
  rcases bit i with h | h
  · rw [h, mul_zero] at b ⊢
    exact b
  · rw [h, mul_one] at b ⊢
    exact le_min b e

/-!
The summation gives a bound on the physical quantity, while the case split converts it into a bound multiplied by the opening variable. Applying this last conversion directly to an unrestricted fractional variable would leave a missing logical step. Here the bit assumption supplies both cases explicitly. The proof applies to each site individually.
-/

/-!
## 4.7 A gap even after tightening

**Exercise.** Demand is ten. An existing plant supplies $`a` between zero and nine at no additional cost. A second plant supplies $`b` between zero and $`10y` at cost $`20y`, where $`y` is the opening decision. Impose $`a+b=10`. Find the minimum continuous and binary bills and verify attaining schedules.

**Solution.** The existing plant falls short by at least one, so $`b\ge1`. Its supplier's link requires $`10y\ge1`, hence $`20y\ge2`. The schedule $`(a,b,y)=(9,1,1/10)` meets all rows and pays two. With a bit decision the positive output of the second plant forces $`y=1`, giving a bill of twenty. The schedule $`(9,1,1)` attains this value. Both capacity coefficients are already at most demand. Thus the individual demand-based tightening leaves this instance with a strict difference between the two minima. The residual unit required from the second plant is the feature the opening decision must account for when schedules are indivisible.
-/

def iATwo (a b y : ℝ) : Prop :=
  (0 ≤ a ∧ a ≤ 9) ∧ iABox 0 10 y b ∧ a+b = 10

theorem iATwoBills :
    (iATwo 9 1 (1/10) ∧ 20*(1/10:ℝ) = 2) ∧
    (iATwo 9 1 1 ∧ iABit 1 ∧ 20*(1:ℝ) = 20) ∧
    ∀ a b y, iATwo a b y →
      2 ≤ 20*y ∧ (iABit y → 20 ≤ 20*y) := by
  refine ⟨by norm_num [iATwo, iABox],
    by norm_num [iATwo, iABox, iABit], ?_⟩
  intro a b y h
  obtain ⟨⟨_, upper⟩, box, total⟩ := h
  have cap := box.2.2.2
  have low : 2 ≤ 20*y := by linarith
  refine ⟨low, ?_⟩
  intro bit
  rcases bit with e | e <;> linarith

/-!
The conclusion pairs two feasible witnesses with lower bounds quantified over arbitrary schedules. The continuous lower bound is available before opening the bit implication. This order reflects the economic comparison precisely. The binary certificate reuses information about the unavoidable positive purchase already obtained for the relaxation. Each bound concerns the same objective expression.
-/

/-!
# 5. Production, setups and inventory

A single product is due in several periods. Management can run a machine early and store the output, or wait and risk paying for another setup. A physical schedule obeys the inventory balance equation one period at a time. A useful formulation also records how each setup can contribute to demand by specific deadlines.

Wagner and Whitin's [Dynamic Version of the Economic Lot Size Model](https://ideas.repec.org/a/inm/ormnsc/v5y1958i1p89-96.html) is a classical reference for the economic question. The network connection is developed in [Valid inequalities and separation for uncapacitated fixed charge networks](https://www.sciencedirect.com/science/article/pii/0167637785900124). We analyze finite schedules directly. Periods start at index zero. Let $`s_k` be inventory entering period $`k`, $`q_k` production, $`d_k` demand and $`y_k` the setup indicator. Deliveries are made before the next period begins. We disallow backlogging whenever we impose $`s_k\ge0`, and keep track of exactly which arguments require a specified terminal stock.
-/

/-!
## Plate A deadline inside the horizon

The periods are connected by inventory carried forward. Production enters from above and the required withdrawals leave below. The dashed vertical marker ends the part of the schedule in which the first five units must be available.

The exercise uses a fractional schedule that meets each demand immediately. Inspect the middle setup. Its original capacity anticipates the last period as well. When checking the earlier deadline, only the part of that capacity that can serve the earlier demand matters. Follow that difference in the strengthened row.
-/

/-!
## 5.1 Summing the balances

The convention for physical flow is $`s_{k+1}+d_k=s_k+q_k`. At each step the beginning stock plus new production accounts for both the shipment and the ending stock. The first consistency check is whether the schedule also balances over an entire planning horizon.

**Theorem.** Suppose the flow equation holds for $`0\le k<N`. Then

$$`s_N+\sum_{k<N}d_k=s_0+\sum_{k<N}q_k.`

**Proof.** Rearrange each balance as $`s_{k+1}-s_k=q_k-d_k` and sum. The stock terms telescope because an intermediate stock enters once with positive sign and once with negative sign. Only $`s_N-s_0` remains. The right side separates into the sum of production minus the sum of demand. Move $`s_0` and the demand sum to opposite sides to obtain the assertion. At zero horizon the stock terms coincide and both sums are empty. The calculation itself requires no sign or setup conditions. It can therefore be used as an accounting check before a separate inspection of the machine limits.
-/

theorem iABalance (s q d : ℕ → ℝ) (N : ℕ)
    (flow : ∀ k, k < N →
      s (k+1)+d k = s k+q k) :
    s N + (∑ k ∈ Finset.range N, d k) =
      s 0 + ∑ k ∈ Finset.range N, q k := by
  have h : (∑ k ∈ Finset.range N, (s (k+1)-s k)) =
      ∑ k ∈ Finset.range N, (q k-d k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have e := flow k (Finset.mem_range.mp hk)
    linarith
  rw [Finset.sum_range_sub,
    Finset.sum_sub_distrib] at h
  linarith

/-!
The proof matches the horizon to a finite range, whose members are precisely the indices strictly below the given natural number. The flow hypothesis is requested only at these indices. The telescoping identity is the library result for successive differences, with the endpoint convention already encoded in its statement. The final comparison rearranges the resulting balance.
-/

/-!
## 5.2 A future demand limit

Suppose the plan must end with no inventory. Let $`D_i` be demand remaining from the beginning of period $`i` through that terminal date, recorded by $`D_i=d_i+D_{i+1}` with terminal value zero.

**Theorem.** If production is nonnegative and both recurrences hold, then $`s_k\le D_k` whenever the stock and remaining demand are both zero $`m` periods after $`k`.

**Proof.** Induct on $`m`, allowing the starting index to vary. At zero periods both quantities are zero by assumption. For $`m+1` periods first apply the induction hypothesis at $`k+1` with $`m` periods remaining. This gives $`s_{k+1}\le D_{k+1}`. Add $`d_k` to both sides. By the two recurrences the result is $`s_k+q_k\le D_k`. Nonnegative production permits dropping $`q_k`, proving the assertion. The proof uses the terminal condition rather than a local machine capacity to control how much stock can enter any period. Inventory exceeding all future requirements would conflict with that condition and nonnegative production.
-/

theorem iAFuture (s q d D : ℕ → ℝ)
    (flow : ∀ i, s (i+1)+d i = s i+q i)
    (rem : ∀ i, D i = d i+D (i+1))
    (pos : ∀ i, 0 ≤ q i)
    (k m : ℕ) (hs : s (k+m) = 0)
    (hd : D (k+m) = 0) :
    s k ≤ D k := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero] at hs hd
    exact hs.trans_le hd.ge
  | succ m ih =>
    have e : k+1+m = k+(m+1) := by omega
    have b := ih (k+1) (by rw [e]; exact hs)
      (by rw [e]; exact hd)
    linarith [flow k, rem k, pos k]

/-!
The statement uses sequences with the recurrences at every index, while the two terminal equalities specify the end of the particular interval being examined. Generalizing the starting index allows the shorter interval to begin one period later. Natural number arithmetic verifies that both intervals end at the same date. Induction is indexed by the remaining length of the interval.
-/

/-!
## 5.3 Measuring useful production before a deadline

Now fix an intermediate delivery deadline. Let $`D` denote demand through that deadline and $`s` current stock. Define remaining uncovered demand by $`R(D,s)=\max(D-s,0)`. If this period produces $`q` and ships $`d`, the updated arguments are $`D-d` and $`s+q-d`.

**Theorem.** Assume $`D,s,q\ge0`, $`y` is a bit and $`q\le Uy`. Then

$$`R(D,s)-R(D-d,s+q-d)\le\min(q,Dy).`

**Proof.** The updated difference before taking the maximum equals $`D-s-q`. If $`D-s\le0`, the original maximum is zero and the reduction cannot be positive. Otherwise the new maximum is at least $`D-s-q`, so the reduction is at most $`q`. To bound it by $`Dy`, consider the setup. If off, $`q\le0` and the first bound suffices. If on, the reduction cannot exceed the original maximum, which is at most $`D` since $`s\ge0` and $`D\ge0`. Taking the smaller bound finishes the comparison. Any quantity exceeding what remains to be shipped through the deadline can contribute nothing further to reducing uncovered demand.
-/

def iANeed (D s : ℝ) := max (D-s) 0

theorem iAUseful (D s q d U y : ℝ)
    (hd : 0 ≤ D) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (bit : iABit y) (link : q ≤ U*y) :
    iANeed D s - iANeed (D-d) (s+q-d) ≤
      min q (D*y) := by
  unfold iANeed
  have a := le_max_left (D-d-(s+q-d)) (0:ℝ)
  have b := le_max_right (D-d-(s+q-d)) (0:ℝ)
  have c : max (D-s) 0 - max (D-d-(s+q-d)) 0 ≤ q := by
    rcases le_total (D-s) 0 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  apply le_min c
  rcases bit with h | h
  · rw [h, mul_zero] at link ⊢
    exact c.trans link
  · rw [h, mul_one]
    have e : max (D-s) 0 ≤ D := max_le (by linarith) hd
    linarith

/-!
The capacity coefficient $`U` is used only in the branch where the setup is off. The upper limit $`D` when enabled comes from the stock and deadline data. Separating these two sources of information is what permits using a deadline shorter than the full production horizon. No sign condition on the shipment enters the calculation.
-/

/-!
## 5.4 A deadline inequality for any horizon

Take $`N` periods ending at a chosen deadline. Assume zero initial inventory, nonnegative stocks through the deadline and nonnegative remaining demands $`D_k` with $`D_N=0`. Let the remaining-demand and stock equations hold before $`N`. Production is nonnegative with $`q_k\le U_k y_k` and binary setups.

**Theorem.** Even if stock remains at the deadline, the total useful production by that date must satisfy

$$`D_0\le\sum_{k<N}\min(q_k,D_k y_k).`

**Proof.** Define $`R_k=\max(D_k-s_k,0)`. The two recurrences and the useful-production estimate bound $`R_k-R_{k+1}` by the indicated minimum. Add these bounds over the periods. The left side telescopes to $`R_0-R_N`. At the beginning, initial stock is zero and remaining demand is nonnegative, so $`R_0=D_0`. At the deadline the remaining demand is zero and stock is nonnegative, so $`R_N=0`. Substitution gives the inequality. The argument never requires that all current production be used by the selected deadline. Any excess stock is absorbed by the maximum in the definition of remaining uncovered demand.
-/

theorem iADeadline (s q d D y U : ℕ → ℝ) (N : ℕ)
    (init : s 0 = 0) (last : D N = 0)
    (stock : ∀ i, i ≤ N → 0 ≤ s i)
    (need : ∀ i, i ≤ N → 0 ≤ D i)
    (flow : ∀ i, i < N → s (i+1) = s i+q i-d i)
    (rem : ∀ i, i < N → D (i+1) = D i-d i)
    (run : ∀ i, i < N → 0 ≤ q i ∧ iABit (y i) ∧
      q i ≤ U i*y i) :
    D 0 ≤ ∑ i ∈ Finset.range N,
      min (q i) (D i*y i) := by
  let R := fun i => iANeed (D i) (s i)
  have a : R 0 = D 0 := by
    simp [R, iANeed, init,
      max_eq_left (need 0 (by omega))]
  have b : R N = 0 := by
    simp [R, iANeed, last,
      max_eq_right (neg_nonpos.mpr (stock N le_rfl))]
  have e := Finset.sum_range_sub (fun i => -R i) N
  rw [a, b] at e
  refine le_trans (le_of_eq (show D 0 = ∑ i ∈
    Finset.range N, (-R (i+1) - -R i) by linarith))
    (Finset.sum_le_sum ?_)
  intro i hi; have h := Finset.mem_range.mp hi
  obtain ⟨p, t, j⟩ := run i h
  unfold R; rw [flow i h, rem i h, neg_sub_neg]
  exact iAUseful _ _ _ _ _ _ (need i h.le)
    (stock i h.le) p t j

/-!
The potential is negated before applying the finite telescoping lemma so that its successive differences measure decreases in unmet demand. Both endpoint calculations are explicit. The interior terms call the single-period result, with range membership furnishing the strict inequality needed to retrieve the local flow and setup hypotheses. The initial deadline demand can also be zero.
-/

/-!
## 5.5 Producing ordinary linear rows

The minimum in the deadline formula is useful for analysis. A model written as linear inequalities can instead choose one of its two terms independently for each period. Let $`S` be any finite set of indices.

**Theorem.** Suppose $`D_0\le\sum_{i<N}\min(q_i,D_i y_i)`. Then for every $`S`,

$$`D_0\le\sum_{i<N} z_i,`

where $`z_i=q_i` for $`i\in S` and $`z_i=D_i y_i` otherwise.

**Proof.** For each period in $`S` the minimum is at most its first argument, namely $`q_i`. Outside $`S` it is at most the second argument $`D_i y_i`. Thus the original summand is bounded by the proposed linear summand for every period. Sum these inequalities over the range and apply the assumed deadline bound. The construction treats the remaining demands as fixed data. The set can include all periods or none, and membership decisions outside the selected range play no role in the row. A chosen subset gives one fixed inequality for all proposed schedules.
-/

theorem iALotRows (q D y : ℕ → ℝ) (N : ℕ)
    (h : D 0 ≤ ∑ i ∈ Finset.range N,
      min (q i) (D i*y i)) (S : Finset ℕ) :
    D 0 ≤ ∑ i ∈ Finset.range N,
      if i ∈ S then q i else D i*y i := by
  apply h.trans
  apply Finset.sum_le_sum
  intro i _
  split
  · exact min_le_left _ _
  · exact min_le_right _ _

/-!
The membership test is a choice made in specifying the inequality. It is independent of the real decision variables. The formal result quantifies over all such choices and starts from the aggregate minimum inequality, so no repetition of the inventory-flow proof is needed for distinct subsets. The right side keeps a common summation range.
-/

/-!
## 5.6 Accounting for holding costs

Suppose one unit of inventory held at the end of any period costs one unit of money. The total bill through $`N` periods is the sum of the ending stocks. A useful check expresses that sum in terms of the timing of production and deliveries.

**Theorem.** If $`s_{k+1}=s_k+q_k-d_k` for $`k<N`, then

$$`\sum_{k<N}s_{k+1}=Ns_N+\sum_{k<N}k(d_k-q_k).`

**Proof.** The empty horizon gives zero on both sides. Suppose the identity holds through $`N` periods. Add $`s_{N+1}` to the bill. In the earlier expression replace $`s_N` by $`s_{N+1}+d_N-q_N` using the balance. The old terminal term becomes $`Ns_{N+1}+N(d_N-q_N)`. The new charge brings the first coefficient to $`N+1`, and the other term appends the missing weighted difference to the sum. This gives the claimed identity at the longer horizon, retaining the cost of any final stock. The date weights record how many earlier period endings precede a particular production or delivery date in the calendar.
-/

theorem iAHolding (s q d : ℕ → ℝ) (N : ℕ)
    (flow : ∀ i, i < N → s (i+1) = s i+q i-d i) :
    (∑ i ∈ Finset.range N, s (i+1)) =
      N*s N + ∑ i ∈ Finset.range N, i*(d i-q i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e := ih (fun i hi =>
      flow i (Nat.lt_succ_of_lt hi))
    have f := flow N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      e, Nat.cast_succ, f]
    ring

/-!
The weight $`i` is a natural period index converted into the reals when multiplying by a quantity. The successor rewrite exposes the additional ending stock and uses the existing balance exactly once. No assumption of zero terminal stock is built into this accounting identity. The proof tracks the terminal term explicitly through induction.
-/

/-!
## 5.7 A three-period stress test

**Exercise.** Demands in chronological order are two, three and one. There is no initial or terminal stock. Use capacities six, four and one, equal to demand remaining to the end. Show that every binary plan with nonnegative intermediate stocks obeys $`q_0+3y_1\ge5`. Exhibit a fractional plan obeying the original capacities and balances but violating the row.

**Solution.** After the first period $`q_0\ge2` because demand is met without backlogging. If the second setup is on, adding three proves the row. If it is off, production there is zero and the first period alone must cover five units through the second delivery. For the fractional plan produce exactly the current demands and carry nothing. Choose opening shares $`1/3,3/4,1`. All capacity bounds hold at equality, but the proposed left side is $`2+9/4=17/4`, below five. This row uses the deadline after two periods, before the last unit of demand. The last setup has no role in covering that earlier delivery.
-/

def iAThree (a b c x y z s t : ℝ) : Prop :=
  iABox 0 6 x a ∧ iABox 0 4 y b ∧ iABox 0 1 z c ∧
  0 ≤ s ∧ 0 ≤ t ∧ s+2 = a ∧ t+3 = s+b ∧ 1 = t+c

theorem iAThreeTest :
    (∀ a b c x y z s t,
      iAThree a b c x y z s t → iABit y →
      5 ≤ a+3*y) ∧
    (iAThree 2 3 1 (1/3) (3/4) 1 0 0 ∧
      2 + 3*(3/4:ℝ) < 5) := by
  constructor
  · intro a b c x y z s t h bit
    obtain ⟨_, p, _, hs, ht, u, v, _⟩ := h
    have bound := p.2.2.2
    rcases bit with e | e
    · rw [e] at bound ⊢
      linarith
    · rw [e]
      linarith
  · norm_num [iAThree, iABox]

/-!
The proof of the valid row requires only the second setup to be integral. The first and final links are present in the schedule predicate so the numerical witness is tested against the entire three-period model. Two named stock variables appear because the initial and final stocks have already been fixed to zero.
-/

/-!
# 6. Where should the depots open?

A distribution plan opens depots and assigns customer demand to them. The accounting is most transparent if every customer requests one unit of service. Then $`x_{ij}` is the share of customer $`j` assigned to depot $`i`, and the opening decision $`y_i` determines whether that depot is available. We first allow a customer to split its demand. A depot without a physical capacity limit still cannot supply more than the whole demand of any individual customer.

The classical report [The Uncapacitated Facility Location Problem](https://hdl.handle.net/1813/8491) surveys the model, and [Integrality gaps for strengthened LP relaxations](https://arxiv.org/abs/1305.5998) examines related capacitated problems. We will derive the role of customer-specific links directly. Our final example uses three depots and eligibility restrictions. It will let us compute both optimal bills and see why even a careful formulation of each individual link can leave a gap after the customer requirements are imposed together.
-/

/-!
## Plate Three service territories

Each side of the triangle is a territory. Only its endpoint depots can serve it. Numbers drawn inside the circles are opening levels. Compare the fractional plan on the left with the binary plan on the right.

A customer can assemble service from two half-open depots in the relaxation. In the binary model every side must touch an open depot. Notice the symmetry of the first solution and the choice made by the second. Use the three service inequalities to compare the total cost with the lower bounds developed in the chapter.
-/

/-!
## 6.1 Service shares have natural upper bounds

Let $`I` be a finite set of depots and $`J` a finite set of customers. At each customer require nonnegative shares and exact completion,

$$`\sum_{i\in I}x_{ij}=1.`

**Theorem.** Every entry of the assignment table lies in the unit interval. In particular, a unit upper bound on any one assignment is valid even without specifying a depot's total capacity.

**Proof.** Fix a customer $`j` and a depot $`i`. Nonnegativity gives the lower bound. For the upper bound, compare $`x_{ij}` with the sum of its entire column. The other entries in the column are nonnegative, so including them cannot decrease the value. The column sums to one by the completion constraint. This proves $`x_{ij}\le1`. The argument can be repeated at any selected pair and does not use integrality or a restriction on the number of depots splitting a particular demand. The source of this upper bound is the customer's total requirement.
-/

def iAService {I J : Type} [Fintype I]
    (x : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i, x i j = 1

theorem iAShareRange {I J : Type} [Fintype I]
    (x : I → J → ℝ) (h : iAService x)
    (i : I) (j : J) :
    0 ≤ x i j ∧ x i j ≤ 1 := by
  have a := Finset.single_le_sum
    (f := fun k => x k j) (fun k _ => h.1 k j)
    (Finset.mem_univ i)
  exact ⟨h.1 i j, a.trans (h.2 j).le⟩

/-!
The service predicate sums over depots for one fixed customer. The formal statement therefore needs finiteness only on the depot index. The pointwise lower hypothesis supplies the signs for every summand, and the column equality turns the single-term bound into the explicit capacity of one. Customer finiteness becomes relevant when summing across a row.
-/

/-!
## 6.2 Two ways to close a depot

A compact description links the entire row of a depot to its opening decision by $`\sum_j x_{ij}\le |J|y_i`. A longer description requires $`x_{ij}\le y_i` separately for every customer. Neither description adds a restriction on splitting service among available sites.

**Theorem.** With exact service, nonnegative assignments and binary depot decisions, the family of aggregate links is equivalent to the family of individual links.

**Proof.** Fix a depot $`i`. Its row of customer shares lies in the unit interval by the previous result. The opening bit plays the role of a common authorization for all these customer tasks. The permit equivalence therefore identifies the separate links for this row with their sum bound. Apply the forward implication for every depot to obtain the full aggregate system. Apply the reverse implication for every depot to recover all individual links. In particular the two descriptions admit the same assignments for every fixed pattern of integer openings.
-/

theorem iADepotLinks {I J : Type}
    [Fintype I] [Fintype J]
    (x : I → J → ℝ) (y : I → ℝ)
    (serve : iAService x) (bits : ∀ i, iABit (y i)) :
    (∀ i j, x i j ≤ y i) ↔
    (∀ i, ∑ j, x i j ≤ (Fintype.card J : ℝ)*y i) := by
  have row (i : I) :=
    iAPermit (x i) (y i) (bits i)
      (iAShareRange x serve i)
  constructor
  · intro links i
    exact (row i).mp (links i)
  · intro aggregate i
    exact (row i).mpr (aggregate i)

/-!
The proof instantiates the authorization lemma once for an arbitrary depot. Its interval premise is supplied by partially applying the share theorem at the same depot. Both directions of the resulting equivalence are then used under an outer universal quantifier over sites. Each use takes the same assignment table as input.
-/

/-!
## 6.3 A fractional dispatch accepted by aggregation

The preceding equivalence used integrality of the opening decisions. For fractional decisions the two versions can give different answers even when all customer demands are met and each opening is within its allowed range.

**Theorem.** With two depots and two customers there exists a nonnegative table meeting both customer equations and both aggregate links at opening shares one half, yet violating a separate customer link.

**Proof.** Give the first customer entirely to the first depot and the second customer entirely to the second depot. All four entries are zero or one, so the table is nonnegative. Its columns each sum to one. Each row also sums to one, exactly the product of two customers and opening share one half. Thus the aggregate links are satisfied. But the first customer receives one unit from a depot open to extent only one half, violating its individual link. The construction identifies the exact row responsible for excluding this point in the more detailed relaxation.
-/

theorem iAFractionalDispatch :
    ∃ x : Fin 2 → Fin 2 → ℝ,
      iAService x ∧
      (∀ i, ∑ j, x i j ≤ 2*(1/2:ℝ)) ∧
      (1/2:ℝ) < x 0 0 := by
  let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
  refine ⟨x, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x]
  · intro j
    fin_cases j <;> norm_num [x, Fin.sum_univ_succ]
  · intro i
    fin_cases i <;> norm_num [x, Fin.sum_univ_succ]
  · norm_num [x]

/-!
Both row capacities are written with the same numerical opening share, so there is no auxiliary vector to choose. Enumeration checks each sign, column total and row inequality. The final clause exhibits a strict violation at a named coordinate, which is sufficient to distinguish the feasible sets. The table has a single nonzero entry per column.
-/

/-!
## 6.4 Customer prices as a bill certificate

Let $`c_{ij}` be delivery costs and $`F_i` opening fees. Suppose we propose a price $`p_j` per customer. A delivery from a cheap depot might cost less than the proposed price, so allow a nonnegative contribution $`r_{ij}` from its opening bill.

**Theorem.** Suppose $`p_j\le c_{ij}+r_{ij}`, $`\sum_j r_{ij}\le F_i`, $`r_{ij}\ge0`, $`y_i\ge0` and $`x_{ij}\le y_i`. Under exact nonnegative service,

$$`\sum_j p_j\le\sum_i(F_i y_i+\sum_j c_{ij}x_{ij}).`

**Proof.** For each customer multiply its price by its unit total of service. Reorder the resulting terms by depot. A term $`p_jx_{ij}` is bounded by $`c_{ij}x_{ij}+r_{ij}x_{ij}` by nonnegativity of the assignment. The separate link bounds its last term by $`r_{ij}y_i`. At a fixed depot these extra contributions sum to at most $`F_i y_i` by the budget and the nonnegative opening level. Add the resulting depot bounds to complete the comparison. This calculation charges each depot at most its own full opening payment scaled by its opening level.
-/

theorem iADepotPrice {I J : Type}
    [Fintype I] [Fintype J]
    (x c r : I → J → ℝ) (F y : I → ℝ) (p : J → ℝ)
    (h : iAService x) (openY : ∀ i, 0 ≤ y i)
    (link : ∀ i j, x i j ≤ y i)
    (pos : ∀ i j, 0 ≤ r i j)
    (pay : ∀ i j, p j ≤ c i j+r i j)
    (budget : ∀ i, ∑ j, r i j ≤ F i) :
    ∑ j, p j ≤ ∑ i, (F i*y i+∑ j, c i j*x i j) := by
  have e : (∑ j, p j) = ∑ i, ∑ j, p j*x i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum, h.2 j, mul_one]
  rw [e]
  apply Finset.sum_le_sum
  intro i _
  have b := mul_le_mul_of_nonneg_right (budget i)
    (openY i)
  refine le_trans ?_ (add_le_add b le_rfl)
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  linarith [mul_le_mul_of_nonneg_right (pay i j)
    (h.1 i j), mul_le_mul_of_nonneg_left (link i j)
    (pos i j)]

/-!
The first equality rearranges the price total using the service equations. The remainder then works inside a single depot row. The nonnegative contribution is multiplied by the opening bound only after the delivery cost has been separated. This is exactly where the separate link enters the certificate. The signs of delivery costs remain unrestricted.
-/

/-!
## 6.5 Eliminating a two-depot assignment

Suppose an individual customer is eligible to use exactly two depots with nonnegative opening levels $`a,b`. It can assign share $`x` to the first and $`1-x` to the second. Each share must be nonnegative and no larger than the corresponding opening.

**Theorem.** A feasible split exists if and only if $`1\le a+b`.

**Proof.** For necessity add $`x\le a` and $`1-x\le b`. Their left sides sum to one. Conversely suppose $`a+b\ge1`. Choose $`x=\min(a,1)`. The first share is nonnegative and at most $`a`. It is at most one, so the second share is nonnegative. To see that the second is at most $`b`, note that $`1-b\le a` by the sum condition and $`1-b\le1` by nonnegativity of $`b`. Hence $`1-b\le\min(a,1)=x`. Rearrangement gives the required second link. No joint capacity shared with other customers is being imposed in this elimination. The minimum formula fills the first share up to its available limit.
-/

def iAEligible (a b : ℝ) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x ≤ a ∧ 0 ≤ 1-x ∧ 1-x ≤ b

theorem iAPair (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    iAEligible a b ↔ 1 ≤ a+b := by
  constructor
  · rintro ⟨x, _, p, _, q⟩
    linarith
  · intro h
    refine ⟨min a 1, le_min ha zero_le_one,
      min_le_left _ _,
      sub_nonneg.mpr (min_le_right _ _),
      ?_⟩
    have t : 1-b ≤ min a 1 :=
      le_min (by linarith) (by linarith)
    linarith

/-!
The existential variable records the first service share and the second is defined implicitly by subtraction from one. The constructed split is valid even when the first opening exceeds one. The proof therefore needs only nonnegative openings, despite the usual application in which both are capped at one. The complement enforces unit total automatically.
-/

/-!
## 6.6 Three overlapping service territories

There are three depots with openings $`a,b,c`. Three unit customers have eligible pairs $`(a,b)`, $`(b,c)` and $`(c,a)` respectively. Call a point feasible when all opening levels lie in the unit interval and all three customers admit linked service splits. Each depot costs one.

**Theorem.** Every feasible point satisfies $`3/2\le a+b+c`. If the openings are bits then $`2\le a+b+c`.

**Proof.** Eliminating the individual shares gives $`a+b\ge1`, $`b+c\ge1` and $`c+a\ge1`. Add these inequalities. Each opening appears twice, giving $`2(a+b+c)\ge3`. For the stronger bound, only the first opening needs to be tested. If $`a=0`, the two inequalities involving $`a` require both $`b` and $`c` to be at least one. If $`a=1`, the inequality $`b+c\ge1` provides the other unit. This argument uses only the specified customer eligibility and the individual opening links. In particular the second unit is required whether the first depot is opened or left closed. Each eligible pair has to supply an entire unit of service.
-/

def iATerritory (a b c : ℝ) : Prop :=
  (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧
  (0 ≤ c ∧ c ≤ 1) ∧ iAEligible a b ∧
  iAEligible b c ∧ iAEligible c a

theorem iATerritoryBound (a b c : ℝ)
    (h : iATerritory a b c) :
    3/2 ≤ a+b+c ∧ (iABit a → 2 ≤ a+b+c) := by
  obtain ⟨x, y, z, u, v, w⟩ := h
  have p := (iAPair a b x.1 y.1).mp u
  have q := (iAPair b c y.1 z.1).mp v
  have r := (iAPair c a z.1 x.1).mp w
  constructor
  · linarith
  · intro bit
    rcases bit with e | e <;> linarith

/-!
The formal conclusion preserves the stronger statement proved in the argument. Only the first opening has to be binary for the second lower bound to apply. The other two opening variables remain real, and their eligibility constraints are obtained by separately projecting each customer's assignment. Each customer has its own existential witness.
-/

/-!
## 6.7 Computing both optimal bills

**Exercise.** In the three-territory example, find a fractional plan and a fully binary plan attaining their respective lower bounds. Compute the ratio of the binary optimum to the relaxed optimum.

**Solution.** Set each opening to one half. Every eligible pair has total opening one, so the two-depot result provides a valid split for every customer. These assignments can coexist because there is no shared capacity limit at a depot. The bill is three halves. For the binary schedule open the first two depots and leave the third closed. The three pair sums are two, one and one. Each customer can therefore be served, and the bill is two. Both plans attain the corresponding bounds just proved, so both are optimal in their respective models. The ratio is $`2/(3/2)=4/3`. Here the fractional advantage occurs with customer-specific links already in place, unlike the earlier equal-opening example that relied on aggregation.
-/

theorem iATerritoryOpt :
    (iATerritory (1/2) (1/2) (1/2) ∧
      (1/2:ℝ)+1/2+1/2 = 3/2) ∧
    (iATerritory 1 1 0 ∧ iABit 1 ∧ iABit 0 ∧
      (1:ℝ)+1+0 = 2) ∧
    (∀ a b c, iATerritory a b c →
      3/2 ≤ a+b+c ∧
      (iABit a → iABit b → iABit c → 2 ≤ a+b+c)) ∧
    (2:ℝ)/(3/2) = 4/3 := by
  have e := (iAPair (1/2) (1/2)
    (by norm_num) (by norm_num)).mpr (by norm_num)
  have p := (iAPair 1 1 zero_le_one zero_le_one).mpr
    (by norm_num)
  have q := (iAPair 1 0 zero_le_one le_rfl).mpr
    (by norm_num)
  have r := (iAPair 0 1 le_rfl zero_le_one).mpr
    (by norm_num)
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · exact ⟨⟨by norm_num, by norm_num, by norm_num,
      e, e, e⟩, by norm_num⟩
  · exact ⟨⟨by norm_num, by norm_num, by norm_num,
      p, q, r⟩, Or.inr rfl, Or.inl rfl, by norm_num⟩
  · intro a b c h
    have u := iATerritoryBound a b c h
    exact ⟨u.1, fun x _ _ => u.2 x⟩

/-!
The proof packages feasibility, exact objective values, universal lower bounds and the quotient in one statement. The order of eligible pairs matters for the two mixed binary pairs. Both are checked because the existential service share is attributed to the first depot of its pair. Each orientation therefore has its own share witness.
-/

/-!
# 7. Rounding an aggregate halfspace

Consider a corner of a linear relaxation where two resource limits bind. The individual limits may have relatively prime coefficients, while a combination prices every activity in multiples of three. If the available budget leaves two units after division by three, no integer plan can spend those last units. This observation leads to a Chvátal–Gomory inequality. The main task is identifying exactly which quantity takes integer values. Dadush, Dey and Vielma study the geometry obtained by imposing a whole family of rounded inequalities in [On the Chvátal–Gomory Closure of a Compact Convex Set](https://arxiv.org/abs/1011.1710). Here we work through one inequality at a time. We keep multipliers as integer numerators over a common positive denominator, which allows all comparisons to be checked before division. The resulting proof separates row aggregation, collection of like terms, and use of the lattice. Those steps reappear when the rows express conflicts around an odd cycle.
-/

/-!
## Plate A price for the last fraction

The two resource boundaries meet above the diagonal cut. Each small dot is an integer point in the displayed nonnegative window that satisfies both original resource inequalities. The orange corner is feasible only for the relaxation.

The two rows give equal combined prices to the coordinates. After dividing out that common price, compare the total at the corner with the last attainable integer total. The exercise proves the diagonal bound without requiring either coordinate to be nonnegative. The window merely selects part of the geometry to show.
-/

/-!
## 7.1 Adding priced rows

**Theorem.** Take a finite row set $`R`. For each row $`i` let $`u_i` be its evaluated left side and $`b_i` its budget, both integers. If $`u_i\le b_i` and the integer price $`p_i` is nonnegative on $`R`, then

$$`\sum_{i\in R}p_i u_i\le\sum_{i\in R}p_i b_i.`

The activities themselves may include negative terms. In particular, equality constraints represented by two opposite inequalities can enter with a positive price on either orientation.

**Proof.** The unused amount $`b_i-u_i` is nonnegative for each priced row. Multiplication by $`p_i` preserves this order, including when the row has zero price. Summing the individual comparisons gives the desired bound. Equivalently, the gap between the two displayed sums is the total priced slack. A zero price can therefore conceal slack in the corresponding resource. Equality of the aggregate alone would tell us nothing about such a resource.
-/

def iBLoad (S : Finset ℕ) (a x : ℕ → ℤ) : ℤ :=
  ∑ j ∈ S, a j * x j

theorem iBPrice (R : Finset ℕ) (p u b : ℕ → ℤ)
    (hp : ∀ i ∈ R, 0 ≤ p i)
    (hu : ∀ i ∈ R, u i ≤ b i) :
    iBLoad R p u ≤ iBLoad R p b := by
  unfold iBLoad
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (hu i hi) (hp i hi)

/-!
The same finite pairing will represent a resource load on columns and a price applied to rows. Its first argument determines which coordinates participate. Restricting both hypotheses to that set means that extending the arrays with arbitrary unused entries preserves applicability. No implicit convention about padding with zeros enters the proof.
-/

/-!
## 7.2 Collecting the column prices

**Theorem.** Let $`A` be an integer array on finite row and column sets $`R,S`, with integer prices $`p_i` and activities $`x_j`. Define a column price $`c_j=\sum_{i\in R}p_i A_{ij}`. The priced total of the evaluated rows equals the evaluation of the new row,

$$`\sum_i p_i\Big(\sum_j A_{ij}x_j\Big)=\sum_j c_j x_j.`

All row and column indices here range over their indicated sets. This equality holds for signed prices and signed activities.

**Proof.** Distribute each $`p_i` across its finite inner sum. By associativity every summand has the form $`(p_i A_{ij})x_j`. Interchange the sums, collecting all contributions with a fixed column $`j`. Its activity $`x_j` is common to them, so factoring it out leaves exactly the price $`c_j`. This also explains why divisibility of a collected column can appear even when several individual entries in that column have nonzero residues.
-/

def iBColumn (R : Finset ℕ) (p : ℕ → ℤ)
    (A : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ R, p i * A i j

theorem iBCollect (R S : Finset ℕ) (p x : ℕ → ℤ)
    (A : ℕ → ℕ → ℤ) :
    iBLoad R p (fun i => iBLoad S (A i) x) =
      iBLoad S (iBColumn R p A) x := by
  unfold iBLoad iBColumn
  simp only [Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

/-!
Both sides expand to nested finite sums of identically associated products. The last line exchanges the binders. Signed prices are harmless in this identity because no comparison occurs. Keeping this lemma independent of feasibility also permits reuse for the algebra of equality rows and substitutions involving complements of variables.
-/

/-!
## 7.3 The gap between lattice levels

**Theorem.** Suppose $`t,q,d,B` are integers with $`d>0`. If $`dt\le B` and $`B<d(q+1)`, then $`t\le q`. In particular the upper limit $`B` need never be written as an explicit quotient and remainder. Any proposed rounded bound $`q` can be tested against its next lattice level.

**Proof.** If $`t>q`, then integrality gives $`t\ge q+1`. Multiplying by $`d` preserves the comparison. The resulting lower bound $`dt\ge d(q+1)` contradicts the strict upper bound on $`B`. This argument uses the same order when $`B` is negative. For example, $`3t\le-1` excludes the level zero and forces $`t\le-1`. Truncating a negative quotient toward zero would lose that conclusion. To certify that $`q` is the best bound available from this single scalar comparison, one would additionally check $`dq\le B`.
-/

theorem iBRound (d t B q : ℤ)
    (hd : 0 < d) (ht : d * t ≤ B)
    (hnext : B < d * (q + 1)) :
    t ≤ q := by
  by_contra h
  have hstep : q + 1 ≤ t := by omega
  have hm := mul_le_mul_of_nonneg_left hstep hd.le
  exact (not_lt_of_ge (hm.trans ht)) hnext

/-!
The discrete step occurs in the small goal handled by omega. Multiplication by the symbolic denominator then uses a separate order lemma. This division of labor keeps nonlinear expressions out of the integer arithmetic step. The strict inequality is indispensable because the next level is feasible at equality.
-/

/-!
## 7.4 A complete rounded row

**Theorem.** Suppose an integer vector $`x` on $`S` satisfies the integer rows $`Ax\le b` on $`R`. Let $`p` be nonnegative integer row prices and $`d` a positive integer. If for every $`j\in S` the collected coefficient is $`dc_j` with $`c_j` integral, and $`p^\top b<d(q+1)` for an integer $`q`, then

$$`\sum_{j\in S}c_j x_j\le q.`

No sign restriction is required on $`x`.

**Proof.** Price and add all rows, getting $`p^\top Ax\le p^\top b`. Collect the column prices. Substituting the specified multiples gives $`\sum_j (dc_j)x_j`, which equals $`d\sum_j c_jx_j` by distributivity. The sum after factoring out $`d` is an integer because all its summands are integers. Apply the preceding lattice comparison. In the usual rational description the multiplier on row $`i` would be $`p_i/d`. The collected coefficient test ensures that this rational combination has an integral normal.
-/

theorem iBCut (R S : Finset ℕ) (A : ℕ → ℕ → ℤ)
    (p b c x : ℕ → ℤ) (d q : ℤ)
    (hp : ∀ i ∈ R, 0 ≤ p i)
    (hx : ∀ i ∈ R, iBLoad S (A i) x ≤ b i)
    (hd : 0 < d)
    (hc : ∀ j ∈ S, iBColumn R p A j = d * c j)
    (hb : iBLoad R p b < d * (q + 1)) :
    iBLoad S c x ≤ q := by
  apply iBRound d _ _ q hd _ hb
  have h := iBPrice R p
    (fun i => iBLoad S (A i) x) b hp hx
  rw [iBCollect] at h
  apply le_trans _ h
  unfold iBLoad
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [hc j hj, mul_assoc]

/-!
All row and column tests are local to the finite arrays. The proof transports feasibility through the two earlier results before comparing individual terms. After substitution those terms coincide. Later we can weaken the equality test to a one-sided comparison by assuming the corresponding activities are nonnegative.
-/

/-!
## 7.5 Allowing coefficient remainders

**Theorem.** Let $`a,c,x` be integer arrays on $`S`. Suppose $`x_j\ge0`, $`dc_j\le a_j` for all $`j\in S`, and $`d>0` is integral. If the load $`a^\top x\le B` and $`B<d(q+1)` for integers $`B,q`, then $`c^\top x\le q`. This permits rounding coefficients downward separately after an aggregate row has been obtained.

**Proof.** For each $`j`, multiply the coefficient comparison by $`x_j`. The product on the left is $`d(c_j x_j)`. Summation gives $`d(c^\top x)\le a^\top x`, and the budget comparison excludes the next lattice level. A negative activity could reverse a coefficient comparison. For instance take one column with $`a=1`, $`d=2`, $`c=0`, $`x=-1`, $`B=-1` and $`q=-1`. The budget holds but the proposed cut would demand $`0\le-1`. The sign condition therefore has a concrete role in validity.
-/

theorem iBLowerRow (S : Finset ℕ) (a c x : ℕ → ℤ)
    (d B q : ℤ) (hd : 0 < d)
    (hx : ∀ j ∈ S, 0 ≤ x j)
    (hc : ∀ j ∈ S, d * c j ≤ a j)
    (ha : iBLoad S a x ≤ B)
    (hb : B < d * (q + 1)) :
    iBLoad S c x ≤ q := by
  apply iBRound d _ B q hd _ hb
  apply le_trans _ ha
  unfold iBLoad
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc j hj) (hx j hj)

/-!
The hypotheses allow a different remainder at every column. Only its lower bound matters for validity. Choosing a smaller coefficient than the floor weakens the row on nonnegative activities and still passes the test. The direction of multiplication in the final line records exactly which sign condition protects the comparison.
-/

/-!
## 7.6 Passing a bound to mixtures

**Theorem.** Index a finite family of real row evaluations $`v_i` by $`R`. Suppose $`v_i\le q` for every $`i\in R`, and $`\lambda_i` are nonnegative real weights of sum one on $`R`. Then $`\sum_i\lambda_i v_i\le q`. In particular, the value of a linear row at any convex combination of integer plans satisfying the row obeys its original bound.

**Proof.** Multiply each individual inequality by the corresponding nonnegative weight. Their sum bounds the weighted evaluation by $`\sum_i\lambda_i q`. Pull $`q` outside the sum and use normalization to obtain $`q`. For a linear row, evaluating after taking the mixture gives precisely the same weighted evaluation by finite distributivity. The lattice argument has already done its work on the separate plans. A mixture can have fractional coordinates, so attempting to round its evaluation directly would discard the hypothesis that made rounding legitimate.
-/

theorem iBMixture (R : Finset ℕ) (v w : ℕ → ℝ)
    (q : ℝ) (hw : ∀ i ∈ R, 0 ≤ w i)
    (ht : ∑ i ∈ R, w i = 1)
    (hv : ∀ i ∈ R, v i ≤ q) :
    ∑ i ∈ R, w i * v i ≤ q := by
  calc
    _ ≤ ∑ i ∈ R, w i * q := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hv i hi)
        (hw i hi)
    _ = q := by rw [← Finset.sum_mul, ht, one_mul]

/-!
This result takes evaluations as its input, so it applies equally well to an affine row with an included constant term. The weights can be irrational. Using reals here makes the assertion suitable for mixtures on the full convex hull. An empty index set cannot satisfy the normalization hypothesis.
-/

/-!
## 7.7 A corner priced in thirds

**Exercise.** For integers $`x,y` satisfying $`2x+y\le4` and $`x+2y\le4`, derive the tight bound $`x+y\le2`. Exhibit a fractional point satisfying both original limits at equality that violates the bound. Also give an integer point attaining the bound. There are no sign restrictions on the variables.

**Solution.** Price each row at one and sum. The coefficient of each variable becomes three and the available budget is eight. Since $`8<3(2+1)`, applying the lattice comparison to $`x+y` gives two. The integer plan $`(2,0)` uses four units of the first resource and two of the second. Its coordinate sum is two. For the intersection of the two boundary lines subtract the equations to get $`x=y`. Either line now gives $`x=y=4/3`. Their sum is $`8/3`, strictly larger than two. Thus the new line separates this corner from every convex combination of integer plans.
-/

theorem iBThirds :
    (∀ x y : ℤ, 2*x + y ≤ 4 → x + 2*y ≤ 4 →
      x + y ≤ 2) ∧
    (∃ x y : ℤ, 2*x + y ≤ 4 ∧ x + 2*y ≤ 4 ∧
      x + y = 2) ∧
    (∃ x y : ℝ, 2*x + y = 4 ∧ x + 2*y = 4 ∧
      2 < x + y) := by
  refine ⟨?_, ⟨2, 0, by norm_num⟩,
    ⟨4/3, 4/3, by norm_num⟩⟩
  intro x y hx hy
  apply iBRound 3 _ 8 2 (by norm_num) _ (by norm_num)
  linarith

/-!
The three components use distinct quantifiers. The universal implication proves validity, the integer witness proves sharpness, and the real witness proves strict improvement over the two initial rows. Giving all three prevents a favorable picture at one point from standing in for validity. The exact fractions also avoid tolerances near a boundary.
-/

/-!
# 8. Parity and forbidden corners

An even parity constraint on a set of switches permits each pair to change together while excluding every single switch change. Its equation $`\sum_j x_j=2k` needs an integer auxiliary variable $`k`. Relax that variable and the equation alone permits any corner of the unit cube. We will work in the original switch coordinates and attach a supporting inequality to each excluded corner. The coefficients have a geometric interpretation as instructions to measure distance along cube edges. The same construction has relatives in models where strings of binary variables represent larger integer domains. Ermel and Walter examine such ordered groups in [Parity Polytopes and Binarization](https://arxiv.org/abs/1803.10561). Our argument keeps the switches unordered. It establishes validity in every finite dimension, identifies precisely the binary points that survive, and works out a real convex decomposition in dimension three. Describing all real points in higher dimensions would require an additional argument.
-/

/-!
## Plate Four corners of even parity

The labels record the three switch values in order. The four highlighted corners contain an even number of ones. The remaining corners each have an associated inequality that excludes that particular binary state.

The projection of the cube makes some edges appear to meet away from a vertex. Only labeled circles represent states. Imagine joining the four highlighted vertices to one another in three dimensions. In the exercise, the coefficients of a point in that tetrahedron are recovered directly from its three coordinates.
-/

/-!
## 8.1 Measuring disagreement with a bit

**Theorem.** For bits $`u,v\in\{0,1\}` the integer quantity

$$`\delta(u,v)=u+v-2uv`

is nonnegative and vanishes exactly when the two bits coincide. With $`v` fixed as a reference switch this expression is affine in $`u`. That feature will allow a sum of coordinate disagreements to be interpreted as a single linear inequality with a constant term.

**Proof.** If the reference is zero, the product vanishes and the expression reduces to $`u`. Its two possible values are zero for agreement and one for disagreement. If the reference is one, the expression is $`1-u`, again zero for agreement and one for disagreement. In both cases the expression remains nonnegative at any real $`u` between zero and one. The binary statement identifies the unit cost of leaving a corner by one edge. Summing over coordinates will charge each changed switch once, regardless of the orientation of the change.
-/

def iBBit (x : ℤ) : Prop := x = 0 ∨ x = 1

def iBDelta (u v : ℤ) : ℤ := u + v - 2*u*v

theorem iBBitCost (u v : ℤ)
    (hu : iBBit u) (hv : iBBit v) :
    0 ≤ iBDelta u v ∧
    (iBDelta u v = 0 ↔ u = v) ∧
    (u ≠ v → iBDelta u v = 1) := by
  rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl <;>
    norm_num [iBDelta]

/-!
The disjunction in the bit predicate permits direct substitution in the product. Each of the four resulting goals has only numerical constants. The theorem exports the zero test and the exact cost of a mismatch separately, so later proofs can use either conclusion without expanding the polynomial again.
-/

/-!
## 8.2 Accounting for a shared one

**Theorem.** On a finite set $`S`, write $`N(x)=\sum_{j\in S}x_j` and $`D(x,z)=\sum_{j\in S}\delta(x_j,z_j)`. For arbitrary integer arrays $`x,z` one has

$$`D(x,z)=N(x)+N(z)-2\sum_j x_jz_j.`

For binary arrays the final sum counts coordinates where both switches are on. This identity isolates a term divisible by two, which controls the parity of the distance.

**Proof.** Expand every local cost in its defining form. Sum the first two terms separately to obtain the two counts. The third term contributes minus twice the overlap sum after the common factor is pulled out. In the binary interpretation a shared one contributes two units to the counts and deserves zero cost, accounting for precisely this correction. A shared zero contributes nothing at any stage. Agreement about zeros therefore needs no separate count, even if those coordinates are the vast majority of the set.
-/

def iBCount (S : Finset ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ j ∈ S, x j

def iBBin (S : Finset ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ j ∈ S, iBBit (x j)

def iBDist (S : Finset ℕ) (x z : ℕ → ℤ) : ℤ :=
  ∑ j ∈ S, iBDelta (x j) (z j)

theorem iBOverlap (S : Finset ℕ) (x z : ℕ → ℤ) :
    iBDist S x z =
      iBCount S x + iBCount S z - 2*iBLoad S x z := by
  unfold iBDist iBDelta iBCount iBLoad
  simp only [Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-!
A count is an integer sum even when the entries are signed. The overlap reuses the finite pairing defined for resource rows. Rewriting multiplication inside the sum aligns the two associations of the triple product. No binary hypothesis appears in this algebraic identity, which separates expansion from its later interpretation.
-/

/-!
## 8.3 Excluding every odd corner

**Theorem.** Let $`x,z` be binary on $`S`, with $`N(x)=2k` and $`N(z)=2l+1` for integers $`k,l`. Then $`D(x,z)\ge1`. In particular the inequality attached to the odd reference $`z` is valid at every even binary vector. The bound concerns the full distance, so several coordinates may share its cost in a fractional mixture.

**Proof.** Each disagreement cost is nonnegative by the bit comparison. Summing gives $`D(x,z)\ge0`. The overlap formula expresses this distance as $`2(k+l-\sum_j x_jz_j)+1`. It is therefore odd. Zero is impossible, and the least nonnegative odd integer is one. Holding $`z` fixed makes the distance an affine function of $`x`. The bound consequently survives averaging over feasible vectors. This explains why an excluded corner cuts away a whole neighborhood in the relaxation even though the derivation used only the parity of integer counts.
-/

theorem iBOddCorner (S : Finset ℕ) (x z : ℕ → ℤ)
    (k l : ℤ) (hx : iBBin S x) (hz : iBBin S z)
    (he : iBCount S x = 2*k)
    (ho : iBCount S z = 2*l + 1) :
    1 ≤ iBDist S x z := by
  have h : 0 ≤ iBDist S x z := by
    apply Finset.sum_nonneg
    intro j hj
    exact (iBBitCost _ _ (hx j hj) (hz j hj)).1
  have hform := iBOverlap S x z
  omega

/-!
The product sum appears as an opaque integer to the arithmetic tactic. Its precise magnitude never enters the last step. This permits the same reasoning at any dimension, including arrays with many shared ones. In the empty case the odd reference hypothesis itself is inconsistent, as the finite count would be zero.
-/

/-!
## 8.4 Writing the signed inequality

**Theorem.** Fix an odd binary vector $`z` on $`S` with $`N(z)=2l+1`. Every binary $`x` with $`N(x)=2k`, where $`k,l` are integers, satisfies the signed row

$$`\sum_{j\in S}(2z_j-1)x_j\le N(z)-1.`

Thus if $`F` is the set of positions with $`z_j=1`, the row assigns $`+1` to $`F` and $`-1` to its complement. Its budget is $`|F|-1`.

**Proof.** Coordinate by coordinate, $`(2z_j-1)x_j=z_j-\delta(x_j,z_j)`. Sum these identities to express the signed evaluation as $`N(z)-D(x,z)`. The previous lower bound on distance gives the claim. For example, in five coordinates with reference ones at positions one, three and five, the inequality reads $`x_1-x_2+x_3-x_4+x_5\le2`. Switching on either of the two outside positions can compensate for selecting every position of the forbidden set. A plain cardinality restriction on $`F` would miss this compensation.
-/

theorem iBForbidden (S : Finset ℕ) (x z : ℕ → ℤ)
    (k l : ℤ) (hx : iBBin S x) (hz : iBBin S z)
    (he : iBCount S x = 2*k)
    (ho : iBCount S z = 2*l + 1) :
    iBLoad S (fun j => 2*z j - 1) x ≤
      iBCount S z - 1 := by
  have h := iBOddCorner S x z k l hx hz he ho
  have e : iBLoad S (fun j => 2*z j - 1) x =
      iBCount S z - iBDist S x z := by
    unfold iBLoad iBCount iBDist
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold iBDelta
    ring
  omega

/-!
The coefficient array is computed from the reference alone. The equality used by the proof is a polynomial identity and hence does not consume any conditions on the bits. The only appeal to parity enters through the earlier lower bound. This makes the signed form and the distance form interchangeable in calculations.
-/

/-!
## 8.5 Completeness on binary points

**Theorem.** Suppose $`x` is binary on $`S` and $`D(x,z)\ge1` for every binary $`z` on $`S` having an odd count. Then there exists an integer $`k` with $`N(x)=2k`. Together with the earlier validity result, this characterizes the surviving binary vectors. The conclusion places no restriction on array entries outside $`S`.

**Proof.** An integer count is either even or odd. In the odd case take $`z=x`. This is an admissible reference for the hypothesis, so $`D(x,x)\ge1`. But each coordinate agrees with itself and hence each cost is zero. The sum is zero, a contradiction. The remaining case furnishes the required integer. The choice of a reference equal to the tested point depends on its coordinates being binary. Consequently this argument cannot establish that every surviving fractional point admits a convex decomposition into even corners. That is a different geometric assertion.
-/

theorem iBParityBack (S : Finset ℕ) (x : ℕ → ℤ)
    (hx : iBBin S x)
    (h : ∀ z : ℕ → ℤ, iBBin S z → ∀ l : ℤ,
      iBCount S z = 2*l + 1 → 1 ≤ iBDist S x z) :
    ∃ k : ℤ, iBCount S x = 2*k := by
  have e : iBDist S x x = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact (iBBitCost _ _ (hx j hj)
      (hx j hj)).2.1.mpr rfl
  by_contra hn
  have ho : iBCount S x =
      2*(iBCount S x / 2) + 1 := by
    by_contra hne
    apply hn
    exact ⟨iBCount S x / 2, by omega⟩
  have hh := h x hx _ ho
  omega

/-!
The proof uses the integer quotient by two to exhibit either a witness or the odd representation. Both alternatives follow from the possible remainders. The universal assumption is needed at only one reference in the contradiction. Its quantifier over arrays allows precisely the substitution that a fixed finite sample of forbidden corners might miss.
-/

/-!
## 8.6 Neighbors lie on the boundary

**Theorem.** Let binary arrays $`x,z` on $`S` differ at a designated coordinate $`a\in S` and agree at every other member. If $`N(z)=2l+1` with $`l` integral, then $`x` has even count and $`D(x,z)=1`. Thus every cube neighbor of a forbidden corner supplies a feasible point tight for its distance inequality.

**Proof.** At $`a` the local cost is one. Every other summand vanishes by agreement, so the total cost is one. Substitute this distance and the given odd count into the overlap identity. Rearrangement gives $`N(x)=2(\sum_j x_jz_j-l)`, exhibiting an integer half count. In geometric terms, each of the coordinate edges leaving the forbidden corner ends on the bounding hyperplane. The conclusion gives actual points on the boundary. Additional affine independence information would be needed to deduce a facet claim relative to a specified polytope.
-/

theorem iBNeighbor (S : Finset ℕ) (x z : ℕ → ℤ)
    (a : ℕ) (l : ℤ) (ha : a ∈ S)
    (hx : iBBin S x) (hz : iBBin S z)
    (ho : iBCount S z = 2*l + 1)
    (hne : x a ≠ z a)
    (he : ∀ j ∈ S, j ≠ a → x j = z j) :
    iBDist S x z = 1 ∧
    ∃ k : ℤ, iBCount S x = 2*k := by
  have hd : iBDist S x z = 1 := by
    unfold iBDist
    rw [Finset.sum_eq_single_of_mem a ha]
    · exact (iBBitCost _ _ (hx a ha)
        (hz a ha)).2.2 hne
    · intro j hj hja
      exact (iBBitCost _ _ (hx j hj)
        (hz j hj)).2.1.mpr (he j hj hja)
  have h := iBOverlap S x z
  exact ⟨hd, iBLoad S x z - l, by omega⟩

/-!
The singleton reduction retains the summand at the distinguished index and requests a proof of vanishing everywhere else. Equality on the rest of the finite set is enough. The final witness for the half count uses the overlap itself, avoiding separate formulas for switching a one off and switching a zero on.
-/

/-!
## 8.7 Decomposing the three-switch relaxation

**Exercise.** Let $`a,b,c` be real numbers satisfying $`a\le b+c`, $`b\le a+c`, $`c\le a+b` and $`a+b+c\le2`. These are the four forbidden rows for three switches of even parity. Express $`(a,b,c)` as a convex combination of $`000,110,101,011` without assuming any further box bounds.

**Solution.** Denote the four weights in the displayed vertex order by $`p,q,r,s`. Matching the coordinates requires $`q+r=a`, $`q+s=b` and $`r+s=c`. Add the first two equations and subtract the third to obtain $`2q=a+b-c`. The corresponding eliminations give $`2r=a+c-b` and $`2s=b+c-a`. All three are nonnegative by the first three inequalities. Their sum is $`(a+b+c)/2`, leaving $`p=1-(a+b+c)/2\ge0`. These weights sum to one and satisfy the coordinate equations by substitution. This gives the promised real decomposition and also explains how each row controls the weight of a different feasible corner.
-/

theorem iBTetra (a b c : ℝ)
    (ha : a ≤ b+c) (hb : b ≤ a+c) (hc : c ≤ a+b)
    (ht : a+b+c ≤ 2) :
    ∃ p q r s : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      0 ≤ s ∧ p+q+r+s = 1 ∧
      q+r = a ∧ q+s = b ∧ r+s = c := by
  refine ⟨1-(a+b+c)/2, (a+b-c)/2,
    (a+c-b)/2, (b+c-a)/2, ?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by ring, by ring, by ring, by ring⟩

/-!
Each weight is given explicitly and checked against the original real inequalities. The final four identities are purely algebraic. The coordinate equations omit the coefficient of the zero vertex, while normalization forces its value. The result certifies a convex representation at boundary points as well, where one or more of the weights vanish.
-/

/-!
# 9. Covers and the geometry of minimality

A manifest lists several indivisible items, each individually admissible. Taken together they exceed the load limit. The weights determine that incompatibility, yet the resulting inequality counts items with equal coefficients. For a cover $`C` it reads $`\sum_{j\in C}x_j\le |C|-1`. Which information has survived the loss of the weights? A useful answer comes from testing what happens when just one item is omitted. If every such omission is feasible, the resulting points impose strong restrictions on any hyperplane passing through them. Balas and Zemel investigate the relationship between these sets and supporting inequalities in [Facets of the Knapsack Polytope From Minimal Covers](https://epubs.siam.org/doi/10.1137/0134010). We study first the coordinates belonging to the cover itself. Extending a supporting inequality to the remaining coordinates raises a new question about its outside coefficients, the subject of the next chapter.
-/

/-!
## Plate Removing one item at a time

The top bar contains the full set of three items. The three bars below remove a different item each time. Read the total weight at the right of each bar and compare it with the vertical capacity marker.

Minimality is tested by deletion. It describes how the overloaded set behaves under inclusion. There is no ranking of all possible covers by cardinality in this test. In the final problem the size of this cover determines a count constraint even though the underlying weight coefficients are unequal.
-/

/-!
## 9.1 Restricting a resource to a subset

**Theorem.** Let $`C\subseteq S` be finite sets of items, let $`a_j` be nonnegative integer weights on $`S` and let $`x` be binary on $`S`. Write $`L(C,x)=\sum_{j\in C}a_jx_j`. Then $`L(C,x)\le L(S,x)`. Consequently a capacity limit on the full manifest also applies to the contribution of any proposed cover, including a set chosen after examining the manifest.

**Proof.** The full sum contains every term of the restricted one with identical coefficient. Each additional term is a product of a nonnegative weight and a bit, hence is nonnegative. Adding those extra contributions preserves the comparison. The empty subset contributes zero, and items with zero weight may be added without changing the total. If an outside item had weight $`-3`, its inclusion could offset three units of excess inside $`C`. The sign convention therefore matters when a local incompatibility is inferred from a global row.
-/

theorem iBRestrict (C S : Finset ℕ) (a x : ℕ → ℤ)
    (h : C ⊆ S) (ha : ∀ j ∈ S, 0 ≤ a j)
    (hx : iBBin S x) :
    iBLoad C a x ≤ iBLoad S a x := by
  unfold iBLoad
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro j hj _
  have hb := hx j hj
  unfold iBBit at hb
  exact mul_nonneg (ha j hj) (by omega)

/-!
The subset comparison requests a lower bound only for terms in the difference of the sets. We supply the stronger physical condition that all item weights are nonnegative. Unfolding the bit predicate gives the two alternatives needed to bound the activity from below. The load itself remains a signed integer expression.
-/

/-!
## 9.2 Counting what cannot all fit

**Theorem.** Suppose $`x` is binary on a finite set $`C`, its load there is at most $`B`, and $`\sum_{j\in C}a_j>B` for integer weights and capacity. Then

$$`N_C(x)=\sum_{j\in C}x_j\le |C|-1.`

This is the cover inequality. The local load assumption follows from a full capacity row under the preceding restriction hypotheses. Once it is available, signs of the individual weights play no further role.

**Proof.** If all coordinates on $`C` were one, the load would equal the full weight of $`C` and exceed capacity. Hence some coordinate differs from one. Every bit is at most one, and the exceptional bit is strictly smaller. Sum these comparisons against the constant one vector to obtain $`N_C(x)<|C|`. Since both quantities are integers, a strict gap costs at least one whole item. This last step explains the budget on the new row.
-/

theorem iBCover (C : Finset ℕ) (a x : ℕ → ℤ)
    (B : ℤ) (hx : iBBin C x)
    (hl : iBLoad C a x ≤ B)
    (hc : B < iBCount C a) :
    iBCount C x ≤ (C.card : ℤ) - 1 := by
  have ho : ∃ j ∈ C, x j ≠ 1 := by
    by_contra! hall
    have he : iBLoad C a x = iBCount C a := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hall j hj, mul_one]
    omega
  obtain ⟨j, hj, hne⟩ := ho
  have hu : ∀ i ∈ C, x i ≤ 1 := by
    intro i hi
    rcases hx i hi with h | h <;> omega
  have h : iBCount C x < ∑ _i ∈ C, (1 : ℤ) := by
    apply Finset.sum_lt_sum hu
    exact ⟨j, hj, lt_of_le_of_ne (hu j hj) hne⟩
  simp only [Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  omega

/-!
The contradiction produces the index at which the comparison is strict. Passing that witness to the strict sum lemma is sufficient even if many other items are absent. The conversion of the constant sum into an integer cardinality occurs at the end, so all earlier comparisons involve only the item entries.
-/

/-!
## 9.3 Why a redundant item weakens a cover

**Theorem.** Let $`C,T` be disjoint finite sets. Suppose an integer array $`x` satisfies $`N_C(x)\le |C|-1` and every coordinate on $`T` is at most one. Then

$$`N_{C\cup T}(x)\le |C\cup T|-1.`

Thus enlarging an already overweight set by nonnegative items gives a cover row implied by the smaller row and the ordinary upper bounds. This is one reason to examine covers minimal under inclusion.

**Proof.** Sum $`x_j\le1` over $`T` to get $`N_T(x)\le|T|`. Disjointness permits addition of the two counts with no double counting, and the same additivity holds for cardinalities. Adding the given inequality on $`C` leaves a deficit of at least one on the union. Fractional activities satisfy the same algebra whenever the smaller inequality and the upper bounds hold. In particular the calculation uses only upper bounds on the extra coordinates, so no decision about selecting them is needed.
-/

theorem iBAddItems (C T : Finset ℕ) (x : ℕ → ℤ)
    (hd : Disjoint C T)
    (hc : iBCount C x ≤ (C.card : ℤ) - 1)
    (ht : ∀ j ∈ T, x j ≤ 1) :
    iBCount (C ∪ T) x ≤
      ((C ∪ T).card : ℤ) - 1 := by
  have h : iBCount T x ≤ ∑ _i ∈ T, (1 : ℤ) :=
    Finset.sum_le_sum ht
  simp only [Finset.sum_const, nsmul_eq_mul,
    mul_one] at h
  unfold iBCount at *
  rw [Finset.sum_union hd,
    Finset.card_union_of_disjoint hd, Nat.cast_add]
  omega

/-!
Both additivity lemmas consume the same disjointness proof. The cast moves the natural cardinality sum into the integer arithmetic of the row. The verified version uses integer arrays, while the elementary summation argument extends unchanged to real arrays. No weight data enter because the implication compares the two count rows directly.
-/

/-!
## 9.4 Evaluating a single omission

**Theorem.** For $`r\in C` let $`e^{(r)}` be one on $`C` except at $`r`, where it is zero. For any integer coefficient vector $`a` on $`C`,

$$`L(C,e^{(r)})=\sum_{j\in C}a_j-a_r.`

In particular, using the constant coefficient one gives the exact count $`|C|-1`. The same vector can therefore test both original capacity and equality on a candidate supporting hyperplane.

**Proof.** Subtract the contribution of $`e^{(r)}` from the full sum, coordinate by coordinate. At every position different from $`r` this difference is $`a_j-a_j=0`. At $`r` it is $`a_r-0=a_r`. Since $`r` belongs to the finite set, summation leaves exactly $`a_r`. Rearrange to obtain the formula. The evaluation is restricted to $`C`. A full manifest using this pattern and no outside items would assign zero to all outside coordinates, which do not appear in this calculation.
-/

def iBOmit (r j : ℕ) : ℤ :=
  if j = r then 0 else 1

theorem iBOmission (C : Finset ℕ) (a : ℕ → ℤ)
    (r : ℕ) (hr : r ∈ C) :
    iBLoad C a (iBOmit r) = iBCount C a - a r := by
  have e : iBCount C a -
      iBLoad C a (iBOmit r) = a r := by
    unfold iBCount iBLoad
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single_of_mem r hr]
    · simp [iBOmit]
    · intro j _ hj
      simp [iBOmit, hj]
  omega

/-!
The omission function has a value at every natural index. Its behavior outside the finite set is immaterial to this result. In particular applying it to a larger sum would select all additional items. Keeping the set explicit is essential when reusing the identity for a cover inside a larger model.
-/

/-!
## 9.5 The excess test for minimality

**Theorem.** Let $`W=\sum_{j\in C}a_j>B` for nonnegative integer weights and integer capacity $`B`. The cover $`C` is minimal precisely when every $`a_j` on $`C` is at least the excess $`W-B`. In the formal equivalence, minimality is expressed by feasibility after every single deletion, with the overweight condition understood separately.

**Proof.** Omitting $`j` gives load $`W-a_j`, so that deletion is feasible exactly when $`W-a_j\le B`, equivalently $`W-B\le a_j`. Requiring this comparison for each item gives the stated test. Every proper subset omits some $`j` and lies inside the corresponding single deletion. Nonnegative weights make its full load no larger, proving that single deletions suffice for inclusion minimality. Conversely every single deletion is itself a proper subset. Since the excess is positive, this test excludes every zero weight from a minimal cover. Large excess requires each item to be correspondingly heavy.
-/

theorem iBDeletionTest (C : Finset ℕ)
    (a : ℕ → ℤ) (B : ℤ) :
    (∀ r ∈ C, iBLoad C a (iBOmit r) ≤ B) ↔
    (∀ r ∈ C, iBCount C a - B ≤ a r) := by
  constructor
  · intro h r hr
    have hh := h r hr
    rw [iBOmission C a r hr] at hh
    omega
  · intro h r hr
    rw [iBOmission C a r hr]
    have hh := h r hr
    omega

/-!
The equivalence concerns just the single deletions, so the algebra holds for arbitrary integer weights and budgets. To use it as a test for minimal covers one separately supplies the strict excess and the monotonicity of loads under deletion. This distinction prevents applying a physical monotonicity argument to a signed resource row.
-/

/-!
## 9.6 What the tight points determine

**Theorem.** Suppose $`C` is a minimal cover. On its own coordinates, every omission is feasible and tight for the cover inequality. Any integer row $`c^\top x=b` passing through every omission must have equal coefficients on $`C`. More precisely, each $`c_r` equals $`\sum_{j\in C}c_j-b`. The coefficient conclusion uses only the stated equalities at omissions.

**Proof.** Minimality supplies feasibility after deletion. Each omitted vector has exactly $`|C|-1` ones, giving tightness. For a fixed $`r` the equation at that vector reads $`\sum_j c_j-c_r=b` by the omission formula. Rearranging gives the same value for every $`r`. Thus the normal on the cover is determined up to a common scale. If the original model also includes outside variables fixed to zero at these witnesses, their coefficients disappear from all the equations. This is precisely the missing information that lifting must supply.
-/

theorem iBNormal (C : Finset ℕ) (c : ℕ → ℤ)
    (b : ℤ)
    (ht : ∀ r ∈ C, iBLoad C c (iBOmit r) = b) :
    ∀ r ∈ C, c r = iBCount C c - b := by
  intro r hr
  have e := ht r hr
  rw [iBOmission C c r hr] at e
  omega

/-!
No affine dimension assumption is hidden in the conclusion. The equalities alone constrain the normal, including the degenerate possibility of a zero normal. A facet assertion would require an ambient dimension and a proper supporting face. The verified statement instead exposes the coefficient restriction shared by all integer rows through these points.
-/

/-!
## 9.7 Testing a three-item cover

**Exercise.** Consider items of weights $`4,5,6` and capacity $`11`. Check the minimal cover test, derive the count row for every feasible binary triple, and exhibit a point in the real unit cube satisfying capacity that it cuts away. Choose the fractional point with all three activities equal.

**Solution.** The full weight is fifteen, with excess four. Each weight is at least four, so removing any item restores feasibility. The three remaining loads are eleven, ten and nine. The bound is $`x+y+z\le2`, and the three single omissions attain it. For equal activities $`t` the capacity row becomes $`15t\le11`. Take $`t=11/15`, which lies strictly between zero and one. Its count is $`33/15=11/5`, giving a violation of one fifth at exact capacity. The excess test and the fractional calculation answer separate questions. The first certifies the deletion witnesses and the second measures an improvement over the continuous resource row.
-/

theorem iBManifest :
    (4+5+6 : ℤ) > 11 ∧
    (5+6 : ℤ) ≤ 11 ∧ (4+6 : ℤ) ≤ 11 ∧
    (4+5 : ℤ) ≤ 11 ∧
    (∀ x y z : ℤ, iBBit x → iBBit y → iBBit z →
      4*x + 5*y + 6*z ≤ 11 → x+y+z ≤ 2) ∧
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ 15*t = 11 ∧
      3*t - 2 = 1/5) := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ⟨11/15, by norm_num⟩⟩
  intro x y z hx hy hz h
  unfold iBBit at hx hy hz
  omega

/-!
The concrete instance contains only three coordinates, so direct integer arithmetic can discharge the implication using the bit alternatives. The real witness is quantified independently and includes its exact violation. This structure keeps the unit cube check visible, since an equal-activity point outside the box would give no information about the relaxation.
-/

/-!
# 10. Lifting a cover to an outside item

A row on the face $`y=0` says nothing directly about the price of selecting the new item $`y`. Return to the three items of weights four, five and six at capacity eleven. An outside item of weight nine leaves only two units free. It displaces every old item, so the count row can charge it two units even though each original item pays one. The relevant quantity is the largest old count compatible with $`y=1`. Hojny and Roy examine the importance of repeated weights in [Computational Aspects of Lifted Cover Inequalities for Knapsacks with Few Different Weights](https://arxiv.org/abs/2412.14919). We work with explicit bounds on individual weights and separate two useful situations. A lower bound on selected weights limits the remaining count. An upper bound on omitted weights forces a minimum number of omissions. Either kind of information can justify an outside coefficient.
-/

/-!
## Plate How much room remains?

The upper scale shows a manifest with the new item present. The lower scale shows the smallest old item at the same magnification. Its length exceeds the unfilled part of the upper scale.

This is the observation to make before choosing a lifting coefficient. Ask how many old items could still be included in the slice with the new one present. Compare that number with the original count allowance. The exercise also tests what the resulting inequality does to a fractional manifest on which the ordinary unit coefficient has little effect.
-/

/-!
## 10.1 The largest valid coefficient

**Theorem.** Let $`P(n,y)` describe feasible pairs of an integer score $`n` and a binary switch $`y`. Assume $`n\le k` whenever $`P(n,0)` holds, and $`n\le m` whenever $`P(n,1)` holds. Suppose also $`P(m,1)` holds. For an integer price $`\alpha`, the inequality

$$`n+\alpha y\le k`

is valid for all such pairs exactly when $`\alpha\le k-m`.

**Proof.** For necessity insert the feasible pair $`(m,1)`. Its score leaves room for at most $`k-m` additional units. For sufficiency, the original score bound settles the case $`y=0`. If $`y=1`, the score contributes at most $`m`, and adding at most $`k-m` gives the desired bound. The attainment assumption is needed only for necessity. If the one branch were empty, any coefficient would work there. Even for a nonempty branch, an unattained upper bound on scores could underestimate the largest valid price.
-/

theorem iBLiftPrice (P : ℤ → ℤ → Prop)
    (k m a : ℤ)
    (h0 : ∀ n, P n 0 → n ≤ k)
    (h1 : ∀ n, P n 1 → n ≤ m)
    (hm : P m 1) :
    (∀ n y, iBBit y → P n y → n + a*y ≤ k) ↔
    a ≤ k-m := by
  constructor
  · intro h
    have ht := h m 1 (Or.inr rfl) hm
    rw [mul_one] at ht
    omega
  · intro h n y hy hp
    rcases hy with rfl | rfl
    · rw [mul_zero, add_zero]
      exact h0 n hp
    · rw [mul_one]
      have ht := h1 n hp
      omega

/-!
The predicate can encode the existence of an entire feasible manifest realizing the indicated score and switch. This avoids assuming that all intermediate scores are attainable. Quantifying over a binary switch in the final validity statement also makes clear that values of the predicate at other switch levels have no effect.
-/

/-!
## 10.2 Comparing two outside weights

**Theorem.** Fix an old score $`n`, an old load $`L`, and a binary outside activity $`y`. Let $`w\le v` be two integer outside weights. If $`n+\alpha y\le k` follows from $`L+wy\le B`, then it also follows from $`L+vy\le B` for the same score and old load. This implication holds for every integer coefficient $`\alpha`.

**Proof.** A bit is nonnegative, hence $`wy\le vy`. Add the old load to see that the capacity assumption for $`v` implies the capacity assumption for $`w`. The given implication now applies verbatim. The comparison is pointwise in the old manifest. If one price works uniformly across all old manifests for the lighter item, the same price therefore works uniformly for the heavier item. Other constraints on the two items must also respect this replacement if one uses them to justify the initial price.
-/

theorem iBHeavier (n L w v y a k B : ℤ)
    (hy : iBBit y) (hw : w ≤ v)
    (h : L + w*y ≤ B → n + a*y ≤ k)
    (hv : L + v*y ≤ B) :
    n + a*y ≤ k := by
  have hn : 0 ≤ y := by
    unfold iBBit at hy
    omega
  apply h
  have hm := mul_le_mul_of_nonneg_right hw hn
  omega

/-!
The implication in the hypothesis retains the old score and old load as parameters. The comparison changes one weight without changing either of those quantities. This matters if two candidate items carry different side conditions. A side condition used by the original implication would have to be supplied for the replacement as well.
-/

/-!
## 10.3 Bounding a residual count by weight

**Theorem.** Suppose binary activities $`x` on $`C` have integer weights $`a_j\ge d` with $`d` a positive integer. Let $`R` be the available residual capacity and $`m` an integer. If $`L(C,x)\le R<d(m+1)`, then $`N_C(x)\le m`. No ordering or equality assumption on the individual weights is required.

**Proof.** Each selected item uses at least $`d` units, and unselected items contribute zero to both the load and the count. More explicitly, $`dx_j\le a_jx_j` at every coordinate. Sum and factor to get $`dN_C(x)\le L(C,x)\le R`. Since $`R` is strictly below the cost of $`m+1` items at the minimum price, the lattice comparison gives the claim. When a manifest of exactly $`m` items fits in $`R`, this simple lower weight estimate also certifies the exact residual maximum. Otherwise the estimate can leave room for a stronger lifted price.
-/

theorem iBResidual (C : Finset ℕ) (a x : ℕ → ℤ)
    (d R m : ℤ) (hd : 0 < d)
    (ha : ∀ j ∈ C, d ≤ a j)
    (hx : iBBin C x)
    (hl : iBLoad C a x ≤ R)
    (hr : R < d*(m+1)) :
    iBCount C x ≤ m := by
  apply iBRound d _ R m hd _ hr
  apply le_trans _ hl
  unfold iBCount iBLoad
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hb := hx j hj
  unfold iBBit at hb
  exact mul_le_mul_of_nonneg_right (ha j hj) (by omega)

/-!
Here the scalar rounding lemma is reused with a count as its lattice coordinate. Integer arithmetic enters only after the load comparison. The common lower bound may be any positive integer satisfying the coordinate tests, so the statement remains useful when only a certified lower estimate on the minimum weight is available.
-/

/-!
## 10.4 Pricing an item from its residual budget

**Theorem.** Let $`C` be an integer cover of capacity $`B`, with weights $`a_j\ge d>0`. Let $`x` on $`C` and an outside variable $`y` be binary, and suppose $`L(C,x)+wy\le B`. Put $`k=|C|-1`. If the integer residual estimate satisfies $`B-w<d(m+1)`, then

$$`N_C(x)+(k-m)y\le k.`

In particular, any choice with $`m<k` assigns a positive coefficient to the outside variable.

**Proof.** When the outside item is absent, the load on $`C` alone is at most $`B`. Its total available weight exceeds $`B`, so the ordinary cover inequality applies. When the outside item is present, the old load is bounded by $`B-w`. Apply the residual count estimate to get $`N_C(x)\le m`. Adding $`k-m` to this comparison proves the new row. This proves validity without requiring that an old manifest of size $`m` actually fits beside the new item.
-/

theorem iBResidualLift (C : Finset ℕ)
    (a x : ℕ → ℤ) (d B w m y : ℤ)
    (hd : 0 < d) (ha : ∀ j ∈ C, d ≤ a j)
    (hx : iBBin C x) (hy : iBBit y)
    (hc : B < iBCount C a)
    (hl : iBLoad C a x + w*y ≤ B)
    (hr : B-w < d*(m+1)) :
    iBCount C x + ((C.card : ℤ)-1-m)*y ≤
      (C.card : ℤ)-1 := by
  rcases hy with rfl | rfl
  · rw [mul_zero, add_zero] at hl ⊢
    exact iBCover C a x B hx hl hc
  · rw [mul_one] at hl ⊢
    have h := iBResidual C a x d (B-w) m hd ha hx
      (by omega) hr
    omega

/-!
Splitting on the switch before manipulating products removes both symbolic occurrences of that switch. In the zero branch this recovers the base cover theorem exactly. The other branch uses only the residual comparison. This separation makes the possible loss from a loose estimate visible in the parameter controlling the lifted coefficient.
-/

/-!
## 10.5 Weighing the omitted items

**Theorem.** Let $`x` be binary on $`C`, and suppose every integer weight satisfies $`a_j\le w`. Write $`W=\sum_{j\in C}a_j`. The weight saved by omitting items obeys

$$`W-L(C,x)\le w\bigl(|C|-N_C(x)\bigr).`

The right side estimates the greatest possible saving from the number of omissions. This estimate is useful when the outside item is at least as heavy as any single item in the cover.

**Proof.** Write the saving on item $`j` as $`a_j(1-x_j)`. Since $`1-x_j` is nonnegative, this is at most $`w(1-x_j)`. Add the comparisons over the entire set. On the left we recover full weight minus actual load. On the right the common factor $`w` multiplies the sum of the unselected indicators. That sum is exactly the cardinality less the selected count. No positive lower bound on an item weight has entered the estimate.
-/

theorem iBSaving (C : Finset ℕ) (a x : ℕ → ℤ)
    (w : ℤ) (ha : ∀ j ∈ C, a j ≤ w)
    (hx : iBBin C x) :
    iBCount C a - iBLoad C a x ≤
      w*((C.card : ℤ) - iBCount C x) := by
  have he : (C.card : ℤ) = ∑ _j ∈ C, (1 : ℤ) := by
    simp
  unfold iBCount iBLoad
  rw [he, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hb := hx j hj
  unfold iBBit at hb
  calc
    _ = a j * (1-x j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (ha j hj) (by omega)

/-!
Expressing the cardinality as a sum of ones allows the two deficits to share an index set. The proof then compares one summand at a time. The order condition on $`1-x_j` is the critical one here. A coordinate larger than one could reverse this estimate even if all weights were positive.
-/

/-!
## 10.6 An item heavier than every cover member

**Theorem.** Let $`C` have total integer weight $`W>B`. Assume $`x` on $`C` and the outside activity $`y` are binary. Suppose $`w>0` is an integer with $`a_j\le w` for all $`j\in C`. Then $`L(C,x)+wy\le B` implies

$$`N_C(x)+y\le |C|-1.`

This assigns the outside item a unit coefficient even if some cover members are very light.

**Proof.** The capacity row forces a saving of at least $`W-B+wy` among the old items. Since $`W>B`, this saving is strictly larger than $`wy`. On the other hand the omission estimate bounds the saving by $`w(|C|-N_C(x))`. Positivity of $`w` gives $`|C|-N_C(x)>y`. Both sides are integral, so the number of omissions exceeds the outside activity by at least one. Rearrange to get the claim. In particular selecting the new item forces at least two old items to be absent.
-/

theorem iBUnitLift (C : Finset ℕ) (a x : ℕ → ℤ)
    (B w y : ℤ) (hw : 0 < w)
    (ha : ∀ j ∈ C, a j ≤ w)
    (hx : iBBin C x)
    (hc : B < iBCount C a)
    (hl : iBLoad C a x + w*y ≤ B) :
    iBCount C x + y ≤ (C.card : ℤ)-1 := by
  have h := iBSaving C a x w ha hx
  by_contra hn
  have he : (C.card : ℤ) - iBCount C x ≤ y := by
    omega
  have ht := mul_le_mul_of_nonneg_left he hw.le
  omega

/-!
The argument proves a slightly stronger assertion than the binary interpretation requires. The outside coordinate may be any integer because only its integrality and the resource comparison matter. A fractional outside activity would invalidate the final unit gap. The contradiction uses multiplication by a positive weight, avoiding division of a signed expression.
-/

/-!
## 10.7 A coefficient of two is necessary for sharpness

**Exercise.** At capacity eleven let the old weights be four, five and six. Add a binary item of weight nine with activity $`y`. Determine the largest integer $`p` such that $`x_1+x_2+x_3+py\le2` holds for every feasible binary manifest. Find a fractional point satisfying the resource row and the unit lift that violates the strongest row.

**Solution.** With $`y=0` the ordinary cover gives the bound two. With $`y=1` there are two units of capacity left, too little for any old item. The price two therefore works, and selecting the new item alone forces $`p\le2`. To see the fractional improvement take $`x_1=1`, $`x_2=x_3=0` and $`y=2/3`. The load is ten. The unit lift evaluates to $`5/3`, below two, whereas the sharp row evaluates to $`7/3`. In this example a lower bound on individual old weights yields a strictly stronger result than comparison with their maximum.
-/

theorem iBNine :
    (∀ p : ℤ,
      (∀ a b c y : ℤ, iBBit a → iBBit b →
        iBBit c → iBBit y →
        4*a + 5*b + 6*c + 9*y ≤ 11 →
        a+b+c+p*y ≤ 2) ↔ p ≤ 2) ∧
    (∃ y : ℝ, 0 < y ∧ y < 1 ∧
      4+9*y ≤ 11 ∧ 1+y ≤ 2 ∧ 2 < 1+2*y) := by
  refine ⟨?_, ⟨2/3, by norm_num⟩⟩
  intro p
  constructor
  · intro h
    have ht := h 0 0 0 1 (Or.inl rfl) (Or.inl rfl)
      (Or.inl rfl) (Or.inr rfl) (by norm_num)
    simpa using ht
  · intro hp a b c y ha hb hc hy hl
    unfold iBBit at ha hb hc
    rcases hy with rfl | rfl
    · rw [mul_zero]
      omega
    · rw [mul_one]
      omega

/-!
The universal quantifier ranges over all proposed integer prices. The two implications therefore establish the entire interval of valid prices. In the fractional witness the old coordinates are substituted directly, leaving just the new activity to quantify. This verifies that the point distinguishes the two lift strengths while respecting the capacity limit.
-/

/-!
# 11. Conflict graphs and clique inequalities

One heavily loaded container may rule out a pair of items. Another resource may rule out a different pair. If these restrictions form a triangle, no two of its items can appear together even when no single resource detects all three conflicts. A conflict graph collects the pairwise statements. Its vertices can represent activities or their complements, with an edge indicating that the two corresponding literals cannot both be true. Atamtürk, Nemhauser and Savelsbergh describe this modeling language in [Conflict graphs in solving integer programming problems](https://www.sciencedirect.com/science/article/abs/pii/S0377221799000156). We first justify one source of edges and then discard their provenance. The remaining proof needs only pairwise inequalities on a finite clique, a set in which every distinct pair is linked. We will compare the resulting simplex with the original edge relaxation and explain how overlapping cliques can bound a total score.
-/

/-!
## Plate Six edges, one decision

Each line joins an incompatible pair. A pairwise relaxation tests the two endpoint values of every edge. The left diagram gives each activity a half share. The right diagram selects one activity outright.

Compare a local test at any edge with a count across the whole graph. In the left picture the same activity participates in three edge tests, so using a single edge as a proxy for the total misses much of the situation. The exercise computes the two optimal totals explicitly.
-/

/-!
## 11.1 A conflict from a capacity row

**Theorem.** Let $`i,j` be distinct members of a finite set $`S` with nonnegative integer weights $`a`. Suppose $`x` is binary on $`S`, $`L(S,x)\le B`, and $`a_i+a_j>B`. Then $`x_i+x_j\le1`. This produces an edge between $`i` and $`j` even when each individual weight is below capacity.

**Proof.** The set containing exactly $`i,j` is a subset of $`S`, hence its contribution to the load is at most $`B`. Its full weight exceeds that capacity, so the two-item cover inequality bounds its count by one. Explicitly, if both bits were one then the pair alone would use $`a_i+a_j` units and no remaining load could offset its excess. Distinctness is significant. Repeating the same item in the sum of weights could suggest a conflict with itself even though selecting it once would fit. Using an actual set keeps each item present exactly once.
-/

theorem iBEdge (S : Finset ℕ) (a x : ℕ → ℤ)
    (i j : ℕ) (B : ℤ) (hi : i ∈ S) (hj : j ∈ S)
    (hne : i ≠ j) (ha : ∀ r ∈ S, 0 ≤ a r)
    (hx : iBBin S x) (hl : iBLoad S a x ≤ B)
    (hw : B < a i + a j) : x i + x j ≤ 1 := by
  have hs : ({i,j} : Finset ℕ) ⊆ S := by
    intro r hr
    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hi
    · exact hj
  have ht := (iBRestrict _ S a x hs ha hx).trans hl
  simp [iBLoad, hne] at ht
  rcases hx i hi with h | h <;>
    rcases hx j hj with e | e <;>
    rw [h, e] at ht ⊢ <;> simp at ht ⊢
  omega

/-!
The subset proof checks membership through the two possible elements of the pair. Once the load has been restricted, distinctness simplifies the finite sum to two terms. A case split on their activities evaluates each product exactly. This proof is independent of the size or arrangement of all the unexamined items.
-/

/-!
## 11.2 From edges to one clique row

**Theorem.** Let $`Q` be a finite set and $`x` binary on $`Q`. Suppose every distinct pair $`i,j\in Q` satisfies $`x_i+x_j\le1`. Then

$$`\sum_{j\in Q}x_j\le1.`

A feasible binary point therefore satisfies the clique inequality whenever all its edges are valid conflicts, irrespective of how those conflicts were established.

**Proof.** If no item in $`Q` is selected, all bits are zero and the conclusion follows. Otherwise take a selected item $`i`. For each different $`j` in the clique the edge inequality reads $`1+x_j\le1`. Since $`x_j` is binary, it must be zero. The only remaining summand is $`x_i=1`. This argument includes a clique of size one, for which the bit assumption supplies the upper bound and there are no pairs to check. For a fractional point the first positive activity need not equal one, so the argument cannot force all remaining activities to vanish.
-/

def iBEdges (Q : Finset ℕ) (x : ℕ → ℤ) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → x i + x j ≤ 1

theorem iBClique (Q : Finset ℕ) (x : ℕ → ℤ)
    (hx : iBBin Q x) (he : iBEdges Q x) :
    iBCount Q x ≤ 1 := by
  unfold iBCount
  by_cases h : ∃ i ∈ Q, x i = 1
  · obtain ⟨i, hi, hs⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact hs.le
    · intro j hj hne
      have hr := he j hj i hi hne
      rcases hx j hj with e | e <;> omega
  · have hz : ∀ j ∈ Q, x j = 0 := by
      intro j hj
      rcases hx j hj with e | e
      · exact e
      · exact False.elim (h ⟨j, hj, e⟩)
    rw [Finset.sum_eq_zero hz]
    norm_num

/-!
The edge predicate quantifies over ordered pairs for convenience. One application of an edge at each other vertex suffices once the selected item is known. The negative existential case supplies a direct contradiction for any proposed one. No maximization argument or assumption that the clique is maximal enters the finite sum bound.
-/

/-!
## 11.3 A clique of conditional choices

**Theorem.** Let $`Q` consist of mutually conflicting binary activities $`x_j`. Let $`z` be a binary enabling variable, and suppose $`x_j+(1-z)\le1` for each $`j\in Q`. Then $`N_Q(x)\le z`. Thus the ordinary clique row can be strengthened when the complement of an enabling variable conflicts with every clique member.

**Proof.** When $`z=1`, the desired row reduces to the clique inequality. When $`z=0`, each individual edge to the complement forces $`x_j\le0`. Binary nonnegativity forces equality at zero, and summing gives $`N_Q(x)=0`. In the language of literals the new row can also be written $`N_Q(x)+(1-z)\le1`. A continuous relaxation that imposes the ordinary clique row and each individual condition $`x_j\le z` can allow two activities of size one half at $`z=1/2`. The strengthened row excludes this simultaneous use of the same fractional permission.
-/

theorem iBEnable (Q : Finset ℕ) (x : ℕ → ℤ)
    (z : ℤ) (hx : iBBin Q x) (he : iBEdges Q x)
    (hz : iBBit z)
    (hc : ∀ j ∈ Q, x j + (1-z) ≤ 1) :
    iBCount Q x ≤ z := by
  rcases hz with rfl | rfl
  · have h : ∀ j ∈ Q, x j = 0 := by
      intro j hj
      have ht := hc j hj
      rcases hx j hj with e | e <;> omega
    unfold iBCount
    exact le_of_eq (Finset.sum_eq_zero h)
  · exact iBClique Q x hx he

/-!
The enabling variable lives outside the indexed array, so the proof needs no additional identifier or freshness check. Its complement appears only in the per-item inequalities. This formulation is especially useful when the permission variable has another role in the model and the desired aggregate row should retain its original sign.
-/

/-!
## 11.4 Valuing the best available choice

**Theorem.** Suppose $`x` is binary on a clique $`Q` satisfying all pairwise conflicts. Let $`c_j` be integer rewards bounded above by an integer $`M\ge0` for $`j\in Q`. Then $`\sum_{j\in Q}c_jx_j\le M`. The rewards themselves may be negative, and the clique may be empty.

**Proof.** Since $`x_j\ge0`, each reward contribution is bounded by $`Mx_j`. Summing and taking the common factor outside gives $`MN_Q(x)`. The clique bound says $`N_Q(x)\le1`. Multiplying this by the nonnegative ceiling $`M` yields at most $`M` as claimed. The sign assumption on the ceiling accounts for the option of selecting nothing, which earns zero. If all rewards are negative, taking the largest actual reward as a negative ceiling would incorrectly exclude this option. Equality at a positive ceiling requires a selected item attaining the ceiling, whenever such a selection is feasible.
-/

theorem iBReward (Q : Finset ℕ) (c x : ℕ → ℤ)
    (M : ℤ) (hm : 0 ≤ M) (hc : ∀ j ∈ Q, c j ≤ M)
    (hx : iBBin Q x) (he : iBEdges Q x) :
    iBLoad Q c x ≤ M := by
  calc
    _ ≤ M * iBCount Q x := by
      unfold iBLoad iBCount
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hb := hx j hj
      unfold iBBit at hb
      exact mul_le_mul_of_nonneg_right
        (hc j hj) (by omega)
    _ ≤ M := by
      have h := iBClique Q x hx he
      simpa using mul_le_mul_of_nonneg_left h hm

/-!
The proof first bounds the reward at the given selection and only then uses incompatibility. This separates numerical data from the graph hypothesis. An integer ceiling greater than all rewards still gives a valid estimate. No claim of attainability is built into the result because outside constraints can eliminate potential maximizers.
-/

/-!
## 11.5 A real simplex on one clique

**Theorem.** Let $`x_j\ge0` be real for $`j\in Q`, with $`\sum_{j\in Q}x_j\le1`. Then on these coordinates $`x` is a convex combination of the zero vector and the unit vectors indexed by $`Q`. These are exactly the possible selections for a clique considered in isolation.

**Proof.** Put weight $`x_i` on unit vector $`e_i` and assign the remaining mass $`1-\sum_i x_i` to zero. All the weights are nonnegative and sum to one by construction. At a fixed coordinate $`j`, every unit vector except $`e_j` contributes zero, leaving $`x_j`. This proves the representation including when all activities vanish. In the reverse direction the zero vector and every unit vector satisfy nonnegativity and the clique row, so their mixtures do too. Other constraints in a larger model may forbid some unit choices, which would change the relevant convex hull.
-/

theorem iBSimplex (Q : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ j ∈ Q, 0 ≤ x j)
    (hs : ∑ j ∈ Q, x j ≤ 1) :
    ∃ (p : ℝ) (w : ℕ → ℝ),
      0 ≤ p ∧ (∀ i ∈ Q, 0 ≤ w i) ∧
      p + (∑ i ∈ Q, w i) = 1 ∧
      ∀ j ∈ Q, (∑ i ∈ Q, w i *
        (if i = j then (1 : ℝ) else 0)) = x j := by
  refine ⟨1 - ∑ i ∈ Q, x i, x, sub_nonneg.mpr hs,
    hx, ?_, ?_⟩
  · ring
  · intro j hj
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · intro i _ h
      simp [h]

/-!
The last quantified equality verifies the coordinates of the proposed mixture. The coefficient of the zero vector appears only in normalization. Working over the reals avoids any denominator restriction and also covers an empty clique, where all mass belongs to zero. The formal direction constructs weights from the continuous inequalities.
-/

/-!
## 11.6 Charging a score to overlapping cliques

**Theorem.** Consider finite row and column sets $`R,S` with integer array $`A`, and a nonnegative integer vector $`x` on $`S`. Assume $`(Ax)_i\le1` for all $`i\in R`. Take nonnegative integer prices $`p_i` and integer rewards $`c_j` with $`c_j\le\sum_i p_iA_{ij}` on $`S`. Then

$$`\sum_j c_jx_j\le\sum_i p_i.`

When the rows are clique indicators, each variable can draw its reward allowance from several cliques at once.

**Proof.** Multiply the coverage comparison for each reward by its nonnegative activity and sum over the columns. The result is bounded by the total of the collected column prices evaluated at $`x`. Reverse the collection identity to express this as $`\sum_i p_i(Ax)_i`. Each row evaluation is at most one, so the total is at most the sum of the prices. Overlap creates no problem because the hypothesis compares each reward to its full combined allowance.
-/

theorem iBCharge (R S : Finset ℕ)
    (A : ℕ → ℕ → ℤ) (p c x : ℕ → ℤ)
    (hx : ∀ j ∈ S, 0 ≤ x j)
    (hp : ∀ i ∈ R, 0 ≤ p i)
    (hr : ∀ i ∈ R, iBLoad S (A i) x ≤ 1)
    (hc : ∀ j ∈ S, c j ≤ iBColumn R p A j) :
    iBLoad S c x ≤ iBCount R p := by
  calc
    _ ≤ iBLoad S (iBColumn R p A) x := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right
        (hc j hj) (hx j hj)
    _ = _ := (iBCollect R S p x A).symm
    _ ≤ iBCount R p := by
      unfold iBCount
      apply Finset.sum_le_sum
      intro i hi
      simpa using mul_le_mul_of_nonneg_left
        (hr i hi) (hp i hi)

/-!
The hypotheses take evaluated rows as input, so rows from different physical resources may be combined after establishing their individual bounds. The collected coefficient function reappears here with a one-sided test. A larger price at a nonnegative coordinate is safe because the conclusion is an upper bound on the original reward.
-/

/-!
## 11.7 Four choices at half activity

**Exercise.** Four activities are pairwise incompatible. In the continuous relaxation impose all six inequalities $`x_i+x_j\le1` and the unit box. Determine the largest possible total activity. Compare this with the largest binary total. Exhibit a point proving sharpness in each case.

**Solution.** Add the two edges on pairs $`(1,2)` and $`(3,4)` to obtain a total of at most two. Assigning one half to every activity respects all six edges at equality and attains two. For a binary point, the clique inequality restricts the total to one. Selecting the first activity alone satisfies all edges, so one is attained. This also illustrates why adding up more of the given edge rows cannot by itself prove the binary bound in the continuous model. Every nonnegative aggregate of those rows still holds at the all-halves point. A proof of the stronger row must use additional information, supplied here by integrality.
-/

def iBFour (a b c d : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
  0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
  a+b ≤ 1 ∧ a+c ≤ 1 ∧ a+d ≤ 1 ∧
  b+c ≤ 1 ∧ b+d ≤ 1 ∧ c+d ≤ 1

theorem iBFourGap :
    (∀ a b c d, iBFour a b c d → a+b+c+d ≤ 2) ∧
    iBFour (1/2) (1/2) (1/2) (1/2) ∧
    iBFour 1 0 0 0 ∧
    (∀ a b c d : ℤ, iBBit a → iBBit b →
      iBBit c → iBBit d →
      a+b ≤ 1 → a+c ≤ 1 → a+d ≤ 1 →
      b+c ≤ 1 → b+d ≤ 1 → c+d ≤ 1 →
      a+b+c+d ≤ 1) := by
  refine ⟨?_, by norm_num [iBFour],
    by norm_num [iBFour], ?_⟩
  · intro a b c d h
    unfold iBFour at h
    linarith
  · intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    unfold iBBit at ha hb hc hd
    omega

/-!
The continuous predicate includes all six edges, including the four unnecessary for the upper estimate. They still matter for feasibility of the proposed point. The integer implication states the same six edge tests with bit hypotheses in place of a real box. This separates the domains while keeping the coefficients identical.
-/

/-!
# 12. Odd cycles and a central conflict

Five tasks arranged around a ring compete only with their two neighbors. Every edge allows a half unit at both ends. Around the whole ring these halves sum to two and a half, yet an integer selection can use at most two tasks. A useful way to find the missing half is to inspect edge slacks. Their total is forced to be odd, and the smallest possible total determines when the count bound is attained. Brito and Santos discuss both cycle inequalities and their extensions to wheels in [Preprocessing and Cutting Planes with Conflict Graphs](https://arxiv.org/abs/1909.07780). We close the argument of this part by returning to lattice rounding, then lift the cycle row to a variable conflicting with the entire rim. A five-task calculation shows how much room remains even after all triangles and the rim inequality have been imposed.
-/

/-!
## Plate The hub changes the count

The rim contains five edges and the center conflicts with every vertex on it. The labels show the fractional solution in the last exercise. One shaded triangle indicates a local constraint involving the hub and two consecutive rim vertices.

Read all five triangle constraints and then the separate rim condition. A single center activity appears repeatedly, while each rim activity belongs to two consecutive triangles. Compare the total contribution charged to the center with its coefficient in the integer wheel inequality.
-/

/-!
## 12.1 Counting incidences along a walk

**Theorem.** For an integer sequence $`x_0,x_1,\ldots` and $`n\ge0` define $`P_n=\sum_{i=0}^{n-1}x_i` and $`E_n=\sum_{i=0}^{n-1}(x_i+x_{i+1})`. Then

$$`E_n=2P_n+x_n-x_0.`

The formula applies to an open walk and retains the endpoint correction. It uses neither conflicts nor integrality beyond the chosen scalar type.

**Proof.** At length zero both sums vanish and the endpoints coincide. Extending a walk of length $`n` by one edge increases $`E_n` by $`x_n+x_{n+1}` while it increases $`P_n` by $`x_n`. Thus the difference $`E_n-2P_n` changes by $`x_{n+1}-x_n`. Adding this to the previous correction $`x_n-x_0` gives exactly the new endpoint difference. Induction proves the formula. Equivalently each interior value occurs twice and each endpoint once in the edge sum. For a closed walk the endpoint correction will cancel, including when some underlying graph vertices occur more than once.
-/

def iBPath (n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x i

def iBInc (n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (x i + x (i+1))

theorem iBWalk (n : ℕ) (x : ℕ → ℤ) :
    iBInc n x = 2*iBPath n x + x n - x 0 := by
  unfold iBInc iBPath
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ih]
    ring

/-!
The prefix uses the first $`n` terms while the incidence sum refers also to position $`n`. This distinction prevents counting the closing vertex twice in the eventual objective. The two applications of the successor rule extend the different sums together. The induction hypothesis then leaves only an identity in the endpoint values.
-/

/-!
## 12.2 The total slack of a closed walk

**Theorem.** Suppose $`x_n=x_0` for an integer sequence and $`x_i+x_{i+1}\le1` at every position $`i<n`. Define the slack total

$$`D_n=\sum_{i=0}^{n-1}(1-x_i-x_{i+1}).`

Then $`D_n\ge0` and $`D_n=n-2P_n`. Thus a unit increase in the total selection decreases aggregate slack by exactly two units at fixed length.

**Proof.** Each summand is a nonnegative integer by its edge constraint. Summing the constant contributions gives $`n`, while the subtracted terms add up to $`E_n`. By the walk identity and the closing equality, $`E_n=2P_n`. Subtraction gives the formula. For binary selections a positive edge slack means that neither endpoint is selected, in which case the slack is exactly one. The formula then counts edges with both endpoints unused. For signed integer entries the equality still holds, although an individual edge could carry several units of slack.
-/

def iBSlack (n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, (1 - (x i + x (i+1)))

theorem iBClosed (n : ℕ) (x : ℕ → ℤ)
    (hc : x n = x 0)
    (he : ∀ i < n, x i + x (i+1) ≤ 1) :
    0 ≤ iBSlack n x ∧
    iBSlack n x = (n : ℤ) - 2*iBPath n x := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact sub_nonneg.mpr
      (he i (Finset.mem_range.mp hi))
  · have hw := iBWalk n x
    rw [hc] at hw
    unfold iBInc at hw
    unfold iBSlack
    rw [Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, hw]
    ring

/-!
A membership proof for the range is converted to an ordinary strict inequality when applying the edge hypothesis. The second conclusion then uses closure exactly once to cancel the endpoints. This division records that edges alone guarantee nonnegative slack, whereas the expression in terms of the count depends on closing the walk.
-/

/-!
## 12.3 Rounding the odd rim

**Theorem.** Let $`n=2k+1` with $`k` a natural number. Take an integer sequence with $`x_n=x_0` and $`x_i+x_{i+1}\le1` for $`0\le i<n`. Then $`P_n\le k`. For a simple odd cycle of binary activities, $`P_n` counts its selected vertices. On a general closed walk the count is taken with multiplicity.

**Proof.** Nonnegative slack and the closed walk identity give $`2P_n\le n`. But $`n=2k+1<2(k+1)`. Apply the scalar rounding lemma with denominator two. The resulting bound is precisely the inequality obtained by pricing each edge at one half and rounding the resulting budget down. All collected coefficients are integral because each occurrence contributes at two incident edges. For even length the same summation has an even budget, so this particular rounding produces no strict gain. On the odd rim the rounding removes one unit from the doubled budget.
-/

theorem iBOddRim (n k : ℕ) (x : ℕ → ℤ)
    (hn : n = 2*k+1)
    (hc : x n = x 0)
    (he : ∀ i < n, x i + x (i+1) ≤ 1) :
    iBPath n x ≤ (k : ℤ) := by
  obtain ⟨hp, hd⟩ := iBClosed n x hc he
  apply iBRound 2 _ (n : ℤ) (k : ℤ)
  · norm_num
  · omega
  · omega

/-!
The cycle length and half length are natural numbers, while the count and the budget comparison are integers. The arithmetic steps handle this conversion explicitly through the statement of the rounding lemma. The argument requires neither distinct graph vertices nor bit bounds, so substituting the values along a repeated walk is permitted.
-/

/-!
## 12.4 Reading the distance from equality

**Theorem.** In the same integer closed walk of odd length $`n=2k+1` with edge sums at most one, put $`r=k-P_n`. Then $`r\ge0` and

$$`D_n=1+2r.`

In particular the count attains $`k` exactly when the slack total is one. For binary activities this is equivalent to having a unique edge occurrence with both endpoints unselected.

**Proof.** The odd rim inequality gives $`r\ge0`. Substitute $`n=2k+1` in the closed slack identity and regroup the terms to obtain $`D_n=1+2(k-P_n)`. This expression equals one precisely when $`P_n=k`. At a binary selection satisfying the conflicts, each edge has either one selected endpoint or none. It contributes zero or one unit of slack respectively, giving the interpretation. If, for example, three edges are unused and all others touch a selected endpoint, the count falls short of the bound by exactly one. Two unused edges alone are impossible.
-/

theorem iBRimGap (n k : ℕ) (x : ℕ → ℤ)
    (hn : n = 2*k+1)
    (hc : x n = x 0)
    (he : ∀ i < n, x i + x (i+1) ≤ 1) :
    0 ≤ (k : ℤ) - iBPath n x ∧
    iBSlack n x = 1 + 2*((k : ℤ) - iBPath n x) ∧
    (iBPath n x = (k : ℤ) ↔ iBSlack n x = 1) := by
  have h := iBOddRim n k x hn hc he
  have hd := (iBClosed n x hc he).2
  constructor
  · omega
  constructor
  · omega
  · omega

/-!
The exact deficit identity provides more information than the inequality alone. A reported slack total can be compared with a reported count without inspecting which edges are unused. The final equivalence concerns the aggregate slack. Interpreting that total as a number of unused edges requires the extra binary assumption in the prose.
-/

/-!
## 12.5 An alternating witness at every odd length

**Theorem.** For every $`k\ge0` the binary pattern $`x_i=i\bmod2` on the positions $`0\le i<2k+1` has count $`k`. It satisfies every internal conflict and also the closing conflict between positions $`2k` and zero. Thus the odd rim bound is attained for a cycle with distinct positions and no extra restrictions.

**Proof.** Consecutive positions have opposite parity, so every internal edge sees a sum of one. Position zero and position $`2k` are both zero, giving a slack of one on the closing edge. For the count, at $`k=0` the list has just a single zero. Passing from $`k` to $`k+1` appends an odd position of value one followed by an even position of value zero. This raises the count by exactly one and proves the formula inductively. The value on the duplicated closing position, if introduced, must be reset to zero.
-/

def iBAlt (i : ℕ) : ℤ := (i : ℤ) % 2

theorem iBPattern (k : ℕ) :
    iBPath (2*k+1) iBAlt = (k : ℤ) ∧
    (∀ i < 2*k+1, iBBit (iBAlt i)) ∧
    (∀ i < 2*k, iBAlt i + iBAlt (i+1) = 1) ∧
    iBAlt (2*k) + iBAlt 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold iBPath
    induction k with
    | zero => simp [iBAlt]
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega]
      rw [Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      unfold iBAlt
      omega
  · intro i _
    unfold iBBit iBAlt
    omega
  · intro i _
    unfold iBAlt
    omega
  · unfold iBAlt
    omega

/-!
The theorem treats the last edge separately, so the alternating function is evaluated only at the real rim positions. Its natural continuation would have the wrong value at the duplicated endpoint. The induction extends a finite prefix by two terms at a time and lets integer remainder arithmetic verify their combined contribution.
-/

/-!
## 12.6 Lifting the rim to a wheel

**Theorem.** Assume the integer closed walk hypotheses for $`n=2k+1`, and let $`y` be binary with $`x_i+y\le1` at every position $`i<n`. Then

$$`P_n+ky\le k.`

For binary rim activities the added variable represents a central vertex adjacent to every vertex of the rim. Its coefficient equals the full count allowed on the rim alone.

**Proof.** When $`y=0` the statement is exactly the odd rim inequality. When $`y=1` the spoke comparisons force $`x_i\le0` at every position. Summing gives $`P_n\le0`, so adding $`k` proves the lifted row. In a wheel with no additional restrictions the center alone is feasible. It attains equality and excludes any larger center coefficient with the same rim coefficients and budget. The lifting calculation is the residual score argument again, with old bound $`k` and residual maximum zero. No edge among additional outside vertices is needed for validity.
-/

theorem iBWheel (n k : ℕ) (x : ℕ → ℤ) (y : ℤ)
    (hn : n = 2*k+1)
    (hc : x n = x 0)
    (he : ∀ i < n, x i + x (i+1) ≤ 1)
    (hy : iBBit y) (hs : ∀ i < n, x i + y ≤ 1) :
    iBPath n x + (k : ℤ)*y ≤ (k : ℤ) := by
  rcases hy with rfl | rfl
  · rw [mul_zero, add_zero]
    exact iBOddRim n k x hn hc he
  · have h : iBPath n x ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      have ht := hs i (Finset.mem_range.mp hi)
      omega
    rw [mul_one]
    omega

/-!
The proof of validity uses the center bit to select the appropriate score bound. The rim coordinates remain integer and may even be signed. In the center branch each spoke suffices for a nonpositive summand. For the graph interpretation, separate binary bounds then force the stronger coordinate statement that each such summand vanishes.
-/

/-!
## 12.7 How much the five-wheel row adds

**Exercise.** In a continuous five-wheel relaxation take nonnegative rim activities $`a,b,c,d,e` and center $`y`. Impose the five triangle rows, each bounding the sum of $`y` and two consecutive rim activities by one. Impose also the rim bound $`P=a+b+c+d+e\le2`. Determine the maximum of $`P+2y` and compare with the integer wheel row.

**Solution.** Add all five triangles to get $`2P+5y\le5`. Twice this inequality plus $`P\le2` gives $`5P+10y\le12`. The wheel expression is therefore at most $`12/5`. Assign $`2/5` to every rim vertex and $`1/5` to the center. Each triangle sums to one and the rim sums to two, so the estimate is attained. The integer wheel row has right side two and rules out the point by a margin of $`2/5`. This calculation measures the exact gain in the wheel direction against the stated relaxation.
-/

theorem iBPentagon :
    (∀ a b c d e y : ℝ,
      a+b+y ≤ 1 → b+c+y ≤ 1 → c+d+y ≤ 1 →
      d+e+y ≤ 1 → e+a+y ≤ 1 →
      a+b+c+d+e ≤ 2 →
      a+b+c+d+e+2*y ≤ 12/5) ∧
    (∃ t y : ℝ, 0 ≤ t ∧ 0 ≤ y ∧
      t+t+y = 1 ∧ 5*t = 2 ∧
      5*t+2*y = 12/5 ∧ 5*t+2*y-2 = 2/5) := by
  constructor
  · intro a b c d e y hab hbc hcd hde hea hr
    linarith
  · exact ⟨2/5, 1/5, by norm_num⟩

/-!
The universal upper bound drops all sign restrictions because the linear combination proving it needs none. Nonnegativity reappears in the attaining example. The single parameter for the rim describes a symmetric witness, while the proof of the upper bound ranges over all five activities independently. No symmetry assumption restricts that maximization.
-/

/-!
# 13. Directed incidence and cut balance

A shipment leaves one account and enters another. If that is the only way a variable appears in the balance equations, a cut can do something unusually precise. It can recover the value of a single variable without solving the full system. This observation will lead us from directed networks to integral vertices of transportation polytopes.

Fulkerson's [A network-flow feasibility theorem and combinatorial applications](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/8FC3E849880D946C790E442B4376D3E3/S0008414X00003369a.pdf/networkflow_feasibility_theorem_and_combinatorial_applications.pdf) develops the relationship between bounded flows and discrete feasibility. Our route starts with the accounting identity behind such questions. Take finite sets $`E` of arcs and $`V` of vertices. Arc $`e` starts at $`a(e)` and finishes at $`b(e)`. Independent labels allow several arcs with the same endpoints. We use positive balances for net exports. The algebra initially allows a signed real amount on each arc, so it will also describe changes between feasible solutions.
-/

/-!
## Plate Prices on a cut

The shaded vertices belong to the selected set. Assign them price one and price all other vertices at zero. Read the price change as tail price minus head price, following each arrow from its starting point.

Arcs within either region see equal endpoint prices. A shipment leaving the region and one entering it contribute with opposite signs. In the isolating-cut exercise all other nonzero shipments have equal endpoint prices. That assumption lets the cut read one amount without solving the full system of balance equations.
-/

/-!
## 13.1 Testing a unit of supply

A vertex price $`p_v` assigns a value to a unit of supply at $`v`. To represent one unit at a distinguished vertex $`u`, write $`\delta_u(v)` for one if $`u=v` and zero otherwise. A shipment from $`u` to $`w` has balance vector $`\delta_u-\delta_w`.

**Theorem.** The total value of this balance at arbitrary real prices is the difference between the endpoint prices,

$$`\sum_v p_v(\delta_u(v)-\delta_w(v))=p_u-p_w.`

**Proof.** Distribute each vertex price over the difference. Sum the two resulting groups separately. In the first group every term with index different from $`u` vanishes, and the term at $`u` equals $`p_u`. The second group likewise retains only $`p_w`. Subtracting gives the assertion. This reasoning counts both contributions even if the two endpoints coincide. In that case they cancel at the same vertex, consistent with a shipment that never leaves its account.
-/

def iCPin {V : Type} [DecidableEq V] (u v : V) : ℝ :=
  if u = v then 1 else 0

theorem iCUnit {V : Type} [Fintype V]
    [DecidableEq V] (p : V → ℝ) (u w : V) :
    (∑ v, p v * (iCPin u v - iCPin w v)) =
      p u - p w := by
  simp only [mul_sub, Finset.sum_sub_distrib,
    iCPin, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-!
The indicator uses decidable equality of vertices. Both sums index the full vertex type, so the distinguished endpoint always occurs. The finite indicator lemma reduces each sum to its selected value with a membership condition. The final simplification uses membership in the universal finite set, covering coincident endpoints as well.
-/

/-!
## 13.2 The incidence identity

Define the net export $`D_v(x)` as the sum over arcs of $`x_e(\delta_{a(e)}(v)-\delta_{b(e)}(v))`. It is helpful to give the price expression on arcs a name,

$$`W(x,p)=\sum_e x_e(p_{a(e)}-p_{b(e)}).`

**Theorem.** For every vector of amounts $`x` and every price vector $`p`, the vertex and arc accounts agree. More precisely, $`\sum_v p_v D_v(x)=W(x,p)`.

**Proof.** Substitute the formula for net export. Each vertex price multiplies a sum of arc contributions. Distribute that multiplier, and exchange the two finite summations. With an arc held fixed, bring its amount outside the sum over vertices. The remaining sum tests its unit balance against the price vector. The preceding identity evaluates this as the price at the tail minus the price at the head. Multiplying by the amount and summing over arcs gives exactly the definition of $`W`. No feasibility condition was used.
-/

def iCWork {E V : Type} [Fintype E] (a b : E → V)
    (x : E → ℝ) (p : V → ℝ) :=
  ∑ e, x e * (p (a e) - p (b e))

def iCDiv {E V : Type} [Fintype E] [DecidableEq V]
    (a b : E → V) (x : E → ℝ) (v : V) :=
  ∑ e, x e * (iCPin (a e) v - iCPin (b e) v)

theorem iCIncidence {E V : Type} [Fintype E]
    [Fintype V] [DecidableEq V] (a b : E → V)
    (x : E → ℝ) (p : V → ℝ) :
    (∑ v, p v * iCDiv a b x v) = iCWork a b x p := by
  unfold iCDiv iCWork
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← iCUnit p (a e) (b e), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-!
The functions for arcs and vertices are indexed by different types. After exchanging the two sums, the unit identity is used backward on a fixed arc to recover a second sum over vertices. At that point each side contains the same two scalar factors multiplying a signed incidence entry.
-/

/-!
## 13.3 The consistency check on balances

Before trying to optimize a network, one should check whether its prescribed supplies and demands could possibly agree. Let $`d_v` be a proposed net export at each vertex. We call $`x` balanced for $`d` when $`D_v(x)=d_v` for all $`v`. No assumption about connectivity enters the following necessary test.

**Theorem.** If a balanced vector exists, the proposed balances sum to zero over all vertices.

**Proof.** Use a constant vertex price equal to one. In the vertex account the multiplication by one preserves every net export. Replace each net export by its prescribed amount and add, obtaining the sum of all balances. In the arc account the price at both endpoints of every arc equals one. Their difference is zero. Hence each amount is multiplied by zero, so the total arc account vanishes. The incidence identity equates the two accounts and proves the required consistency condition.
-/

theorem iCConserve {E V : Type} [Fintype E]
    [Fintype V] [DecidableEq V] (a b : E → V)
    (x : E → ℝ) (d : V → ℝ)
    (bal : ∀ v, iCDiv a b x v = d v) :
    ∑ v, d v = 0 := by
  have h := iCIncidence a b x (fun _ => 1)
  simp only [bal, one_mul, iCWork,
    sub_self, mul_zero, Finset.sum_const_zero] at h
  exact h

/-!
The equality of the two accounts is specialized before simplification. This keeps the hypothesis on the vertex balances available as a direct coordinate rewrite. The remaining arc terms disappear under the constant price, and the statement reduces to a real sum over vertices without any matrix operations.
-/

/-!
## 13.4 Differences of shipment plans

A direction in a network model may contain negative components even when both plans being compared have nonnegative entries. We need a rule for evaluating the change without recomputing every vertex account. The expression $`x+c y` denotes coordinatewise addition of a scalar multiple of an arc vector.

**Theorem.** For every real $`c` and every price vector $`p`,

$$`W(x+cy,p)=W(x,p)+cW(y,p).`

**Proof.** On arc $`e` put $`r_e=p_{a(e)}-p_{b(e)}`. Its contribution to the first expression is $`(x_e+c y_e)r_e`. Distribute the endpoint difference to obtain $`x_e r_e+c(y_e r_e)`. Sum over all arc labels. Finite summation carries addition to addition, and the scalar $`c` is common to all terms of the second group. Bringing it outside the sum leaves the accounts of $`x` and $`y` evaluated at the same prices. This proves the formula for either sign of the change.
-/

theorem iCMix {E V : Type} [Fintype E]
    (a b : E → V) (x y : E → ℝ)
    (c : ℝ) (p : V → ℝ) :
    iCWork a b (fun e => x e + c*y e) p =
      iCWork a b x p + c*iCWork a b y p := by
  unfold iCWork
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-!
The type of vertices appears only as the domain of prices, so no enumeration of vertices is needed for this identity. Enumerating arcs suffices. The right side is rewritten into a single sum, after which distributivity can be verified at an arbitrary coordinate without any sign restrictions.
-/

/-!
## 13.5 Reading an individual arc

The indicator notation used for vertex balances applies equally well to arc labels. Fix a label $`k` and write $`\delta_k` for the arc vector which is one at $`k` and zero on the other arcs. This vector will be a useful reference for constructing possible changes on a support.

**Theorem.** The arc account of $`\delta_k` equals $`p_{a(k)}-p_{b(k)}` for every price function $`p`.

**Proof.** Expand the arc account with the indicator vector as its first argument. The contribution at an arbitrary label $`e` is the endpoint difference of $`e` if $`k=e`, and zero otherwise. Summing over the entire arc set retains precisely the contribution at $`k`. The resulting endpoint difference is the claimed scalar. The equality being tested is between labels. In particular, another arc with exactly the same endpoints as $`k` makes no contribution to this unit vector.
-/

theorem iCArc {E V : Type} [Fintype E]
    [DecidableEq E] (a b : E → V)
    (k : E) (p : V → ℝ) :
    iCWork a b (iCPin k) p =
      p (a k) - p (b k) := by
  unfold iCWork iCPin
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-!
The formal unit vector uses exactly the same indicator as the earlier vertex test. Here the decidable equality is required on arc labels. Moving multiplication inside the two branches of the indicator gives the finite sum lemma its expected form with the chosen arc on the left of the equality test.
-/

/-!
## 13.6 Integer balances on a cut

We will say that $`x` has integer balances $`d:V\to\mathbb Z` when, for every real price $`p`, $`W(x,p)=\sum_v p_v d_v`. By the incidence identity this test can be supplied from the vertex equations. For a set of vertices described by a predicate $`S`, let $`\mathbf1_S` denote its zero-one price.

**Theorem.** Under this balance test the net export of the cut is an integer. Precisely,

$$`W(x,\mathbf1_S)=\sum_{v\in S} d_v.`

**Proof.** Choose the indicated price in the balance test. The right side keeps $`d_v` if the predicate is true and gives zero otherwise. Thus it is the real embedding of the sum of the corresponding integers. On the arc side, endpoint prices agree within either region. They differ by one on an outward crossing and by minus one on an inward crossing. The account is therefore the signed export of the chosen set, with the displayed integer value.
-/

def iCMark {V : Type} (S : V → Prop)
    [DecidablePred S] (v : V) : ℝ :=
  if S v then 1 else 0

def iCIntegral {E V : Type} [Fintype E] [Fintype V]
    (a b : E → V) (x : E → ℝ) (d : V → ℤ) : Prop :=
  ∀ p : V → ℝ, iCWork a b x p = ∑ v, p v * d v

theorem iCCutInt {E V : Type} [Fintype E]
    [Fintype V] (a b : E → V) (x : E → ℝ)
    (d : V → ℤ) (h : iCIntegral a b x d)
    (S : V → Prop) [DecidablePred S] :
    iCWork a b x (iCMark S) =
      ((∑ v, if S v then d v else 0 : ℤ) : ℝ) := by
  rw [h, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : S v <;> simp [iCMark, hv]

/-!
The right side is formed in the integers before converting the total to a real number. The proof moves the conversion inside the sum. Testing the predicate at each coordinate then gives the two indicator cases. Keeping the integer type explicit will provide a witness for individual shipment quantities.
-/

/-!
## 13.7 An isolating cut

**Exercise.** Assume the integer balance test. Suppose a set $`S` contains the tail of arc $`k` and excludes its head. Suppose also that every other arc carrying a nonzero amount has both endpoints on the same side of the cut. Prove that the possibly real amount $`x_k` is an integer. No sign condition on the amounts is supplied.

**Solution.** Apply the cut formula with this set. In the arc account sum first consider any label different from $`k`. Either its amount is zero or its endpoint prices agree, so its contribution vanishes. The single surviving term at $`k` has price difference one by the assumed orientation. Therefore the entire account equals $`x_k`. The cut formula identifies that account with the real embedding of the sum of the prescribed integer balances inside $`S`. This sum is the desired integer witness. In particular the unbounded size of an arc amount presents no difficulty.
-/

theorem iCIsolate {E V : Type} [Fintype E]
    [Fintype V] (a b : E → V) (x : E → ℝ)
    (d : V → ℤ) (h : iCIntegral a b x d)
    (k : E) (S : V → Prop) [DecidablePred S]
    (u : S (a k)) (v : ¬ S (b k))
    (inside : ∀ e, e ≠ k → x e ≠ 0 →
      (S (a e) ↔ S (b e))) :
    ∃ z : ℤ, x k = z := by
  refine ⟨∑ i, if S i then d i else 0, ?_⟩
  rw [← iCCutInt a b x d h S]
  unfold iCWork
  rw [Finset.sum_eq_single k]
  · simp [iCMark, u, v]
  · intro e _ he
    by_cases z : x e = 0
    · rw [z, zero_mul]
    · simp [iCMark, inside e he z]
  · intro hn
    exact (hn (Finset.mem_univ k)).elim

/-!
The proof chooses the integer balance sum before examining individual labels. A single-term summation rule leaves two obligations besides the value at the distinguished arc. One checks that all other terms vanish, and the other checks that the distinguished arc actually belongs to the universal index set.
-/

/-!
# 14. When a cut certifies optimal flow

A network manager may be presented with a feasible shipment and the claim that no larger delivery is possible. Inspecting every alternative shipment is unnecessary if a set of vertices displays a matching capacity bound. Ford and Fulkerson's [Maximal Flow Through a Network](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/maximal-flow-through-a-network/5D6E55D3B06C4F7B1043BC1D82D40764) is the classic source for the relationship between flow and cut.

We establish the upper bound and a sufficient certificate of equality. For a fixed shipment we will also obtain a witnessing cut from the absence of a residual route, using only a closure property of reachable vertices. These arguments verify optimality once the stated data are supplied. They leave the existence of a terminating augmentation procedure outside the chapter. The certificate bounds all real feasible alternatives, so it can be used when the proposed optimum is integral and the comparison class includes fractional shipments.
-/

/-!
## Plate Flow that returns

The cut separates the left accounts from the right accounts. The top arrow represents a fully used outward capacity. The lower arrow represents flow in the reverse direction. Their directions matter even though both are positive shipments.

The capacity of the cut charges only the outward arc. The net shipment also accounts for the returning amount. The last exercise examines this exact source of slack when the outward arcs are saturated. Read the gap as a physical return across the boundary, with no additional outward capacity left idle.
-/

/-!
## 14.1 The contribution of one crossing

Let $`u,v` be the two zero-one prices of an arc's endpoints, $`c` its upper capacity and $`x` its shipment, with $`0\le x\le c`. Write $`u(1-v)c` for the capacity charged to a cut. The factor $`1-v` excludes arcs that terminate inside the chosen set.

**Theorem.** The arc's contribution to signed net export is at most its charged capacity,

$$`x(u-v)\le u(1-v)c.`

**Proof.** If the arc stays in the set, both prices are one and the two expressions are zero. If the arc stays outside, both prices are zero with the same result. When it leaves the set the price difference is one and the capacity factor is one. The required inequality reduces to the upper capacity bound. Finally, when the arc enters the set, its signed contribution is $`-x` while its charged capacity is zero. The lower shipment bound proves this last comparison.
-/

theorem iCCharge (u v x c : ℝ)
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (h : 0 ≤ x ∧ x ≤ c) :
    x * (u-v) ≤ u * (1-v) * c := by
  rcases hu with rfl | rfl <;>
    rcases hv with rfl | rfl
  · norm_num
  · linarith [h.1]
  · linarith [h.2]
  · norm_num

/-!
The two disjunctions expose four cases, with the first branch of each representing an outside endpoint. Simplification handles the equal-price cases. The two orders of unequal prices then use different sides of the shipment constraint. No independent sign premise on the capacity is needed.
-/

/-!
## 14.2 The cut upper bound

Let a shipment of value $`f` from $`s` to $`t` satisfy $`W(x,p)=f(p_s-p_t)` for every price vector $`p`. A cut price $`p` is binary and satisfies $`p_s=1`, $`p_t=0`. Its capacity is the sum of the preceding charges over the network.

**Theorem.** If $`0\le x_e\le c_e` at every arc, then $`f` is at most the capacity of every such cut.

**Proof.** Choose the prescribed binary price in the flow equation. Its endpoint price difference is one, making the account equal to the value $`f`. Expand the same account on arcs. Apply the single-arc bound to each amount using the prices at that arc's own endpoints. Add the inequalities over all labels. The sum on the right is exactly the cut capacity by definition. This proves the upper bound, including situations with shipments crossing back into the source side.
-/

def iCFlow {E V : Type} [Fintype E] (a b : E → V)
    (x : E → ℝ) (s t : V) (f : ℝ) : Prop :=
  ∀ p : V → ℝ, iCWork a b x p = f*(p s-p t)

def iCCap {E V : Type} [Fintype E] (a b : E → V)
    (c : E → ℝ) (p : V → ℝ) :=
  ∑ e, p (a e)*(1-p (b e))*c e

theorem iCUpper {E V : Type} [Fintype E]
    (a b : E → V) (c x : E → ℝ) (s t : V) (f : ℝ)
    (flow : iCFlow a b x s t f)
    (box : ∀ e, 0 ≤ x e ∧ x e ≤ c e)
    (p : V → ℝ) (hp : ∀ v, p v = 0 ∨ p v = 1)
    (u : p s = 1) (v : p t = 0) :
    f ≤ iCCap a b c p := by
  have h := flow p
  rw [u, v, sub_zero, mul_one] at h
  rw [← h]
  apply Finset.sum_le_sum
  intro e _
  exact iCCharge _ _ _ _ (hp _) (hp _) (box e)

/-!
The flow hypothesis is an equality tested by all vertex prices. The only price needed for this comparison is the supplied cut. After the source and sink substitutions, the finite summation comparison directly matches the definition of work and the definition of capacity.
-/

/-!
## 14.3 Equality at the boundary

A particular cut may account for the entire shipment value. To verify equality, examine arcs that cross in the two possible directions. Interior arcs can carry arbitrary amounts without affecting this test.

**Theorem.** Suppose the binary price gives one at the source and zero at the sink. Assume every arc going from price one to zero carries its full capacity, and every arc going from zero to one has zero shipment. A vector satisfying the flow equation then has value equal to the cut capacity.

**Proof.** Again identify the value with the arc account by the flow equation. Compare the contributions with charged capacities term by term. Equal endpoint prices give two zeros. On an outward crossing the contribution equals the amount, which is the capacity by hypothesis. On an inward crossing the contribution is the negative of zero and no capacity is charged. Thus every pair of terms agrees, and adding the identities proves equality of the two totals.
-/

theorem iCTight {E V : Type} [Fintype E]
    (a b : E → V) (c x : E → ℝ) (s t : V) (f : ℝ)
    (flow : iCFlow a b x s t f)
    (p : V → ℝ) (hp : ∀ v, p v = 0 ∨ p v = 1)
    (u : p s = 1) (v : p t = 0)
    (out : ∀ e, p (a e) = 1 → p (b e) = 0 →
      x e = c e)
    (back : ∀ e, p (a e) = 0 → p (b e) = 1 →
      x e = 0) : f = iCCap a b c p := by
  have h := flow p
  rw [u, v, sub_zero, mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro e _
  rcases hp (a e) with l|l <;>
    rcases hp (b e) with r|r
  · simp [l, r]
  · simp [l, r, back e l r]
  · simp [l, r, out e l r]
  · simp [l, r]

/-!
The equality check concerns the value equation and the crossing arcs only. In particular the formal premises here do not assert that the candidate respects the box everywhere. That feasibility check will be supplied separately when equality is used to certify an actual optimum.
-/

/-!
## 14.4 Feasibility and the certificate gap

Let $`x` and $`y` be two feasible flows from the same source to the same sink with a common capacity vector. Write $`f,g` for their respective values. A cut price $`p` separates source and sink as before. Define the certificate gap for $`x` as $`C(p)-f`, where $`C(p)` is its cut capacity.

**Theorem.** The certificate gap is nonnegative, and $`g-f\le C(p)-f` for every feasible competitor. If the certificate gap vanishes, no competitor has strictly larger value.

**Proof.** Apply the cut upper bound first to the proposed flow. This gives $`f\le C(p)` and hence nonnegativity of its gap. Apply the same bound with the identical price to the competitor. Subtract $`f` from both sides of $`g\le C(p)` to obtain the stated comparison of possible improvement and gap. When the gap equals zero the comparison gives $`g-f\le0`, which is the required optimality conclusion.
-/

theorem iCGap {E V : Type} [Fintype E]
    (a b : E → V) (c x y : E → ℝ) (s t : V)
    (f g : ℝ) (F : iCFlow a b x s t f)
    (G : iCFlow a b y s t g)
    (X : ∀ e, 0 ≤ x e ∧ x e ≤ c e)
    (Y : ∀ e, 0 ≤ y e ∧ y e ≤ c e)
    (p : V → ℝ) (hp : ∀ v, p v = 0 ∨ p v = 1)
    (u : p s = 1) (v : p t = 0) :
    0 ≤ iCCap a b c p - f ∧
    g-f ≤ iCCap a b c p - f ∧
    (iCCap a b c p - f = 0 → g ≤ f) := by
  have h := iCUpper a b c x s t f F X p hp u v
  have k := iCUpper a b c y s t g G Y p hp u v
  refine ⟨sub_nonneg.mpr h, by linarith,
    ?_⟩
  intro z
  linarith

/-!
The comparison is made under the same price function for both flows. The two upper bounds enter distinct parts of the conjunction. Subtracting the current value from both sides of the competitor bound gives a quantitative certificate even before the equality case is considered.
-/

/-!
## 14.5 Which moves can leave a set?

For an arc from $`u` to $`v` with shipment $`x` and capacity $`c`, call $`u\to v` a residual move when $`x<c`, and $`v\to u` a residual move when $`0<x`. A vertex set $`S` is closed under these moves when every move starting in it also ends in it.

**Theorem.** For a box-feasible shipment and a closed set, each outward crossing carries capacity and each inward crossing carries zero.

**Proof.** Consider an arc starting inside and ending outside. A strict inequality $`x<c` would permit a residual move leaving the set. Closure excludes this, so $`c\le x`. The upper shipment bound gives equality. For an arc starting outside and ending inside, a strictly positive shipment would permit the reverse move from inside to outside. Thus $`x\le0`. The lower shipment bound forces equality again. This proves the two conclusions using only closure and the individual box constraints.
-/

def iCMove {E V : Type} (a b : E → V)
    (c x : E → ℝ) (u v : V) : Prop :=
  ∃ e, (a e = u ∧ b e = v ∧ x e < c e) ∨
       (a e = v ∧ b e = u ∧ 0 < x e)

theorem iCClosed {E V : Type}
    (a b : E → V) (c x : E → ℝ)
    (box : ∀ e, 0 ≤ x e ∧ x e ≤ c e)
    (S : V → Prop) (cls : ∀ u v, S u →
      iCMove a b c x u v → S v) (e : E) :
    (S (a e) → ¬ S (b e) → x e = c e) ∧
    (¬ S (a e) → S (b e) → x e = 0) := by
  constructor
  · intro l r
    apply le_antisymm (box e).2
    exact le_of_not_gt (fun h => r (cls _ _ l
      ⟨e, Or.inl ⟨rfl, rfl, h⟩⟩))
  · intro l r
    apply le_antisymm _ (box e).1
    exact le_of_not_gt (fun h => l (cls _ _ r
      ⟨e, Or.inr ⟨rfl, rfl, h⟩⟩))

/-!
The move relation is defined existentially over arc labels. In the two contradiction arguments the crossing arc itself witnesses the forbidden move. The endpoints reverse roles in the second case, accounting for the different placement of equalities in the two alternatives of the definition.
-/

/-!
## 14.6 The cut found by reachability

Call a vertex reachable when a finite sequence of residual moves starting from the source ends there. The sequence of length zero is allowed. Let $`S` denote all such vertices for a given feasible flow $`x`.

**Theorem.** If the sink is unreachable, the flow value equals the capacity of the cut with source side $`S`.

**Proof.** The source belongs to $`S` by the empty sequence. The sink lies outside by assumption. Whenever a reachable vertex admits a residual move, appending it to the sequence reaching that vertex produces a sequence reaching its destination. Hence $`S` is closed. The closure theorem gives full outward shipments and zero inward shipments. The binary price equal to one on $`S` and zero elsewhere meets both the endpoint and crossing requirements for the cut equality theorem. Apply that theorem to obtain the desired equality. The argument uses the set of vertices reached, without requiring any particular order of exploration.
-/

theorem iCReach {E V : Type} [Fintype E]
    (a b : E → V) (c x : E → ℝ) (s t : V) (f : ℝ)
    (F : iCFlow a b x s t f)
    (B : ∀ e, 0 ≤ x e ∧ x e ≤ c e)
    (S : V → Prop) [DecidablePred S]
    (H : ∀ v, S v ↔ Relation.ReflTransGen
      (iCMove a b c x) s v) (ht : ¬ S t) :
    f = iCCap a b c (iCMark S) := by
  have hs : S s := (H s).mpr .refl
  have cls (u v : V) (p : S u)
      (q : iCMove a b c x u v) : S v :=
    (H v).mpr (((H u).mp p).tail q)
  have h := iCClosed a b c x B S cls
  apply iCTight a b c x s t f F
  · intro v
    by_cases hv : S v <;> simp [iCMark, hv]
  · simp [iCMark, hs]
  · simp [iCMark, ht]
  · intro e l r
    apply (h e).1
    · simpa [iCMark] using l
    · simpa [iCMark] using r
  · intro e l r
    apply (h e).2
    · simpa [iCMark] using l
    · simpa [iCMark] using r

/-!
The reflexive transitive closure encodes finite sequences of residual moves. Its reflexive constructor gives reachability of the source, and the tail constructor appends one move. The set is supplied by its precise membership equivalence. The final subgoals translate the binary indicator equalities back into membership assertions.
-/

/-!
## 14.7 A crossing in the wrong direction

**Exercise.** A proposed shipment saturates every outward arc of a cut, but some amounts return across the boundary. Let $`u_e,v_e` denote the binary prices at the tail and head of each arc. Prove that the difference between the charged cut capacity and signed net export equals $`\sum_e(1-u_e)v_ex_e`. In particular the expression counts only the returning amounts.

**Solution.** Expand both totals and subtract inside one finite sum. For an arc whose endpoints are both inside, the capacity factor and price difference vanish. The return factor is zero as well. The same holds when both endpoints are outside. On an outward crossing the capacity charge and shipment agree by saturation, leaving zero. On an inward crossing there is no capacity charge and the signed contribution is $`-x_e`, so subtraction leaves $`x_e`. These are precisely the terms of the proposed sum. This is why checking the inward arcs is essential even with perfect outward saturation.
-/

theorem iCReturn {E V : Type} [Fintype E]
    (a b : E → V) (c x : E → ℝ) (p : V → ℝ)
    (hp : ∀ v, p v = 0 ∨ p v = 1)
    (h : ∀ e, p (a e) = 1 → p (b e) = 0 →
      x e = c e) :
    iCCap a b c p - iCWork a b x p =
      ∑ e, (1-p (a e))*p (b e)*x e := by
  unfold iCCap iCWork
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases hp (a e) with l|l <;>
    rcases hp (b e) with r|r
  · simp [l, r]
  · simp [l, r]
  · simp [l, r, h e l r]
  · simp [l, r]

/-!
This equality is stated directly between two arc accounts, so it does not require a separate source and sink or a conservation premise. The only flow condition used is outward saturation. Expanding the binary possibilities isolates the part of the usual certificate that detects a return shipment.
-/

/-!
# 15. Integer network bases

Why should linear balance equations pin real shipments to integer values? A familiar route uses total unimodularity, a property of all square subdeterminants. We will instead recover each supported arc by a cut. In this chapter a support is called rigid if it admits no nonzero signed change preserving all price accounts. This is the column independence condition expressed directly as a test on coefficients.

The distinction between signed incidence and general incidence matters. For a broader setting involving unsigned incidence, see Caoduro, Neuwohner and Paat, [A characterization of unimodular hypergraphs with disjoint hyperedges](https://arxiv.org/abs/2411.10593). Our statements concern the signed columns of directed arcs, with one export and one import per shipment. The goal is a direct integrality theorem for any rigid support and any prescribed integer balances. We use neither a supplied list of isolating cuts nor a nondegeneracy assumption on a chosen square basis.
-/

/-!
## Plate When an arc stands alone

The marked arc is the one whose amount we would like to recover. Ignore its orientation for the moment and ask what remains connected when it is set aside. In the first picture an alternative chain reaches the other endpoint. In the second picture the two sides separate.

The proof works with signed changes on the support. A transfer can traverse an arc backwards by using a negative change there. Thus the reachability question in this picture is different from moving positive additional flow through a network with capacity restrictions.
-/

/-!
## 15.1 Signed transfers avoiding a chosen arc

Fix an amount vector $`x` and an arc $`k` to be excluded. Call a transfer from $`u` to $`v` available if there exists a signed vector $`d` with $`d_k=0`, with $`d_e=0` whenever $`x_e=0`, and with

$$`W(d,p)=p_u-p_v`

for every price function $`p`. Availability concerns linear combinations of columns. It imposes no capacity bound on the auxiliary amounts.

**Theorem.** A transfer from any vertex to itself is available, for every choice of the support and excluded arc.

**Proof.** Choose the auxiliary vector that assigns zero to every arc. Its component at the excluded arc is zero, and it also vanishes outside the support. For any price vector, each endpoint difference in the arc account is multiplied by zero. The resulting sum is zero. The requested endpoint difference for a transfer from a vertex to itself is likewise zero. Thus the same auxiliary vector meets all three requirements for every price.
-/

def iCRoute {E V : Type} [Fintype E] (a b : E → V)
    (x : E → ℝ) (k : E) (u v : V) : Prop :=
  ∃ d : E → ℝ, d k = 0 ∧
    (∀ e, x e = 0 → d e = 0) ∧
    ∀ p : V → ℝ, iCWork a b d p = p u-p v

theorem iCStay {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (k : E) (u : V) :
    iCRoute a b x k u u := by
  refine ⟨fun _ => 0, rfl, ?_, ?_⟩
  · intro e _
    rfl
  · intro p
    simp [iCWork]

/-!
The existential quantifier on the signed vector comes before the universal test over prices. Thus one vector must account for the transfer on every price simultaneously. A zero function is chosen once, and its support checks are definitional equalities before the account itself is evaluated.
-/

/-!
## 15.2 Joining available transfers

**Theorem.** For the same support and the same excluded arc, suppose a transfer is available from $`u` to $`v` and another from $`v` to $`w`. Then a transfer from $`u` to $`w` is available.

The intermediate vertex need not be distinct from the two endpoints. The auxiliary vectors may use the same arc and may assign it opposite signs. The argument is only about their total price responses.

**Proof.** Choose witnesses $`d` and $`g` for the two given transfers. Use $`d+g` as the proposed witness. Its entry at the excluded arc is a sum of two zeros. The same calculation works at every arc outside the support of $`x`. By linearity the account of the sum is the sum of the two accounts. At any prices this gives $`(p_u-p_v)+(p_v-p_w)`. The terms involving the intermediate vertex cancel, leaving $`p_u-p_w` as required.
-/

theorem iCJoin {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (k : E) (u v w : V)
    (h : iCRoute a b x k u v)
    (j : iCRoute a b x k v w) :
    iCRoute a b x k u w := by
  obtain ⟨d, dk, dz, dp⟩ := h
  obtain ⟨g, gk, gz, gp⟩ := j
  refine ⟨fun e => d e + 1*g e, ?_, ?_, ?_⟩
  · simp [dk, gk]
  · intro e he
    simp [dz e he, gz e he]
  · intro p
    rw [iCMix, dp, gp]
    ring

/-!
The coefficient one in the proposed witness makes its syntax match the earlier linearity statement directly. Three obligations then correspond to excluding the chosen arc, preserving the support and checking the universal price test. Cancellation of the intermediate price happens only in the third obligation.
-/

/-!
## 15.3 Using an arc in either orientation

**Theorem.** If $`e\ne k` and $`x_e\ne0`, transfers between $`a(e)` and $`b(e)` are available in both directions while excluding arc $`k`.

The reverse direction deserves attention in an integer programming argument. A signed change is a statement about the linear space of balance-preserving adjustments. Its interpretation is different from a feasible shipment of one physical unit in the reverse direction.

**Proof.** For the forward transfer use the unit vector at label $`e`. It vanishes at $`k` and at every label outside the support, since $`e` belongs to the support. Its price response is exactly $`p_{a(e)}-p_{b(e)}` by the unit arc identity. For the other direction negate this vector. The two zero restrictions are preserved, while its account is negated by distributing the minus sign through the sum. The resulting response is $`p_{b(e)}-p_{a(e)}`, which certifies the reverse transfer.
-/

theorem iCEdge {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (k e : E)
    (h : e ≠ k) (z : x e ≠ 0) :
    iCRoute a b x k (a e) (b e) ∧
    iCRoute a b x k (b e) (a e) := by
  classical
  have hk : iCPin e k = 0 := by simp [iCPin, h]
  have hz (j : E) (q : x j = 0) : iCPin e j = 0 := by
    have t : e ≠ j := by
      intro r
      exact z (r.symm ▸ q)
    simp [iCPin, t]
  constructor
  · exact ⟨iCPin e, hk, hz, iCArc a b e⟩
  · refine ⟨fun j => -iCPin e j, ?_, ?_, ?_⟩
    · simp [hk]
    · intro j q
      simp [hz j q]
    · intro p
      have t := iCArc a b e p
      unfold iCWork at t ⊢
      rw [← neg_sub, ← t]
      simp only [neg_mul, Finset.sum_neg_distrib]

/-!
The local proof of support membership excludes equality of a zero coordinate with the distinguished nonzero one. Classical decidable equality supplies the indicator on arbitrary finite arc types. In the reverse transfer the price identity already proved for the unit arc is reused after distributing negation through the finite sum.
-/

/-!
## 15.4 A rigid support forbids a detour

Call the support of $`x` rigid when every signed vector $`g` vanishing where $`x` vanishes and having $`W(g,p)=0` for all prices is identically zero. This definition refers only to the positions of nonzero entries in $`x`.

**Theorem.** On a rigid support, if $`x_k\ne0`, a transfer from $`a(k)` to $`b(k)` excluding $`k` cannot be available.

**Proof.** Assume a witness $`d` exists. Subtract the unit vector at $`k` from it. At labels outside the support, the transfer vanishes and the unit vector vanishes because $`k` is supported. At every price the two subtracted vectors give the same endpoint difference. Their difference therefore has zero account. Rigidity forces every component of this difference to vanish. But the proposed transfer avoids $`k`, so the difference has component $`0-1=-1` there. This contradiction excludes the transfer, regardless of which other labels were used in its construction.
-/

def iCRigid {E V : Type} [Fintype E] (a b : E → V)
    (x : E → ℝ) : Prop :=
  ∀ d : E → ℝ, (∀ e, x e = 0 → d e = 0) →
    (∀ p, iCWork a b d p = 0) → ∀ e, d e = 0

theorem iCNoBypass {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (k : E)
    (r : iCRigid a b x) (h : x k ≠ 0) :
    ¬ iCRoute a b x k (a k) (b k) := by
  classical
  rintro ⟨d, dk, dz, dp⟩
  have s (e : E) (q : x e = 0) :
      d e + (-1)*iCPin k e = 0 := by
    have t : k ≠ e := by
      intro u
      exact h (u.symm ▸ q)
    simp [dz e q, iCPin, t]
  have z (p : V → ℝ) :
      iCWork a b (fun e => d e + (-1)*iCPin k e) p =
        0 := by
    rw [iCMix, dp, iCArc]
    ring
  have f := r _ s z k
  norm_num [dk, iCPin] at f

/-!
The contradiction uses the rigidity condition exactly once at coordinate $`k`. Before that application the proof constructs its two inputs separately. The account condition involves all prices, and the zero-coordinate condition is checked using only membership of $`k` in the original support.
-/

/-!
## 15.5 Constructing an isolating cut

**Theorem.** For $`x_k\ne0` on a rigid support, there exists a set $`S` containing the tail of $`k` but excluding its head, such that each other supported arc has both endpoints on the same side.

**Proof.** Put a vertex $`v` in $`S` when a transfer from $`a(k)` to $`v` is available while avoiding $`k`. This is a definition by existence of a signed combination. The zero transfer puts $`a(k)` inside. The preceding result excludes $`b(k)`. Take another supported arc $`e`. If its tail belongs to $`S`, append the forward unit transfer at $`e` to a witness reaching its tail. The joined transfer reaches its head, so the head is also in $`S`. Conversely, starting at the head and appending the reverse unit transfer shows that membership of the head implies membership of the tail. Hence the two endpoints agree in membership, as required.
-/

theorem iCSeparate {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (k : E)
    (r : iCRigid a b x) (h : x k ≠ 0) :
    ∃ S : V → Prop, S (a k) ∧ ¬ S (b k) ∧
    ∀ e, e ≠ k → x e ≠ 0 →
      (S (a e) ↔ S (b e)) := by
  refine ⟨iCRoute a b x k (a k),
    iCStay a b x k (a k), iCNoBypass a b x k r h,
    ?_⟩
  intro e ne nz
  obtain ⟨f, g⟩ := iCEdge a b x k e ne nz
  constructor
  · intro y
    exact iCJoin a b x k _ _ _ y f
  · intro y
    exact iCJoin a b x k _ _ _ y g

/-!
The witness for the vertex set is a partially applied transfer predicate. The two directions of the concluding equivalence are separate applications of transfer composition, with the two unit witnesses in opposite directions. No operation on a graph representation is hidden in the set definition.
-/

/-!
## 15.6 Integrality from independence

**Theorem.** In a finite directed network, every real shipment with rigid support and integer balances has integer amounts on all arcs. Neither nonnegativity nor a bound on the number of nonzero entries is required.

A useful feature of the result is its local output. For each arc it provides an integer witness using that arc's own separating cut. The same prices need not isolate two different arcs.

**Proof.** Fix an arbitrary label $`k`. If $`x_k=0`, choose the integer zero. Otherwise apply the separating-cut theorem to this supported label and the rigidity hypothesis. The supplied set contains its tail and excludes its head, while all other supported labels stay on one side or the other. These are exactly the conditions of the isolating-cut exercise. The prescribed integer balances therefore provide an integer sum equal to $`x_k`. Since either case supplies a witness for the chosen label, the conclusion holds for every arc.
-/

theorem iCInteger {E V : Type} [Fintype E]
    [Fintype V] (a b : E → V) (x : E → ℝ)
    (d : V → ℤ) (h : iCIntegral a b x d)
    (r : iCRigid a b x) (k : E) :
    ∃ z : ℤ, x k = z := by
  classical
  by_cases q : x k = 0
  · exact ⟨0, by simpa using q⟩
  · obtain ⟨S, u, v, s⟩ :=
      iCSeparate a b x k r q
    exact iCIsolate a b x d h k S u v s

/-!
The formal statement gives the arc label before the existentially quantified integer. This permits a different cut for each nonzero coordinate. The cut predicate is supplied by the preceding existence proof, and a classical decision procedure lets its indicator be used in the finite balance calculation.
-/

/-!
## 15.7 Uniqueness on a prescribed support

**Exercise.** Fix a shipment vector $`x` with rigid support. Another vector $`y` vanishes wherever $`x` is zero and has the same price account as $`x` for every price. Show that $`y=x`. Clarify why the support restriction on the competing vector enters the argument.

**Solution.** Use the signed change $`g=y-x`. At every zero coordinate of $`x`, the support restriction gives a matching zero in $`y`. Thus the change vanishes there as required for a test of rigidity. For an arbitrary price, linearity gives $`W(g,p)=W(y,p)-W(x,p)`. The account equality makes this zero. Apply rigidity to conclude that $`g_e=0` at every coordinate. Hence the two vectors agree. Without requiring the competing vector to stay on the original support, the proposed difference might use additional columns. Independence of just the original columns would then give no conclusion about that difference.
-/

theorem iCUnique {E V : Type} [Fintype E]
    (a b : E → V) (x y : E → ℝ)
    (r : iCRigid a b x) (z : ∀ e, x e = 0 → y e = 0)
    (h : ∀ p, iCWork a b y p = iCWork a b x p) :
    y = x := by
  have s (e : E) (q : x e = 0) :
      y e + (-1)*x e = 0 := by
    simp [q, z e q]
  have t (p : V → ℝ) :
      iCWork a b (fun e => y e + (-1)*x e) p =
        0 := by
    rw [iCMix, h]
    ring
  funext e
  have u := r _ s t e
  linarith

/-!
The difference is written as an addition with coefficient minus one to match the earlier work identity. The two tests on this vector are established independently. Coordinate extensionality then reduces equality of the original arc functions to the scalar vanishing conclusion of rigidity at the chosen index.
-/

/-!
# 16. Transportation and the geometry of a vertex

A transportation table allocates supplies from several origins to several destinations. Hitchcock's [The Distribution of a Product from Several Sources to Numerous Localities](https://onlinelibrary.wiley.com/doi/10.1002/sapm1941201224) gives an early statement of this model. We will derive integrality for vertices of the nonnegative transportation problem with integer margins. The first two arguments apply to general directed incidence systems.

Use the following midpoint test for a vertex. At a nonnegative vector $`x`, an admissible symmetric displacement $`d` must satisfy $`|d_e|\le x_e` and $`W(d,p)=0` for every price. These conditions express nonnegativity of both endpoints $`x+d,x-d` and preservation of their balance equations. The vertex test requires every such displacement to vanish. Our first task is to relate this bounded test to rigidity, which allows signed changes of arbitrary size on the support. The finite size of the network will matter in exactly this passage.
-/

/-!
## Plate A rectangle in a table

Choose two rows and two columns of a transportation table. The four displayed signs describe the directions of change in those cells. All unmarked entries keep their original values.

Follow a row, then a column. Each contains opposing changes of equal size. A small adjustment can be made in either direction when every marked entry begins strictly positive. The midpoint argument in this chapter identifies why such a pair of adjustments rules out a vertex. The four cells need not be adjacent in the original table.
-/

/-!
## 16.1 Fitting a signed direction inside the support

**Theorem.** Let $`x_e\ge0` and suppose $`d_e=0` whenever $`x_e=0`. For every finite set $`F` of labels there is a single $`t>0` for which $`t|d_e|\le x_e` throughout $`F`.

**Proof.** Induct on the finite set. For the empty set take one. Suppose a positive scale $`s` already works on the old set and a label $`i` is added. If $`d_i=0`, the same scale works at this extra label by nonnegativity. Otherwise $`x_i` must be positive, since a zero there would force $`d_i=0`. The ratio $`x_i/|d_i|` is positive and works at $`i` with equality. Use the smaller of this ratio and $`s`. Its positivity follows from positivity of both choices. On any old label, decreasing the scale preserves the required bound because the multiplier $`|d_e|` is nonnegative. On the added label comparison with the ratio proves the remaining inequality.
-/

theorem iCScale {E : Type} (x d : E → ℝ)
    (h : ∀ e, 0 ≤ x e)
    (z : ∀ e, x e = 0 → d e = 0) (F : Finset E) :
    ∃ t : ℝ, 0 < t ∧ ∀ e ∈ F, t * |d e| ≤ x e := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i F _ ih =>
    obtain ⟨s, hs, H⟩ := ih
    have a : ∃ u : ℝ, 0 < u ∧ u*|d i| ≤ x i := by
      by_cases q : d i = 0
      · exact ⟨1, zero_lt_one, by simpa [q] using h i⟩
      have p := abs_pos.mpr q
      have r := lt_of_le_of_ne (h i)
        (Ne.symm (mt (z i) q))
      exact ⟨_, div_pos r p, (div_mul_cancel₀ _ p.ne').le⟩
    obtain ⟨u, hu, U⟩ := a
    refine ⟨min u s, lt_min hu hs, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact (mul_le_mul_of_nonneg_right
        (min_le_left _ _) (abs_nonneg _)).trans U
    · exact (mul_le_mul_of_nonneg_right
        (min_le_right _ _) (abs_nonneg _)).trans (H e he)

/-!
The set induction avoids taking a minimum over a possibly empty collection of ratios. The auxiliary scale at one coordinate exists even for zero direction there. In the nonzero case the contrapositive of the support hypothesis supplies the strict positivity needed before forming the ratio.
-/

/-!
## 16.2 A vertex has rigid support

**Theorem.** For a nonnegative vector satisfying the midpoint vertex test, the support is rigid.

There is a change in the order of the bounds here. A putative dependence on the support may exceed an available amount by any factor. The size of the dependence is irrelevant provided it can be contracted by a common positive amount.

**Proof.** Take any signed $`d` that vanishes outside the support and has zero account at all prices. Apply the preceding scale theorem to the full finite arc set. It gives $`t>0` with $`t|d_e|\le x_e`. Set $`g=td`. Its absolute coordinates meet the required bounds because $`t` is positive. Its account at each price equals $`t` times the account of $`d`, by distributing the common multiplier through the sum. This vanishes. The vertex hypothesis makes $`g` identically zero. Since $`t` is nonzero, each coordinate of $`d` must be zero as well, proving rigidity.
-/

def iCVertex {E V : Type} [Fintype E] (a b : E → V)
    (x : E → ℝ) : Prop :=
  ∀ d : E → ℝ, (∀ e, |d e| ≤ x e) →
    (∀ p, iCWork a b d p = 0) → ∀ e, d e = 0

theorem iCIndependent {E V : Type} [Fintype E]
    (a b : E → V) (x : E → ℝ) (h : ∀ e, 0 ≤ x e)
    (v : iCVertex a b x) : iCRigid a b x := by
  intro d z H
  obtain ⟨t, ht, s⟩ :=
    iCScale x d h z Finset.univ
  have p (e : E) : |t*d e| ≤ x e := by
    rw [abs_mul, abs_of_pos ht]
    exact s e (Finset.mem_univ e)
  have q (u : V → ℝ) :
      iCWork a b (fun e => t*d e) u = 0 := by
    have a1 := H u
    unfold iCWork at a1 ⊢
    simp only [mul_assoc, ← Finset.mul_sum,
      a1, mul_zero]
  intro e
  exact (mul_eq_zero.mp (v _ p q e)).resolve_left
    ht.ne'

/-!
The vertex test has a bound on every coordinate of the proposed change. The proof supplies these inequalities using the single scale obtained on the universal set. The universal price equation is established separately. Only in the final step is the common scale canceled, after its positivity has been recorded.
-/

/-!
## 16.3 A table as a directed network

Let $`I` index origins and $`J` destinations. Make these two sets disjoint by tagging each vertex with its side. Label an arc by the pair $`(i,j)`, directed from the origin tagged $`i` to the destination tagged $`j`. Write $`r_i=\sum_j x_{ij}` and $`s_j=\sum_i x_{ij}` for the row and column sums.

**Theorem.** If the price at origin $`i` is $`p_i` and that at destination $`j` is $`q_j`, then

$$`W(x,(p,q))=\sum_i r_i p_i-\sum_j s_jq_j.`

**Proof.** Expand the sum over pairs as a row sum of sums over columns. Distribute $`x_{ij}` over the difference $`p_i-q_j` and split the sums. In the first group factor the fixed origin price out of the inner sum. In the second group exchange the two indices before factoring out the destination price. The resulting totals are the prescribed row and column sums with opposite signs.
-/

def iCFrom {I J : Type} (e : I × J) : I ⊕ J :=
  Sum.inl e.1

def iCTo {I J : Type} (e : I × J) : I ⊕ J :=
  Sum.inr e.2

theorem iCTable {I J : Type} [Fintype I] [Fintype J]
    (x : I × J → ℝ) (p : I ⊕ J → ℝ) :
    iCWork iCFrom iCTo x p =
    (∑ i, (∑ j, x (i,j))*p (.inl i)) -
    (∑ j, (∑ i, x (i,j))*p (.inr j)) := by
  unfold iCWork
  rw [Fintype.sum_prod_type]
  simp only [iCFrom, iCTo, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]

/-!
The arc labels have a product type and the vertex labels a disjoint sum type. This keeps the two copies separate even for a square assignment table. The finite product summation lemma gives the row order, and commutation supplies the reversed order needed for the destination contribution.
-/

/-!
## 16.4 Integral margins as signed balances

Suppose the required row sums are integers $`r_i` and the column sums are integers $`s_j`. The table itself still has real entries. To use the general network result we need a single integer balance function on the combined vertex type, together with a price identity that holds for every choice of prices.

**Theorem.** Any table meeting the margin equations has integer balances given by $`r_i` at the origins and $`-s_j` at the destinations.

**Proof.** Fix an arbitrary price on the tagged vertex set. Apply the table identity. Substitute the row and column equations in the two groups of terms. The resulting expression is the sum of the origin prices times the required row amounts, less the sum of the destination prices times the required column amounts. Move the negative sign into each destination coefficient. The real embedding of an integer preserves negation. Combining the two tagged sums now gives the required price account with integer coefficients.
-/

theorem iCMargins {I J : Type}
    [Fintype I] [Fintype J] (x : I × J → ℝ)
    (r : I → ℤ) (s : J → ℤ)
    (R : ∀ i, ∑ j, x (i,j) = r i)
    (S : ∀ j, ∑ i, x (i,j) = s j) :
    iCIntegral iCFrom iCTo x
      (Sum.elim r (fun j => -s j)) := by
  intro p
  rw [iCTable, Fintype.sum_sum_type]
  simp only [R, S, Sum.elim_inl, Sum.elim_inr,
    Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    sub_eq_add_neg, mul_comm]

/-!
The single integer balance function is constructed by eliminating the two alternatives of a tagged vertex. The price equality on that type is split into two finite sums, one for each side. Coercion of the negative demand is handled before the signs and product order are aligned.
-/

/-!
## 16.5 Integral transportation vertices

**Theorem.** Let $`x` be a nonnegative real transportation table with integer row sums and integer column sums. If $`x` satisfies the midpoint vertex test for the directed origin-to-destination network, then every cell of $`x` has an integer value.

The theorem does not require that every supply or demand be positive. Zero cells remain in the rectangular indexing set. In particular the argument does not require choosing a specified number of positive basic cells in advance.

**Proof.** The signed balance formula for margins gives the integer balance test for $`x`. Nonnegativity and the vertex hypothesis imply rigidity by the common scaling argument. Apply the network integrality theorem with the two endpoint maps of the table. For an arbitrary cell its label is an arc, so the theorem supplies an integer witness for its amount. The argument applies to each cell in the same table. It asserts integrality at vertices, leaving fractional convex combinations of feasible tables possible.
-/

theorem iCTransport {I J : Type}
    [Fintype I] [Fintype J] (x : I × J → ℝ)
    (r : I → ℤ) (s : J → ℤ)
    (R : ∀ i, ∑ j, x (i,j) = r i)
    (S : ∀ j, ∑ i, x (i,j) = s j)
    (h : ∀ e, 0 ≤ x e)
    (v : iCVertex iCFrom iCTo x) (e : I × J) :
    ∃ z : ℤ, x e = z := by
  have b := iCMargins x r s R S
  have q := iCIndependent iCFrom iCTo x h v
  exact iCInteger iCFrom iCTo x _ b q e

/-!
The argument assembles three earlier results. The balance and rigidity hypotheses come from separate properties of the table. The resulting integer is produced for an arbitrary cell rather than by reducing a fixed array of example values. Neither the dimensions nor their relative sizes have been specified numerically.
-/

/-!
## 16.6 A four-cell exchange

Choose rows $`i,k` and columns $`j,l`. The signed rectangle direction has positive unit entries at $`(i,j)` and $`(k,l)` and negative unit entries at $`(i,l)` and $`(k,j)`, combining contributions by addition when labels coincide. Denote it by $`D`.

**Theorem.** For every choice of vertex prices the price account of $`D` vanishes. This statement does not require positive entries in a given table, since it tests the direction alone.

**Proof.** Expand $`D` into its four unit vectors. Linearity of the arc account separates the contributions with their respective signs. Denote origin and destination prices by $`p,q`. The resulting scalar is

$$`p_i-q_j+p_k-q_l-(p_i-q_l)-(p_k-q_j).`

Every price appears once with a positive sign and once with a negative sign, so the sum is zero. This is a direct check at all vertex prices, including those which measure the change in a single row or a single column.
-/

def iCRect {I J : Type} [DecidableEq I]
    [DecidableEq J] (i k : I) (j l : J) (e : I × J) :=
  iCPin (i,j) e + 1*(iCPin (k,l) e +
    (-1)*(iCPin (i,l) e + 1*iCPin (k,j) e))

theorem iCCycle {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (i k : I) (j l : J) (p : I ⊕ J → ℝ) :
    iCWork iCFrom iCTo (iCRect i k j l) p = 0 := by
  unfold iCRect
  rw [iCMix, iCMix, iCMix,
    iCArc, iCArc, iCArc, iCArc]
  simp only [iCFrom, iCTo]
  ring

/-!
The rectangle is written as nested linear combinations with coefficients one and minus one. This syntax matches the earlier linearity lemma, making the calculation a sequence of applications of that lemma and the unit arc identity. The resulting polynomial comparison is independent of the dimensions of the table.
-/

/-!
## 16.7 Detecting a nonvertex from a rectangle

**Exercise.** Let $`i\ne k` and $`j\ne l`. Suppose all four corresponding cells in a nonnegative transportation table are strictly positive. Prove that the table fails the midpoint vertex test. A useful feature of this criterion is that no other cells need to be inspected for possible exchanges.

**Solution.** Suppose instead the table satisfied the test. Its support would be rigid by the common scaling argument. The rectangle direction has zero price account by the preceding result. At a zero cell of the table none of the four distinguished labels can occur, since all four are strictly positive. Therefore every unit contribution to the rectangle vanishes there. Rigidity now forces the rectangle direction to vanish everywhere. Evaluate it at $`(i,j)`. Its own positive contribution is one, while all other contributions vanish by distinctness of the chosen rows and columns. This contradiction excludes the vertex test. Only one direction was needed to show its failure.
-/

theorem iCPositiveRect {I J : Type}
    [Fintype I] [Fintype J] (x : I × J → ℝ)
    (h : ∀ e, 0 ≤ x e) (i k : I) (j l : J)
    (a : i ≠ k) (b : j ≠ l)
    (p : 0 < x (i,j)) (q : 0 < x (k,l))
    (r : 0 < x (i,l)) (s : 0 < x (k,j)) :
    ¬ iCVertex iCFrom iCTo x := by
  classical
  intro v
  have z (e : I × J) (t : x e = 0) :
      iCRect i k j l e = 0 := by
    have ne (u : I × J) (w : 0 < x u) : u ≠ e := by
      intro eq
      rw [eq, t] at w
      exact (lt_irrefl 0) w
    simp [iCRect, iCPin, ne _ p, ne _ q,
      ne _ r, ne _ s]
  have f := iCIndependent iCFrom iCTo x h v
    (iCRect i k j l) z (iCCycle i k j l) (i,j)
  simp [iCRect, iCPin, a.symm, b.symm] at f

/-!
The four sign premises are used through one local implication. A strictly positive cell cannot equal a specified zero cell. This supplies the support condition for the rectangle direction. Only the final evaluation uses distinctness of rows and columns, preventing cancellation at the selected positive corner.
-/

/-!
# 17. Bipartite matching and vertex covers

Think of a transportation table in which a row represents a worker and a column represents a task. Some pairs may be forbidden, and a worker or a task may remain unmatched. A matching uses a zero-one table with every row and column sum at most one. Its fractional relaxation keeps nonnegativity and the same capacity bounds. The admissible pairs of the two vertex sets form a bipartite graph.

The interaction between matching and transport is developed further in Koperberg's [Couplings and Matchings](https://arxiv.org/abs/2202.02092). Here we construct upper bounds by charging endpoints, derive the necessary neighborhood condition for saturating all workers and show how an explicit cover can certify optimality even against fractional alternatives. In preparation for perfect assignment, we will also isolate the precise consequence of integrality on a single row with unit sum.
-/

/-!
## Plate Paying for a matching

The highlighted edges form a matching. The filled vertices indicate a candidate cover. Examine each edge to check that one of its endpoints is marked. Then look only at the matching and count how often a single marked vertex can be needed.

The diagram places two kinds of certificate on the same bipartite graph. An edge selection supplies a feasible value, while a vertex selection supplies an upper bound. This comparison is one reason the chapter spends time on the accounting identity before invoking an integrality argument.
-/

/-!
## 17.1 Charging both endpoints

For a table $`x` define its total value at edge prices $`c` by $`C(c,x)=\sum_{i,j}c_{ij}x_{ij}`. The positions of the table form the product of two finite types. Write $`r_i` and $`s_j` for its row and column sums.

**Theorem.** When $`c_{ij}=u_i+v_j` the value splits into two endpoint totals,

$$`C(c,x)=\sum_i r_i u_i+\sum_j s_jv_j.`

No positivity of prices or amounts is required.

**Proof.** Assign price $`u_i` to the origin tagged $`i` and price $`-v_j` to the destination tagged $`j`. The price difference across the arc is $`u_i-(-v_j)=u_i+v_j`. Commuting the real factors in the value sum therefore makes it the directed price account of the table. Apply the transportation identity. The destination term there is subtracted, but it contains the negative destination price. These two sign changes give the positive second sum displayed above.
-/

def iCCost {I J : Type} [Fintype I] [Fintype J]
    (c x : I × J → ℝ) := ∑ e, c e * x e

theorem iCPrice {I J : Type} [Fintype I] [Fintype J]
    (u : I → ℝ) (v : J → ℝ) (x : I × J → ℝ) :
    iCCost (fun e => u e.1 + v e.2) x =
      (∑ i, (∑ j, x (i,j))*u i) +
      (∑ j, (∑ i, x (i,j))*v j) := by
  let p : I ⊕ J → ℝ := Sum.elim u (fun j => -v j)
  calc
    _ = iCWork iCFrom iCTo x p := by
      apply Finset.sum_congr rfl
      intro e _
      simp [p, iCFrom, iCTo, mul_comm]
    _ = _ := by
      rw [iCTable]
      simp [p, Finset.sum_neg_distrib]

/-!
The price function lives on a disjoint sum of the two vertex types. The transformation of destination prices is explicit in its definition. Reusing the transportation identity avoids a second proof by exchanging double sums, and the final simplification accounts for both negative signs.
-/

/-!
## 17.2 Weak duality for a weighted matching

Assign rewards $`c_{ij}` and nonnegative endpoint charges $`u_i,v_j`. Consider a nonnegative table $`x` with each row and column sum at most one. For every positive cell require $`c_{ij}\le u_i+v_j`. This premise suffices for the given table. A common bound for all admissible tables can be obtained by checking it on every allowed pair.

**Theorem.** The matching reward satisfies

$$`C(c,x)\le\sum_i u_i+\sum_j v_j.`

**Proof.** At a positive cell multiply the price comparison by the nonnegative amount. At a zero cell both weighted contributions vanish regardless of the prices there. Adding gives an upper bound by the value at endpoint charges. Split that value by the preceding identity. In the first group, each row sum is at most one and its charge is nonnegative, so the term is at most the charge itself. The column argument is identical. Sum these two comparisons to obtain the claim.
-/

theorem iCCover {I J : Type} [Fintype I] [Fintype J]
    (c x : I × J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (h : ∀ e, 0 ≤ x e)
    (R : ∀ i, ∑ j, x (i,j) ≤ 1)
    (S : ∀ j, ∑ i, x (i,j) ≤ 1)
    (U : ∀ i, 0 ≤ u i) (V : ∀ j, 0 ≤ v j)
    (p : ∀ e, 0 < x e → c e ≤ u e.1 + v e.2) :
    iCCost c x ≤ (∑ i, u i) + ∑ j, v j := by
  calc
    _ ≤ iCCost (fun e => u e.1+v e.2) x := by
      apply Finset.sum_le_sum
      intro e _
      rcases (h e).eq_or_lt with z|z
      · simp [← z]
      · exact mul_le_mul_of_nonneg_right
          (p e z) (h e)
    _ ≤ _ := by
      rw [iCPrice]
      apply add_le_add
      · exact Finset.sum_le_sum (fun i _ =>
          mul_le_of_le_one_left (U i) (R i))
      · exact Finset.sum_le_sum (fun j _ =>
          mul_le_of_le_one_left (V j) (S j))

/-!
The premise on rewards is deliberately conditional on a positive coordinate. The proof splits each nonnegative cell into its zero and strictly positive cases. The upper bounds on row and column sums are used only after the endpoint identity, allowing signs of rewards to remain unrestricted.
-/

/-!
## 17.3 Equality by complementary conditions

An endpoint charge has no effect on the upper bound comparison for a partially used vertex if the charge itself is zero. We therefore express equality as a product condition, avoiding a separate case distinction for every vertex.

**Theorem.** Suppose $`x` is nonnegative. On every positive cell suppose $`c_{ij}=u_i+v_j`. Assume also $`r_i u_i=u_i` at each row and $`s_j v_j=v_j` at each column. Then $`C(c,x)=\sum_i u_i+\sum_j v_j`.

**Proof.** For each table position, compare its reward contribution to its contribution under endpoint pricing. If its amount is zero the contributions both vanish. If the amount is positive, the prices agree by hypothesis. Summation gives equality of the total values. Apply the endpoint identity to the second value. Its row terms are exactly $`r_i u_i`, and its column terms are $`s_j v_j`. The product conditions replace them by their respective charges, giving the asserted sum.
-/

theorem iCCoverTight {I J : Type}
    [Fintype I] [Fintype J] (c x : I × J → ℝ)
    (u : I → ℝ) (v : J → ℝ) (h : ∀ e, 0 ≤ x e)
    (p : ∀ e, 0 < x e → c e = u e.1 + v e.2)
    (R : ∀ i, (∑ j, x (i,j))*u i = u i)
    (S : ∀ j, (∑ i, x (i,j))*v j = v j) :
    iCCost c x = (∑ i, u i) + ∑ j, v j := by
  calc
    _ = iCCost (fun e => u e.1+v e.2) x := by
      apply Finset.sum_congr rfl
      intro e _
      rcases (h e).eq_or_lt with z|z
      · simp [← z]
      · simp [p e z]
    _ = _ := by
      rw [iCPrice]
      simp only [R, S]

/-!
The equality alone requires no global upper bound on charges or row usage. It checks a proposed pair of accounting totals. The conditions that make the price total an upper bound for a competitor enter the next argument through a separate application of weak duality.
-/

/-!
## 17.4 Comparing a matching with a cover

**Theorem.** Let $`x` be a feasible matching table whose reward equals a proposed total of nonnegative endpoint charges. For any other nonnegative table $`y` with row and column sums at most one and charges covering the reward on its positive cells, the reward of $`y` is at most that of $`x`.

The comparison concerns the value certificate. Feasibility of the candidate is checked separately, and the result applies in particular to a zero-one matching compared against a fractional table.

**Proof.** Invoke weak duality for the competitor $`y`. All of its positive cells satisfy the required price inequalities. Its row and column bounds, together with nonnegative charges, give $`C(c,y)\le\sum_i u_i+\sum_j v_j`. By the given value certificate the right side equals $`C(c,x)`. Replacing it by this value yields the claimed comparison. When the charges are indicators of selected endpoints and each allowed edge has reward one, the price test expresses coverage of those edges.
-/

theorem iCCoverWins {I J : Type}
    [Fintype I] [Fintype J] (c x y : I × J → ℝ)
    (u : I → ℝ) (v : J → ℝ)
    (cert : iCCost c x = (∑ i, u i) + ∑ j, v j)
    (h : ∀ e, 0 ≤ y e)
    (R : ∀ i, ∑ j, y (i,j) ≤ 1)
    (S : ∀ j, ∑ i, y (i,j) ≤ 1)
    (U : ∀ i, 0 ≤ u i) (V : ∀ j, 0 ≤ v j)
    (p : ∀ e, 0 < y e → c e ≤ u e.1 + v e.2) :
    iCCost c y ≤ iCCost c x := by
  calc
    _ ≤ (∑ i, u i) + ∑ j, v j :=
      iCCover c y u v h R S U V p
    _ = _ := cert.symm

/-!
Only the objective identity of the candidate is needed for the comparison of scalar values. This explains the more general formal signature. To certify a particular feasible matching one checks its matching conditions independently and may obtain the displayed identity from the complementary product conditions.
-/

/-!
## 17.5 Counting a saturated side

Before using covers to derive a neighborhood obstruction, compute the total reward when each edge pays one and every row is saturated. The column constraints will enter the obstruction later. Let $`|I|` denote the number of worker rows, counted regardless of how many positive entries each row contains.

**Theorem.** If $`\sum_j x_{ij}=1` for every worker $`i`, the value of the whole table at the constant reward one equals $`|I|`.

**Proof.** Expand the objective as a sum over the product of the worker and task sets. Each term is one times the amount in the corresponding cell, so the factor of one can be removed. Reorder the sum as an outer sum over workers and an inner sum over all their tasks. By assumption every inner sum is exactly one. The outer sum therefore counts one unit for each worker. Its value is the real embedding of the cardinality $`|I|`.
-/

theorem iCFullRows {I J : Type}
    [Fintype I] [Fintype J] (x : I × J → ℝ)
    (R : ∀ i, ∑ j, x (i,j) = 1) :
    iCCost (fun _ => 1) x = Fintype.card I := by
  unfold iCCost
  rw [Fintype.sum_prod_type]
  simp only [one_mul, R, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-!
The only input is the set of row identities. The product sum theorem makes every inner sum visible, so the row hypothesis can be used directly as a rewrite. Counting the repeated unit in the reals accounts for the coercion of the finite cardinality in the conclusion.
-/

/-!
## 17.6 The neighborhood obstruction

**Theorem.** Suppose a nonnegative table saturates all worker rows and uses at most one unit in each task column. Let $`P_i` and $`Q_j` be zero-one indicators of chosen workers and tasks. Suppose a positive cell in a chosen row can occur only in a chosen column. Then $`\sum_i P_i\le\sum_j Q_j`.

**Proof.** Use reward one on every cell and charges $`1-P_i` on workers and $`Q_j` on tasks. They are nonnegative. At a positive cell in an unchosen row the worker charge already covers the reward. In a chosen row the hypothesis forces the task charge to be one. Hence the price test holds on every positive cell. The preceding counting theorem gives total reward $`|I|`, while the cover bound gives at most $`|I|-\sum_i P_i+\sum_j Q_j`. Cancel the common cardinality and rearrange. This proves the necessary neighborhood inequality even for fractional tables.
-/

theorem iCHall {I J : Type} [Fintype I] [Fintype J]
    (x : I × J → ℝ) (P : I → ℝ) (Q : J → ℝ)
    (h : ∀ e, 0 ≤ x e)
    (R : ∀ i, ∑ j, x (i,j) = 1)
    (S : ∀ j, ∑ i, x (i,j) ≤ 1)
    (U : ∀ i, P i = 0 ∨ P i = 1)
    (V : ∀ j, Q j = 0 ∨ Q j = 1)
    (H : ∀ e : I × J, 0 < x e →
      P e.1 = 1 → Q e.2 = 1) :
    ∑ i, P i ≤ ∑ j, Q j := by
  have p (i : I) : 0 ≤ 1-P i := by
    rcases U i with t|t <;> linarith
  have q (j : J) : 0 ≤ Q j := by
    rcases V j with t|t <;> linarith
  have r (e : I × J) (z : 0 < x e) :
      1 ≤ 1-P e.1+Q e.2 := by
    rcases U e.1 with t|t
    · linarith [q e.2]
    · linarith [H e z t]
  have f := iCCover (fun _ => 1) x
    (fun i => 1-P i) Q h (fun i => (R i).le) S p q r
  rw [iCFullRows x R, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at f
  linarith

/-!
The two indicator functions are real-valued to let the proof use the same price comparison as for weighted matching. The conclusion is the necessary inequality for any pair of indicator sets satisfying the stated neighborhood containment. It does not assert the converse of Hall's theorem.
-/

/-!
## 17.7 What remains after a unit entry?

**Exercise.** Suppose a finite vector $`x` is nonnegative and has sum one. If some coordinate $`j` equals one, show that every other coordinate $`k\ne j` vanishes. The vector may be a row or a column of a fractional matching table. Do not assume integrality of its other entries.

**Solution.** Compare the full sum to the sum over the two distinct indices $`j,k`. Removing the other nonnegative terms cannot increase a sum. The shorter sum is $`x_j+x_k`, since the two indices are distinct. The first term already equals the entire total, so the comparison gives $`1+x_k\le1`. Thus $`x_k\le0`. The original sign hypothesis also gives $`0\le x_k`, and equality follows. The argument applies independently to each remaining coordinate. In the next chapter the same observation applied to columns will prevent two assigned workers from selecting a common task.
-/

theorem iCOnly {I : Type} [Fintype I]
    (x : I → ℝ) (h : ∀ i, 0 ≤ x i)
    (s : ∑ i, x i = 1) (j k : I)
    (u : x j = 1) (ne : k ≠ j) : x k = 0 := by
  classical
  have a : (∑ i ∈ ({k,j} : Finset I), x i) ≤
      ∑ i, x i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _)
    intro i _ _
    exact h i
  rw [Finset.sum_pair ne, s, u] at a
  exact le_antisymm (by linarith) (h k)

/-!
Introducing a two-element finite set requires decidable equality, supplied locally. The subset comparison uses nonnegativity exactly at omitted indices. The distinctness hypothesis is then needed to evaluate the pair sum without merging its two labels. The lower bound for the selected remaining entry completes the equality.
-/

/-!
# 18. Assignment prices and integral optima

An assignment planner has a cost for giving each worker each job. Fractional hours fit easily into a linear relaxation, yet the requested output is a complete roster with one worker per job. Two questions now come apart. What prevents a fractional vertex? How can the planner convince an auditor that the submitted roster has minimum cost?

The classical setting of Kuhn's [The Hungarian method for the assignment problem](https://onlinelibrary.wiley.com/doi/pdf/10.1002/nav.3800020109) provides a useful setting for both questions. We work in the minimization convention. The transportation result determines which entries can occur at a vertex. Row and column prices then give a checkable lower bound that applies to every fractional table. A matching set of tight cells will certify a minimizing roster whenever it is supplied. We concentrate on the geometry and verification of a solution, leaving the search for suitable prices outside the chapter.
-/

/-!
## Plate Reading a price table

Think of each square as one possible assignment. Its color indicates whether the cost equals a proposed sum of two prices or exceeds it. The circles indicate one choice in each row and column.

The picture separates two checks. Every pair must pass the price inequality, including pairs unused by the plan. On each selected pair, equality permits the two accounts to close without slack. Read the argument in the chapter before interpreting the marks as a complete certificate. The price convention here is for cost minimization.
-/

/-!
## 18.1 Finding a unit in a row

**Theorem.** Let $`x` be a nonnegative real vector on a finite set with sum one. Suppose every coordinate equals the real image of some integer. Then there exists an index $`i` with $`x_i=1`.

This is the point at which integrality becomes a selection rule. An integral shipment row of total three might send one unit to each of three destinations. A row of total one cannot support that interpretation.

**Proof.** Suppose there were no such index. Fix any $`i`. Nonnegativity of all remaining entries gives $`x_i\leq\sum_j x_j=1`. Take an integer $`z` representing $`x_i`. The bounds transfer to $`0\leq z\leq1`. If $`z=1` its real image is one, contrary to the assumption. The only remaining integer in this interval is zero. Thus every entry vanishes. Summation would give $`0=1`, a contradiction. The reasoning also covers the empty index set, where the required sum condition is itself impossible.
-/

theorem iCFind {I : Type} [Fintype I]
    (x : I → ℝ) (h : ∀ i, 0 ≤ x i)
    (s : ∑ i, x i = 1)
    (H : ∀ i, ∃ z : ℤ, x i = z) :
    ∃ i, x i = 1 := by
  by_contra hn
  have zero (i : I) : x i = 0 := by
    have u := Finset.single_le_sum (f := x)
      (fun j _ => h j) (Finset.mem_univ i)
    obtain ⟨z,hz⟩ := H i
    have l := h i
    rw [s, hz] at u
    rw [hz] at l
    have a : 0 ≤ z := by exact_mod_cast l
    have b : z ≤ 1 := by exact_mod_cast u
    have c : z ≠ 1 := by
      intro p
      exact hn ⟨i, by simp [hz,p]⟩
    have zz : z = 0 := by omega
    simp [hz,zz]
  simp [zero] at s

/-!
The proof switches numerical types only for the bounded integer argument. The finite sum inequality takes place over the reals, where the shipment table was originally defined. Exact casts transfer both inequalities to the integer witness. The last simplification acts on the full sum after pointwise vanishing has been established.
-/

/-!
## 18.2 Collision of selected jobs

**Theorem.** Consider a nonnegative square table on a finite index set $`I` whose columns all sum to one. Suppose $`f:I\to I` picks a unit entry in each row, so $`x_{i,f(i)}=1` for every $`i`. Then $`f` is bijective.

The choice in a single row could have been made without looking at the other rows. The capacity of each column enforces coordination among all those choices. No further row sum assumption is required for this conclusion about the map.

**Proof.** Suppose $`f(i)=f(j)` while $`i\ne j`. Consider the column numbered $`f(i)`. Its total is one and row $`i` already contributes one. The earlier two-entry comparison implies that row $`j` contributes zero to this column. But its contribution equals $`x_{j,f(j)}=1` by the collision and the hypothesis on the selections. This contradiction proves injectivity. An injective self-map of a finite set is surjective by finite cardinality, giving bijectivity.
-/

theorem iCSelect {I : Type} [Fintype I]
    (x : I × I → ℝ) (h : ∀ e, 0 ≤ x e)
    (S : ∀ j, ∑ i, x (i,j) = 1)
    (f : I → I) (u : ∀ i, x (i,f i) = 1) :
    Function.Bijective f := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  by_contra ne
  have a : x (j, f i) = 0 :=
    iCOnly (fun k => x (k,f i)) (fun k => h _)
      (S (f i)) i j (u i) (Ne.symm ne)
  rw [eq, u] at a
  exact one_ne_zero a

/-!
Fixing the second coordinate turns the two-dimensional table into exactly the vector expected by the previous exercise. Reversing the inequality of indices puts the second row in the role of the unselected entry. The finite self-map lemma then upgrades the result without introducing an enumeration of the jobs.
-/

/-!
## 18.3 Every assignment vertex is a roster

**Theorem.** Let $`x` be a nonnegative square real table whose row and column sums are all one. Assume the midpoint vertex test for the transportation network. There is a permutation $`\sigma` with $`x_{i,\sigma(i)}=1` for all $`i` and $`x_{ij}=0` whenever $`j\ne\sigma(i)`.

This identifies the discrete structure of an arbitrary vertex. In particular the argument does not require identifying an objective that singles out the given table.

**Proof.** Supply the constant integer one as both margin functions in the transportation integrality theorem. Its real image is one, so the given equalities verify the required margins. Each entry therefore has an integer witness. In each row the previous selection argument produces a unit entry. Choose one such column per row and collect the choices into a function. The column totals make that function bijective by the collision argument. Regard it as a permutation. Within any fixed row the unit entry exhausts the sum, so the two-entry comparison forces every other entry to vanish.
-/

theorem iCRoster {I : Type} [Fintype I]
    (x : I × I → ℝ) (h : ∀ e, 0 ≤ x e)
    (R : ∀ i, ∑ j, x (i,j) = 1)
    (S : ∀ j, ∑ i, x (i,j) = 1)
    (v : iCVertex iCFrom iCTo x) :
    ∃ σ : Equiv.Perm I, (∀ i, x (i,σ i) = 1) ∧
      ∀ i j, j ≠ σ i → x (i,j) = 0 := by
  have z := iCTransport x (fun _ => 1)
    (fun _ => 1) (by simpa using R)
    (by simpa using S) h v
  have a (i : I) : ∃ j, x (i,j) = 1 :=
    iCFind (fun k => x (i,k)) (fun k => h _)
      (R i) (fun k => z (i,k))
  let f := fun i => Classical.choose (a i)
  have u : ∀ i, x (i,f i) = 1 :=
    fun i => Classical.choose_spec (a i)
  refine ⟨Equiv.ofBijective f (iCSelect x h S f u),
    u, ?_⟩
  intro i j ne
  exact iCOnly (fun k => x (i,k)) (fun k => h _)
    (R i) (f i) j (u i) ne

/-!
The proof constructs a permutation object, retaining its inverse laws through the bijection constructor. Its forward map is definitionally the chosen function, so the unit-entry proof can be reused directly. The final application of the two-entry comparison concerns a row, switching the varying coordinate from the earlier column argument.
-/

/-!
## 18.4 Building a feasible table from a permutation

**Theorem.** Given a permutation $`\sigma` of a finite set, put $`P^\sigma_{ij}=1` when $`\sigma(i)=j` and put $`P^\sigma_{ij}=0` otherwise. Then all entries are nonnegative and every row and column has sum one.

A roster may arrive as a list of assigned jobs in worker order. To compare its cost with a fractional alternative we need to read that same object as a table satisfying the continuous constraints. This construction supplies the conversion directly.

**Proof.** Every entry is either zero or one, so it has the required sign. Fix row $`i`. Its defining equality tests whether the varying column is the particular value $`\sigma(i)`. The sum of this indicator over all columns is one. Fix instead column $`j`. The permutation identity $`\sigma(i)=j` is equivalent to $`i=\sigma^{-1}(j)`. Thus the column is again an indicator of a single specified index and its sum is one. Both calculations use the full finite index set.
-/

def iCSchedule {I : Type} [DecidableEq I]
    (σ : Equiv.Perm I) (e : I × I) :=
  iCPin (σ e.1) e.2

theorem iCFeasible {I : Type} [Fintype I]
    [DecidableEq I] (σ : Equiv.Perm I) :
    (∀ e, 0 ≤ iCSchedule σ e) ∧
    (∀ i, ∑ j, iCSchedule σ (i,j) = 1) ∧
    (∀ j, ∑ i, iCSchedule σ (i,j) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    unfold iCSchedule iCPin
    split <;> norm_num
  · intro i
    simp [iCSchedule, iCPin]
  · intro j
    simp [iCSchedule, iCPin,
      ← Equiv.eq_symm_apply]

/-!
The same indicator that represented a unit of supply now encodes a chosen cell. Decidable equality enables the table definition. The inverse-map equivalence in the column calculation places the variable index on its own, allowing the finite sum simplifier to locate the unique contributing row just as it located the column.
-/

/-!
## 18.5 Prices below costs

**Theorem.** Suppose $`x` is nonnegative with unit row and column sums and $`c` is an arbitrary real cost array of the same square shape. Let real numbers $`u_i,v_j` satisfy $`u_i+v_j\leq c_{ij}` for every pair. Then

$$` \sum_i u_i+\sum_j v_j\leq \sum_{ij}c_{ij}x_{ij}. `

A price may be negative. In the matching bound the upper capacities needed nonnegative prices to control unused capacity. Here each margin is an equality. This change allows a different interpretation of the endpoint charges.

**Proof.** Multiply the price inequality in each cell by its shipment. Nonnegativity ensures that the ordering is preserved. Summing gives an upper estimate on the total endpoint charge by the actual cost. Use the price identity to express that charge as the row sums weighted by $`u` plus the column sums weighted by $`v`. Every factor supplied by a margin equals one. Removing these factors gives the claimed bound without requiring any sign condition on either price vector.
-/

theorem iCLower {I : Type} [Fintype I]
    (c x : I × I → ℝ) (u v : I → ℝ)
    (L : ∀ i j, u i + v j ≤ c (i,j))
    (h : ∀ e, 0 ≤ x e)
    (R : ∀ i, ∑ j, x (i,j) = 1)
    (S : ∀ j, ∑ i, x (i,j) = 1) :
    (∑ i, u i) + (∑ j, v j) ≤ iCCost c x := by
  have a := iCPrice u v x
  simp only [R, S, one_mul] at a
  rw [← a]
  apply Finset.sum_le_sum
  rintro ⟨i,j⟩ _
  exact mul_le_mul_of_nonneg_right (L i j) (h _)

/-!
The proof rewrites the lower bound into a sum over exactly the same index type as the objective. Destructuring a product label exposes the two coordinates expected by the price inequalities. Nonnegativity enters in the last step through a single multiplication lemma, applied within the sum comparison.
-/

/-!
## 18.6 Certifying an integral optimum

**Theorem.** Suppose $`u_i+v_j\leq c_{ij}` for every cell and a permutation $`\sigma` satisfies $`u_i+v_{\sigma(i)}=c_{i,\sigma(i)}` in each row. The roster table $`P^\sigma` costs at most as much as any nonnegative table $`x` with unit margins.

This is a certificate for a particular integral optimum even when fractional alternatives are admitted. The hypotheses request just the price inequalities and a tight assignment, with no assumption about the location of an optimum of the relaxation.

**Proof.** Compare the summands for the roster under the given costs and under the endpoint charges. In a selected cell both rates agree by tightness. In an unselected cell the entry vanishes, making both contributions zero. Consequently the two sums agree. The roster has unit margins, so the charge identity evaluates its cost as the sum of the two price totals. That same number is a lower bound on the cost of $`x` by the price inequality theorem. This proves the comparison for every such alternative.
-/

theorem iCOptimal {I : Type} [Fintype I]
    [DecidableEq I] (c x : I × I → ℝ)
    (u v : I → ℝ) (σ : Equiv.Perm I)
    (L : ∀ i j, u i + v j ≤ c (i,j))
    (T : ∀ i, u i + v (σ i) = c (i,σ i))
    (h : ∀ e, 0 ≤ x e)
    (R : ∀ i, ∑ j, x (i,j) = 1)
    (S : ∀ j, ∑ i, x (i,j) = 1) :
    iCCost c (iCSchedule σ) ≤ iCCost c x := by
  obtain ⟨_, A, B⟩ := iCFeasible σ
  calc
    _ = iCCost (fun e => u e.1 + v e.2)
        (iCSchedule σ) := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ _
      by_cases t : σ i = j
      · subst j
        simp [T]
      · simp [iCSchedule, iCPin, t]
    _ = (∑ i, u i) + (∑ j, v j) := by
      rw [iCPrice]
      simp only [A, B, one_mul]
    _ ≤ _ := iCLower c x u v L h R S

/-!
The first equality is pointwise on the product type. The selected branch substitutes the column index before applying tightness, while the other branch simplifies the indicator to zero. The middle equality consumes only the margins of the roster. The alternative table and its feasibility data enter through the last inequality.
-/

/-!
## 18.7 Changing the cost baseline

**Exercise.** Two square real tables $`x,y` have equal row totals at each row and equal column totals at each column. For arbitrary vectors $`u,v`, replace the cost $`c_{ij}` by $`c'_{ij}=c_{ij}+(u_i+v_j)`. Prove that the difference in costs between the tables is unchanged. No integrality or sign condition is imposed.

The exercise concerns a common preprocessing operation in assignment. If the same offset is charged for every use of a particular job, it should disappear from comparisons whenever both allocations fill that job to exactly the same extent.

**Solution.** For a general table $`z` distribute the product of the modified rate and $`z_{ij}` into the old term and the endpoint charge. Sum this expansion. Apply the price identity separately to the extra costs for $`x` and $`y`. Their row terms agree because all row totals agree, and their column terms agree for the analogous reason. Subtract the two expanded costs. The two copies of the extra charge cancel.
-/

theorem iCShift {I : Type} [Fintype I]
    (c x y : I × I → ℝ) (u v : I → ℝ)
    (R : ∀ i, ∑ j, x (i,j) = ∑ j, y (i,j))
    (S : ∀ j, ∑ i, x (i,j) = ∑ i, y (i,j)) :
    let a := fun e => c e + (u e.1 + v e.2)
    iCCost a x - iCCost a y =
      iCCost c x - iCCost c y := by
  let p : I × I → ℝ := fun e => u e.1 + v e.2
  have H (z : I × I → ℝ) :
      iCCost (fun e => c e + p e) z =
      iCCost c z + iCCost p z := by
    unfold iCCost
    simp only [add_mul, Finset.sum_add_distrib]
  have a : iCCost p x = iCCost p y := by
    unfold p
    rw [iCPrice, iCPrice]
    simp only [R, S]
  change iCCost (fun e => c e + p e) x -
    iCCost (fun e => c e + p e) y = _
  rw [H, H, a]
  ring

/-!
The auxiliary identity distributes shifted costs for an arbitrary table. It can therefore be reused twice without duplicating any summation work. A second local equality is where the hypotheses enter. Once the common charge has been exposed, the remaining polynomial identity expresses cancellation in the real numbers.
-/

/-!
# 19. Paying for an objective

A factory reports a profit and a table of resource prices. To check the claim, ask two questions. Does an actual plan earn the stated amount? Can the prices pay for the profit of every plan using the same resources? A yes to the second question gives an upper bound. Agreement between that bound and the first answer certifies optimality.

The rules below are a small mathematical counterpart of the linear inferences in [Verifying Integer Programming Results](https://arxiv.org/abs/1611.08832). We work with an arbitrary type of plans, so a row can measure consumption directly. The familiar matrix representation appears when these functions are linear. We use a finite number of rows and real prices. The proofs need no existence theorem for optimal prices. A proposed table may fail, and separating that failure from the quality of the proposed plan is the point of the exercise.
-/

/-!
## Plate A bill split by resource

The two horizontal rows are the resource limits in the blending problem. Their unit prices appear in the first column. Multiplying each capacity by its price gives the two contributions to the upper estimate.

Check the coefficients down the columns as well as the numbers across the rows. The price table needs to reproduce the reward per unit of each product. A plan that also exhausts both resources then has a chance to match the resulting bound. The exercise asks which amounts can do this simultaneously.
-/

/-!
## 19.1 A finite portfolio of rows

Write $`r_i(x)` for a row activity and $`b_i` for its limit. The plan type $`X` can include integrality in its definition. Use indices $`i` in a finite type $`I` and weights $`w_i`. Denote a weighted sum of entries $`v_i` by $`W_w(v)`.

**Theorem.** If $`r_i(x)\le b_i` and $`w_i\ge0` for every row, then

$$`W_w(r(x))\le W_w(b).`

**Proof.** Fix a row. Its deficit relative to capacity is nonnegative. Multiplication by its price preserves the order, so the charged activity is at most the charged capacity. Both sums are over the same finite set, hence addition preserves the comparison. A zero price discards a row without any test for strict slack. With no rows, the two totals are both zero. Negative prices would reverse the individual comparison, which explains the sign condition.
-/

def iDPay {I : Type} [Fintype I]
    (w v : I → ℝ) : ℝ := ∑ i, w i * v i

def iDFit {I X : Type} (r : I → X → ℝ)
    (b : I → ℝ) (x : X) : Prop :=
  ∀ i, r i x ≤ b i

theorem iDPortfolio {I X : Type} [Fintype I]
    (r : I → X → ℝ) (b w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : X)
    (hx : iDFit r b x) :
    iDPay w (fun i => r i x) ≤ iDPay w b := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (hx i) (hw i)

/-!
The feasibility predicate makes sense for any index type. Finiteness becomes necessary only when we add the payments. Applying the sum comparison exposes one index at a time. The proof uses the supplied price at that very index, keeping the link between a bound and the row it prices.
-/

/-!
## 19.2 Weak duality with a constant

Suppose the objective includes revenue unrelated to resource use. Allow a fixed credit $`a` and require a price comparison on the domain of plans. The comparison can be proved through coefficient inequalities, or it can come from the definition of the plan itself.

**Theorem.** For nonnegative prices, if $`f(z)\le a+W_w(r(z))` for every plan $`z`, then every feasible $`x` satisfies $`f(x)\le a+W_w(b)`.

**Proof.** Instantiate the comparison at the particular feasible plan under review. Its right side still depends on that plan. Replace the weighted activity by the weighted capacity using the portfolio inequality. Adding the same constant on the two sides preserves order. Transitivity removes the plan from the right side entirely. This argument places no sign condition on the credit, so a fixed cost can enter as a negative credit.
-/

theorem iDWeak {I X : Type} [Fintype I]
    (r : I → X → ℝ) (b w : I → ℝ)
    (f : X → ℝ) (a : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ z, f z ≤
      a + iDPay w (fun i => r i z))
    (x : X) (hx : iDFit r b x) :
    f x ≤ a + iDPay w b :=
  (pay x).trans (add_le_add_right
    (iDPortfolio r b w hw x hx) a)

/-!
An arbitrary objective is allowed because a separate argument must supply its comparison with activity. That premise has a different right side from the requested conclusion. In particular, it can be tested on plans that would violate the capacity constraints, while the result only concerns plans passing those constraints.
-/

/-!
## 19.3 Reading the duality gap

A bound loses information twice. The posted prices can overpay for the objective at the current plan. In addition, some of the capacity being priced may go unused.

**Theorem.** At any plan, the difference between the upper estimate and the achieved objective has the exact decomposition

$$`a+W_w(b)-f(x)=d+W_w(b-r(x)),`

where $`d=a+W_w(r(x))-f(x)`. No feasibility or sign convention is required for this identity.

**Proof.** Distribute each price over the difference of the limit and the activity. Subtracting the two resulting sums gives the weighted slack. Insert it on the right of the proposed equality. The two copies of the weighted activity appear there with opposite signs and cancel. What survives is the constant plus the capacity payment less the achieved value. Calling the summands losses requires the sign and feasibility hypotheses from the preceding result.
-/

theorem iDGap {I : Type} [Fintype I]
    (b w v : I → ℝ) (a profit : ℝ) :
    a + iDPay w b - profit =
    (a + iDPay w v - profit) +
      iDPay w (fun i => b i - v i) := by
  unfold iDPay
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-!
The theorem takes the activity vector and the achieved profit as data. This avoids carrying a plan variable through a purely algebraic calculation. To use it with a specific plan, specialize the vector to its row activities. The two finite sums exposed by distribution then match exactly.
-/

/-!
## 19.4 Pricing a single unused resource

A large gap may be hard to diagnose from totals alone. A single row can explain part of it. Write $`v_i` for the activity of the plan being checked and $`p` for its profit.

**Theorem.** Suppose $`v_i\le b_i` and $`w_i\ge0` for all $`i`, and $`p\le a+W_w(v)`. For each row $`j`,

$$`w_j(b_j-v_j)\le a+W_w(b)-p.`

**Proof.** The price of every unused unit is nonnegative. Thus the contribution of the chosen row is at most the total payment for slack. The remaining term in the gap decomposition is the difference between the price estimate of this plan and the profit. By assumption it too is nonnegative. Adding that term to the total slack payment cannot decrease it. The resulting sum is the desired gap.
-/

theorem iDOneSlack {I : Type} [Fintype I]
    (b w v : I → ℝ) (a p : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, v i ≤ b i)
    (hp : p ≤ a + iDPay w v) (j : I) :
    w j * (b j-v j) ≤ a + iDPay w b - p := by
  rw [iDGap b w v]
  have s : w j * (b j-v j) ≤
      iDPay w (fun i => b i - v i) := by
    unfold iDPay
    exact Finset.single_le_sum
      (f := fun i => w i * (b i - v i))
      (fun i _ => mul_nonneg (hw i)
        (sub_nonneg.mpr (hv i))) (Finset.mem_univ j)
  linarith

/-!
The witness of membership in the summation range matters. Here the range contains every index, and the parameter $`j` supplies the required witness even though the type was allowed to be empty in previous statements. The arithmetic step combines the aggregate comparison with the price estimate.
-/

/-!
## 19.5 When a positive price forces equality

Complementary slackness is useful for reviewing a purported optimum. A positive price attached to surplus capacity should draw attention when a submitted certificate claims exact agreement.

**Theorem.** Under the preceding hypotheses, assume the achieved profit equals $`a+W_w(b)`. Then every row $`j` with $`w_j>0` has $`v_j=b_j`.

**Proof.** Choose such a row. The previous inequality bounds its weighted slack by the total gap, which is zero here. Feasibility rules out activity above the bound. If the activity were strictly below the bound, the difference would be positive, and multiplication by the positive price would give a strictly positive weighted slack. That contradicts the gap estimate. Only equality remains. A zero price would remove the strictness needed for the contradiction.
-/

theorem iDTight {I : Type} [Fintype I]
    (b w v : I → ℝ) (a p : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, v i ≤ b i)
    (hp : p ≤ a + iDPay w v)
    (hit : p = a + iDPay w b)
    (j : I) (pos : 0 < w j) : v j = b j := by
  have s := iDOneSlack b w v a p hw hv hp j
  apply le_antisymm (hv j)
  by_contra h
  have q := mul_pos pos (sub_pos.mpr (lt_of_not_ge h))
  linarith

/-!
Only one direction of equality needs a new argument. The first comes directly from feasibility. The negation of the other direction gives a strict inequality over the reals. Lean uses that strict statement to derive a positive product before combining it with the numerical gap.
-/

/-!
## 19.6 Certifying inconsistency by prices

Resource limits can conflict with a compulsory service obligation, independently of the objective. Suppose the allowed plan type already enforces that obligation. Prices can prove that the available resources would cost too little to support service.

**Theorem.** Let prices be nonnegative. If every plan has priced activity at least $`L` and $`W_w(b)<L`, no feasible plan exists.

**Proof.** Assume there is a feasible plan. Its aggregate activity payment is at least the required minimum by the universal premise. Feasibility also gives an upper bound by the capacity payment. Combining the two comparisons puts the minimum below or at the capacity payment. This conflicts with strict separation. If the capacity payment merely equalled the minimum, the argument would give no contradiction. The certificate is one sufficient way to show infeasibility.
-/

theorem iDConflict {I X : Type} [Fintype I]
    (r : I → X → ℝ) (b w : I → ℝ) (L : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (req : ∀ x, L ≤ iDPay w (fun i => r i x))
    (small : iDPay w b < L) :
    ¬ ∃ x, iDFit r b x := by
  rintro ⟨x, hx⟩
  exact (not_le.mpr small)
    ((req x).trans (iDPortfolio r b w hw x hx))

/-!
The plan type may include a requirement that is awkward to express with the priced rows alone. The certificate separates that requirement from the capacities. The proof takes apart an alleged feasible witness and uses both parts. No assumption of an inhabited plan type is necessary.
-/

/-!
## 19.7 Two prices in a blending plant

**Exercise.** A plan uses nonnegative real amounts $`x,y` of two products. Its resource restrictions are $`3x+y\le11` and $`x+2y\le7`. The reward is $`7x+4y`. Find prices proving a reward ceiling, and recover both amounts if the ceiling is attained.

**Solution.** The prices two and one pay for exactly the objective, since adding twice the first row to the second makes the coefficients seven and four. Their total capacity payment is $`29`. If the plan earns that amount, both rows must be tight. Otherwise their positively weighted sum would be strictly below its ceiling. Solving the active equations gives $`x=3` and $`y=2`. Conversely these amounts are nonnegative, use capacities eleven and seven exactly, and earn $`29`. Thus the same plan certifies attainment when amounts must be integers.
-/

theorem iDBlend (x y : ℝ)
    (h : 3*x+y ≤ 11) (k : x+2*y ≤ 7) :
    (7*x+4*y ≤ 29 ∧
      (7*x+4*y = 29 ↔ x = 3 ∧ y = 2)) ∧
    ((0:ℝ) ≤ 3 ∧ (0:ℝ) ≤ 2 ∧
      (3:ℝ)*3+2 ≤ 11 ∧ (3:ℝ)+2*2 ≤ 7 ∧
      (7:ℝ)*3+4*2 = 29) := by
  constructor
  · refine ⟨by linarith, ?_⟩
    constructor
    · intro e
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      norm_num
  · norm_num

/-!
The ceiling and the equality test hold even for signed amounts. The concrete witness is checked separately, including its nonnegative signs. Linear arithmetic proves the reverse inference from a tight objective to each of the two coordinates. The forward evaluation uses direct substitution.
-/

/-!
# 20. What a reduced cost rules out

A production plan worth $`L` is in hand. The best upper bound from a relaxation is $`U`. Is every machine still a plausible part of an improving plan? Some decisions spend a portion of the difference before any other cost is counted. A certificate that prices this expense can exclude such decisions.

We use maximization throughout. A nonnegative penalty represents the loss relative to an upper estimate. In a minimization model the usual direction of the comparison changes. For an example of the role of objective information in more general settings, see the reduced cost discussion in [A Framework for Solving Mixed-Integer Semidefinite Programs](https://optimization-online.org/wp-content/uploads/2016/04/5394.pdf). The elementary conclusions here are sensitive to the distinction between beating an incumbent and tying it. In particular a safe restriction for finding one optimum can discard information about other optimal solutions.
-/

/-!
## Plate Where a tie can survive

The horizontal interval has endpoints at the incumbent reward and the relaxation ceiling. Each lower row measures a penalty backwards from the ceiling. Its left endpoint indicates what remains of the upper estimate after the decision is charged.

A penalty that consumes the entire interval still allows a tie. A larger penalty moves the adjusted ceiling below the incumbent. The chapter formalizes these as distinct exclusion rules. Keep track of whether the goal is to retain one optimum, all maximizers, or only candidates that could improve the known reward.
-/

/-!
## 20.1 From a price surplus to a penalty

Index activities by $`i` and write $`p_i` for resource cost and $`c_i` for reward per unit. Assume all quantities $`x_i` are nonnegative. The cost of the plan at the stated prices is at most $`U`.

**Theorem.** If $`c_i\le p_i` for every activity, then for each $`j`,

$$`W_c(x)+(p_j-c_j)x_j\le U.`

**Proof.** Subtract total reward from the total resource payment. After distributing subtraction across the sum, the difference is the sum of individual price surpluses times quantities. Every term is nonnegative. Keeping the term of activity $`j` gives a lower bound on this difference. Move the reward back to the left and replace the resource payment by the common ceiling. The resulting inequality charges the chosen activity even when other activities earn their full resource cost.
-/

theorem iDPenalty {I : Type} [Fintype I]
    (c p x : I → ℝ) (U : ℝ)
    (h : ∀ i, c i ≤ p i)
    (s : ∀ i, 0 ≤ x i) (b : iDPay p x ≤ U)
    (j : I) :
    iDPay c x + (p j - c j) * x j ≤ U := by
  have t : (p j-c j)*x j ≤
      ∑ i, (p i-c i)*x i :=
    Finset.single_le_sum
      (f := fun i => (p i-c i)*x i)
      (fun i _ => mul_nonneg
        (sub_nonneg.mpr (h i)) (s i))
      (Finset.mem_univ j)
  simp only [sub_mul, Finset.sum_sub_distrib] at t
  unfold iDPay at *
  linarith

/-!
The capacity estimate concerns resource expenditure, while the conclusion concerns actual reward and the cost of one decision. Keeping those two coefficient vectors separate prevents a circular estimate. In a matrix model the first vector can be computed from the prices of all rows containing the activity.
-/

/-!
## 20.2 Strict exclusion at a lower bound

Write $`z` for the level of an integer activity above its lower bound. Suppose the activity is represented in real units with the explicit alternative $`z=0` or $`z\ge1`. Let $`v` denote the reward and $`d` the penalty per unit.

**Theorem.** If $`d\ge0`, $`v+dz\le U`, $`v\ge L` and $`U-L<d`, then $`z=0`.

**Proof.** The zero alternative is already the desired conclusion. In the other case nonnegativity gives $`dz\ge d`. The penalty certificate then bounds reward by $`U-d`, strictly smaller than $`L`. That contradicts the assumed performance. The unit separation is essential because a positive quantity much smaller than one can have a penalty below the gap. The conclusion concerns any plan meeting the threshold and hence includes plans that tie it exactly.
-/

theorem iDFix (v z d U L : ℝ)
    (domain : z = 0 ∨ 1 ≤ z)
    (sign : 0 ≤ d) (bound : v+d*z ≤ U)
    (keep : L ≤ v) (gap : U-L < d) :
    z = 0 := by
  rcases domain with h | h
  · exact h
  · have c := mul_le_mul_of_nonneg_left h sign
    linarith

/-!
An explicit alternative is convenient for a real relaxation model with selected integer variables. For a binary variable the second alternative is immediate at value one. The proof also applies to minimum batch sizes measured in whole batches, even if there is no finite upper bound on the count.
-/

/-!
## 20.3 What happens on the boundary

At equality between the penalty and the gap, a decision can consume the entire available difference. A common use of this observation is to restrict a search for a strictly better solution.

**Theorem.** Suppose $`z=0` or $`z\ge1`, $`d\ge0`, $`v+dz\le U` and $`U-L\le d`. If $`v>L`, then $`z=0`.

**Proof.** Use the actual reward as the threshold in the previous theorem. This choice makes the retention test an equality. The old weak inequality for the gap now becomes strict, because subtracting the larger reward reduces the gap by a strictly positive amount. The remaining hypotheses are unchanged. Strict exclusion applies with the shifted threshold and forces zero. This simple substitution shows exactly where the strict comparison is needed.
-/

theorem iDImprove (v z d U L : ℝ)
    (domain : z = 0 ∨ 1 ≤ z)
    (sign : 0 ≤ d) (bound : v+d*z ≤ U)
    (better : L < v) (gap : U-L ≤ d) :
    z = 0 := by
  apply iDFix v z d U v domain sign bound le_rfl
  linarith

/-!
The threshold in the reused theorem is an ordinary real parameter. Specializing it to a quantity that depends on the candidate is legitimate because the original result holds for every such value. In the final numerical inference only the old gap and strict improvement are needed.
-/

/-!
## 20.4 A penalty at the upper endpoint

Some activities earn more than their resource cost. For a bounded activity this favors increasing its level. The useful penalty is attached to missing units, measured down from the upper endpoint.

**Theorem.** Suppose $`x=u` or $`x\le u-1`. The reward satisfies $`v\le A+dx` for $`d\ge0`. If $`v\ge L` and $`A+du-L<d`, then $`x=u`.

**Proof.** Regard $`u-x` as the nonnegative activity of the previous analysis. The endpoint alternative gives either zero or at least one missing unit. Adding $`d(u-x)` to the reward estimate yields the ceiling $`A+du` because the two occurrences of $`dx` cancel. The available gap is strictly smaller than a one-unit penalty. Apply the lower endpoint result to the missing amount. Its vanishing is equivalent to the claimed equality.
-/

theorem iDUpper (x u v d A L : ℝ)
    (dom : x = u ∨ x ≤ u-1)
    (sign : 0 ≤ d) (pay : v ≤ A+d*x)
    (keep : L ≤ v) (gap : A+d*u-L < d) :
    x = u := by
  have z : u-x = 0 ∨ 1 ≤ u-x := by
    rcases dom with h | h
    · left; linarith
    · right; linarith
  have q := iDFix v (u-x) d (A+d*u) L z sign
    (by linarith) keep gap
  linarith

/-!
The sign test stays on the nonnegative rate. Reversing the coordinate changes which endpoint gets fixed, and the constant in the ceiling absorbs the entire allowed contribution of this variable. Polynomial normalization in the arithmetic step recognizes the cancellation without needing an inequality for the product itself.
-/

/-!
## 20.5 Several activities sharing one gap

Let the reward $`v` be bounded together with a total penalty $`\sum_i d_i x_i`. Suppose each penalty rate dominates a common number $`m`. We want a statement about a collection of activities rather than a sequence of independent decisions.

**Theorem.** If $`x_i\ge0`, $`d_i\ge m`, $`v\ge L` and $`v+W_d(x)\le U`, then

$$`m\sum_i x_i\le U-L.`

**Proof.** For every activity multiply its rate comparison by the nonnegative quantity. Add the resulting inequalities over the finite collection. Factor the common rate out of its sum. The aggregate certificate bounds the right side by $`U-v`, which is at most $`U-L`. The proof works for signed $`m` as well. A positive value makes the inequality useful for limiting the total number of activated units.
-/

theorem iDGroup {I : Type} [Fintype I]
    (d x : I → ℝ) (m v L U : ℝ)
    (rate : ∀ i, m ≤ d i)
    (qty : ∀ i, 0 ≤ x i)
    (budget : v + iDPay d x ≤ U)
    (keep : L ≤ v) :
    m * (∑ i, x i) ≤ U-L := by
  have f : m * (∑ i, x i) ≤ iDPay d x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (rate i) (qty i)
  linarith

/-!
Every term in the right side belongs to one joint certificate. A separate upper estimate for each activity cannot be added while counting the gap only once. The hypothesis about total reward and total penalty encodes exactly the simultaneous information needed for this conclusion.
-/

/-!
## 20.6 Paying for omitted alternatives

Consider a restricted family of plans $`R` inside a larger feasible family. A reviewer may know the optimum of the restricted problem but lack a proof for excluded plans. A threshold certificate can supply that missing comparison.

**Theorem.** Let $`P` denote feasibility. Suppose $`z` is feasible with reward $`L` and every feasible plan with reward greater than $`L` belongs to $`R`. If no feasible member of $`R` has reward exceeding $`L`, then $`z` maximizes reward over $`P`.

**Proof.** Keep the given feasibility of the witness. Choose an arbitrary feasible competitor. If it exceeded the reward of the witness, the equality between that reward and the threshold would place it inside the restricted family. The bound on that family would then forbid the strict improvement. This contradiction proves the required comparison against every competitor. No hypothesis requires the incumbent to survive the restriction.
-/

theorem iDRestore {X : Type}
    (P R : X → Prop) (f : X → ℝ)
    (z : X) (L : ℝ)
    (hz : P z) (val : f z = L)
    (retain : ∀ x, P x → L < f x → R x)
    (cap : ∀ x, P x → R x → f x ≤ L) :
    P z ∧ ∀ x, P x → f x ≤ f z := by
  refine ⟨hz, ?_⟩
  intro x hx
  rw [val]
  by_contra h
  exact h (cap x hx (retain x hx (lt_of_not_ge h)))

/-!
The restricted family is a predicate on the original type of plans, so no coordinate reconstruction is required here. The witness appears both in the feasibility conclusion and in the objective comparison. Keeping a saved incumbent outside the restricted search is therefore mathematically sound under the stated retention premise.
-/

/-!
## 20.7 A tie that disappears

**Exercise.** A machine can be off or on. Both choices earn the same amount $`L`. The relaxation offers ceiling $`L+d` for some $`d>0` and charges $`d` for activation. Show that both plans pass the penalty certificate. Does exclusion at equality preserve every optimal solution?

**Solution.** Write $`z` for the binary activation. The certificate is $`L+dz\le L+d`. When the machine is off the left side is $`L`, smaller than the right side. When the machine is on the inequality is tight. Both states earn exactly $`L`, so either choice maximizes the reward on this domain. Restricting activation to zero removes the second maximizer. The difference between the ceiling and the reward is exactly $`d`. This example distinguishes preservation of the best value from preservation of all ties.
-/

theorem iDTie (L d : ℝ) (pos : 0 < d) :
    let P := fun z : ℝ => z = 0 ∨ z = 1
    let f := fun _ : ℝ => L
    (∀ z, P z → f z + d*z ≤ L+d) ∧
    P 0 ∧ P 1 ∧ f 0 = f 1 ∧
    (∀ z, P z → f z ≤ f 1) ∧
    (1:ℝ) ≠ 0 ∧ L+d-L = d := by
  dsimp only
  constructor
  · intro z hz
    rcases hz with rfl | rfl <;> linarith
  · simp

/-!
The objective function deliberately ignores the machine. The formal test records the two feasible values, the tie, optimality of the lost plan, its exclusion by fixing and the exact size of the gap. The proof needs the sign of the penalty only for the off state.
-/

/-!
# 21. Making an approximate price safe

A solver might return a table of prices to eight digits. Recomputing the profit of an incumbent exactly is usually straightforward. Checking the bound produced by these prices is more delicate. Even a slight underpayment per unit can become expensive on a long production run.

The strategy of [Safe bounds in linear and mixed-integer programming](https://optimization-online.org/2002/06/494/) uses reliable information about variable ranges to account for numerical uncertainty. We develop the exact inequalities behind one such correction. The chapter begins after a candidate inequality is known to be valid. We ask how much must be added to its right side to permit a change of coefficients. All computations in the proofs are over exact real numbers or integers. The chapter makes no assumption about how a floating-point package chooses its rounding direction.
-/

/-!
## Plate A corner selected by signs

Each coordinate has an independently specified interval. An error vector points toward increasing discrepancy. In the displayed case the first coefficient error is positive and the second is negative. The circled corner combines the upper endpoint of the first interval with the lower endpoint of the second.

The maximum over the box is a useful allowance even when the true feasible set occupies only part of it. A smaller region can remove the indicated corner. The proof distinguishes the guarantee of safety from the separate question of attainment.
-/

/-!
## 21.1 Which endpoint pays for an error?

Suppose an objective coefficient increases by $`e`, which can have either sign. For an activity $`x` with bounds $`l\le x\le u` define the correction

$$`H(e,l,u)=\max\{el,eu\}.`

**Theorem.** The change $`ex` is at most $`H(e,l,u)`.

**Proof.** A nonnegative coefficient preserves order, so $`x\le u` implies $`ex\le eu`. This is the second candidate in the maximum. A nonpositive coefficient reverses order, so $`l\le x` gives $`ex\le el`, the first candidate. Every real number has at least one of the two signs. When the error is zero, both candidates vanish. The correction itself can be negative when all allowed activities force the objective to decrease. Retaining that sign will matter when adding many corrections.
-/

def iDCharge (e l u : ℝ) := max (e*l) (e*u)

theorem iDEndpoint (e l u x : ℝ)
    (lo : l ≤ x) (hi : x ≤ u) :
    e*x ≤ iDCharge e l u := by
  rcases le_total 0 e with h | h
  · exact (mul_le_mul_of_nonneg_left hi h).trans
      (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left lo h).trans
      (le_max_left _ _)

/-!
The max expression does not require selecting a sign when the correction is evaluated symbolically. In contrast, the argument that justifies it explicitly chooses the correct endpoint. In the second branch the reversed order is built into the multiplication lemma. This guards against treating a negative error as positive.
-/

/-!
## 21.2 The exact support of a box

Apply the preceding correction to each coordinate independently. Let $`l_i\le u_i` and let $`e_i` be arbitrary. Define the box by all these coordinate bounds, with no equations linking the coordinates.

**Theorem.** Some point $`y` of the box satisfies

$$`W_e(y)=\sum_i H(e_i,l_i,u_i).`

**Proof.** In each coordinate select the upper endpoint if the error is nonnegative, and the lower endpoint otherwise. The order of the endpoints makes this point feasible. In the first case the upper endpoint has the larger payment. In the second case the lower endpoint does. Hence the chosen contribution agrees with the maximum for every coordinate. Addition proves the identity. Further coupling constraints could remove this particular corner, so attainment here is a statement about the box itself.
-/

theorem iDCorner {I : Type} [Fintype I]
    (e l u : I → ℝ) (h : ∀ i, l i ≤ u i) :
    ∃ y : I → ℝ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      iDPay e y = ∑ i, iDCharge (e i) (l i) (u i) := by
  let y := fun i => if 0 ≤ e i then u i else l i
  refine ⟨y, ?_, ?_⟩
  · intro i
    dsimp [y]
    split <;> simp [h i]
  · unfold iDPay
    apply Finset.sum_congr rfl
    intro i _
    by_cases p : 0 ≤ e i
    · rw [show y i = u i from ite_eq_left p, iDCharge,
        max_eq_right (mul_le_mul_of_nonneg_left (h i) p)]
    · rw [show y i = l i from ite_eq_right p, iDCharge,
        max_eq_left (mul_le_mul_of_nonpos_left
          (h i) (lt_of_not_ge p).le)]

/-!
The selected corner is a function of the errors and the two endpoint vectors. The proof provides that function before checking both parts of the existential claim. Separating box membership from the payment calculation makes it clear which part could fail if the feasible set were smaller.
-/

/-!
## 21.3 A corrected inequality

A trusted row pays at rates $`p_i` while the desired objective uses rates $`c_i`. Errors are defined in the direction $`c_i-p_i`. The common activity vector is confined to a box.

**Theorem.** If $`l_i\le x_i\le u_i` and $`W_p(x)\le B`, then

$$`W_c(x)\le B+\sum_i H(c_i-p_i,l_i,u_i).`

**Proof.** Expand the desired payment as the trusted payment plus the discrepancy. The discrepancy is the sum of the products of the individual errors with their respective quantities. The endpoint inequality controls every such product. Add these comparisons and use the trusted bound to obtain the result. The calculation needs a single valid estimate for the trusted payment at the given point. Applying it to every feasible point gives a global guarantee.
-/

theorem iDSafe {I : Type} [Fintype I]
    (p c l u x : I → ℝ) (B : ℝ)
    (lo : ∀ i, l i ≤ x i)
    (hi : ∀ i, x i ≤ u i)
    (cap : iDPay p x ≤ B) :
    iDPay c x ≤ B +
      ∑ i, iDCharge (c i-p i) (l i) (u i) := by
  have q : (∑ i, (c i-p i)*x i) ≤
      ∑ i, iDCharge (c i-p i) (l i) (u i) :=
    Finset.sum_le_sum fun i _ =>
      iDEndpoint _ _ _ _ (lo i) (hi i)
  simp only [sub_mul, Finset.sum_sub_distrib] at q
  unfold iDPay at *
  linarith

/-!
The input order is the proposed payment vector followed by the true objective coefficients. Reversing that order would charge the error in the wrong direction. Both vectors and the bounds are functions on the same index type, so the proof cannot accidentally compare payments on different coordinate sets.
-/

/-!
## 21.4 Paying for uncertainty in the error

Sometimes the exact error is unknown but the information $`|e|\le d` is reliable. A simpler bound can then be formed from a symmetric activity limit $`|x|\le R`.

**Theorem.** Under these two assumptions, $`ex\le dR`.

**Proof.** A real product is at most its absolute value. The latter factors as $`|e||x|`. Increase the first factor to its upper bound using nonnegativity of the other factor. Next increase the second factor to its upper bound. The first replacement left a nonnegative number since $`d` dominates an absolute value. Together these comparisons prove the desired bound. Unlike the one-sided correction, it can never credit a favorable error. It is useful precisely when the relative signs are unavailable.
-/

theorem iDUncertain (e x d R : ℝ)
    (err : |e| ≤ d) (box : |x| ≤ R) :
    e*x ≤ d*R := by
  calc
    e*x ≤ |e*x| := le_abs_self _
    _ = |e| * |x| := abs_mul _ _
    _ ≤ d*R := mul_le_mul err box
      (abs_nonneg _) ((abs_nonneg _).trans err)

/-!
Only two of the four possible sign conditions are needed in this invocation of monotonicity. One is immediate for an absolute value. The other follows by transitivity through the error estimate. The suitable direction of the comparison is determined before applying the product lemma.
-/

/-!
## 21.5 Why finite bounds matter

Take one nonnegative activity with no upper bound. A proposed correction $`K` should cover a strictly positive coefficient error $`e` everywhere on this ray. Can such a constant exist?

**Theorem.** For every $`e>0` and real $`K`, there is a nonnegative activity $`x` for which $`K<ex`.

**Proof.** Choose $`x=(|K|+1)/e`. The numerator is positive and the denominator is positive, so the chosen activity lies on the ray. Its error payment is exactly $`|K|+1` by cancellation. This exceeds $`K` even for a negative proposed allowance. Thus a magnitude bound on coefficient errors alone need not admit a finite total correction. The failure is directional. An upper limit becomes important precisely when increasing activity can increase the discrepancy without bound.
-/

theorem iDNoCap (e K : ℝ) (h : 0 < e) :
    ∃ x : ℝ, 0 ≤ x ∧ K < e*x := by
  have p : 0 < |K|+1 := by
    linarith [abs_nonneg K]
  refine ⟨(|K|+1)/e, (div_pos p h).le, ?_⟩
  have q : e*((|K|+1)/e) = |K|+1 := by
    field_simp
  rw [q]
  linarith [le_abs_self K]

/-!
The witness is allowed to depend on the proposed constant. Reversing these quantifiers would assert that a single activity exceeds every finite allowance, which is a different and false claim. The tactic clearing the denominator uses the strict positivity of the error supplied in the theorem.
-/

/-!
## 21.6 Comparing a nested pair of boxes

A child node in a proof may have a shorter interval. Recomputing the payment allowance on the new endpoints ought to preserve safety while reducing the charge.

**Theorem.** For $`l\le a\le b\le u` and any error $`e`,

$$`H(e,a,b)\le H(e,l,u).`

**Proof.** Both inner endpoints are legal points of the outer interval. Use the endpoint inequality first at $`a`, employing transitivity to prove its outer upper bound. Use it again at $`b`, employing transitivity for its outer lower bound. The two resulting payments are bounded above by the outer correction. Their maximum therefore has the same bound. The argument remains valid when an interval collapses to a point. No strict improvement is guaranteed because the endpoint responsible for the larger charge may have remained in place.
-/

theorem iDNested (e l a b u : ℝ)
    (ha : l ≤ a) (hab : a ≤ b) (hb : b ≤ u) :
    iDCharge e a b ≤ iDCharge e l u := by
  exact max_le
    (iDEndpoint e l u a ha (hab.trans hb))
    (iDEndpoint e l u b (ha.trans hab) hb)

/-!
The proof never asks for the sign of the error a second time. The earlier endpoint theorem already handled both signs. Each use now needs just the inclusion of one endpoint in the original interval. This is a convenient interface for a proof log that records bound changes.
-/

/-!
## 21.7 The last integer below a ceiling

**Exercise.** An uncorrected estimate for an integer reward $`z` reads $`100z\le1099`. An independent correction adds at most $`r` hundredths, so the final certificate reads $`100z\le1099+r`. Identify the largest nonnegative integer $`r` for which this last inequality alone still guarantees $`z\le10`.

**Solution.** With zero correction, a reward of eleven or more would require at least 1100 hundredths. Hence the guarantee holds. Every positive integer correction is at least one hundredth and permits the witness eleven in the final inequality. This suffices to break the guarantee based solely on that inequality. Thus zero is the only safe nonnegative integer correction. The example illustrates why the right order is to pay for all uncertainty first and only then use discreteness.
-/

theorem iDHundredths (r : ℤ) (hr : 0 ≤ r) :
    (∀ z : ℤ, 100*z ≤ 1099+r → z ≤ 10) ↔
      r = 0 := by
  constructor
  · intro h
    have t := h 11
    omega
  · intro h z hz
    omega

/-!
There is no floating-point computation here. Hundredths are exact integer units. The concrete witness eleven enters the necessity direction through a specialization of the universal premise. Integer arithmetic handles the strict boundary in the converse, which would be lost if the reward type were replaced by the reals.
-/

/-!
# 22. What survives a change of variables?

Before optimization, a model may lose fixed columns, redundant rows or quantities that can be read back from an equality. The small model that survives can have a completely different set of variable names. A certificate for that model needs an explicit connection to the original decision.

The research problem is illustrated by [Certifying MIP-based Presolve Reductions for 0-1 Integer Linear Programs](https://arxiv.org/abs/2401.09277). We will study two maps between plan spaces and the guarantees they carry. Watch the direction of the inequalities. For maximization, a bound on the smaller model is useful if every original feasible reward can be matched or improved there. For an actual plan, we need to travel in the opposite direction. The two maps need not undo one another on every point. This distinction lets us reason even about a reduction that identifies several plans.
-/

/-!
## Plate Which counts come back?

The first row represents the integer interval surviving an incomplete elimination. The second row marks the points that actually possess a nonnegative integer partner for the balance in the exercise. Under each surviving point appears its reconstructed partner.

Pay special attention to six. It satisfies the retained variable bounds. Substitution leaves one unit on the right of an equation whose unknown is measured in pairs. The model needs information about the remainder as well as the sign. This is exactly what the projection theorem records.
-/

/-!
## 22.1 Sending a competitor forward

Let $`P` and $`Q` describe feasibility on plan spaces $`X` and $`Y`, with rewards $`f` and $`g`. Write $`T:X\to Y` for a transformation. We say that $`T` preserves competitors if it takes every feasible point of $`P` to a feasible point of $`Q` with at least as large a reward.

**Theorem.** If $`T` preserves competitors, every upper bound for $`g` on $`Q` is an upper bound for $`f` on $`P`.

**Proof.** Fix an original feasible point. The image has both properties in the definition. Its feasibility licenses use of the upper bound for the transformed problem. Its reward comparison puts the original reward below that image reward. Joining the two inequalities proves the claim for the arbitrary original point. No image of an infeasible point enters the proof.
-/

def iDMap {X Y : Type}
    (P : X → Prop) (Q : Y → Prop)
    (f : X → ℝ) (g : Y → ℝ) (T : X → Y) :=
  ∀ x, P x → Q (T x) ∧ f x ≤ g (T x)

theorem iDSend {X Y : Type}
    (P : X → Prop) (Q : Y → Prop)
    (f : X → ℝ) (g : Y → ℝ) (T : X → Y)
    (t : iDMap P Q f g T) (U : ℝ)
    (cap : ∀ y, Q y → g y ≤ U) :
    ∀ x, P x → f x ≤ U := by
  intro x hx
  obtain ⟨h, e⟩ := t x hx
  exact e.trans (cap (T x) h)

/-!
The two spaces can be unrelated types. Feasibility and reward travel together through the conjunction describing the map. The real-valued comparison permits either a genuine reduction or a relaxation. At this stage the theorem gives no way to recover a plan from the transformed space.
-/

/-!
## 22.2 Composing a sequence of reductions

A proof record can introduce intermediate variables only to eliminate them at a later stage. Carrying every eliminated coordinate explicitly would make a final optimality argument hard to read.

**Theorem.** If $`T` preserves competitors from $`(P,f)` to $`(Q,g)` and $`S` preserves them from $`(Q,g)` to $`(R,h)`, then $`S\circ T` preserves competitors from the first problem to the last.

**Proof.** For any point admitted by $`P`, the first map produces a point admitted by $`Q` and bounds its original reward by the intermediate reward. This intermediate feasibility is the precise starting condition for the second map. Its output satisfies $`R`. The two comparisons contain the same intermediate reward, so transitivity gives the required direct comparison. Composition of the maps gives the promised final point.
-/

theorem iDCompose {X Y Z : Type}
    (P : X → Prop) (Q : Y → Prop) (R : Z → Prop)
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ)
    (T : X → Y) (S : Y → Z)
    (a : iDMap P Q f g T) (b : iDMap Q R g h S) :
    iDMap P R f h (S ∘ T) := by
  intro x hx
  obtain ⟨q, u⟩ := a x hx
  obtain ⟨r, v⟩ := b _ q
  exact ⟨r, u.trans v⟩

/-!
The intermediate predicate is a shared argument to both certificates. This prevents accidental use of a transformed model with a different domain. The order of composition follows plans. Transporting a numerical upper bound goes through the two maps in reverse order by the preceding theorem.
-/

/-!
## 22.3 Recovering an optimal witness

Now suppose there is also a map $`S` from the smaller model back to the original one. It preserves competitors in this reverse direction. The two spaces can have different numbers of feasible points.

**Theorem.** If both maps preserve competitors and $`y` maximizes $`g` on $`Q`, the recovered point $`S(y)` is feasible for $`P`, attains reward $`g(y)` and maximizes $`f` there.

**Proof.** The forward map sends the upper bound $`g(y)` back to every feasible original point. The reverse map yields a feasible point $`S(y)` earning at least that amount. Applying the transferred bound at this very point forces equality. For any other original feasible point, use the same upper bound and compare it with the recovered reward. No inverse identity is used.
-/

theorem iDRecover {X Y : Type}
    (P : X → Prop) (Q : Y → Prop)
    (f : X → ℝ) (g : Y → ℝ)
    (T : X → Y) (S : Y → X)
    (t : iDMap P Q f g T) (s : iDMap Q P g f S)
    (y : Y) (hy : Q y)
    (best : ∀ z, Q z → g z ≤ g y) :
    P (S y) ∧ f (S y) = g y ∧
      ∀ x, P x → f x ≤ f (S y) := by
  have b := iDSend P Q f g T t (g y) best
  obtain ⟨p, e⟩ := s y hy
  refine ⟨p, le_antisymm (b _ p) e, ?_⟩
  exact fun x hx => (b x hx).trans e

/-!
Optimality is expanded into feasibility and a universal comparison. Including equality of the recovered reward with the smaller optimum is useful for auditing objective offsets. A model reduction that silently drops a nonzero constant will generally fail the two required comparisons.
-/

/-!
## 22.4 Eliminating a complementary count

Suppose two integer production counts satisfy $`x+y=d` with both counts nonnegative. A further capacity constraint reads $`ax+by\le B`. Eliminate the second count.

**Theorem.** For integer data, a pair $`(x,y)` satisfies all these constraints exactly when $`0\le x\le d`, $`y=d-x` and

$$`(a-b)x\le B-bd.`

**Proof.** Solve the balance for $`y`. Its nonnegativity is equivalent to the retained upper bound on $`x`. Replace the eliminated value in the capacity row, distribute $`b`, and move the resulting constant to the right. Each step is reversible. Starting from the new interval and transformed row, substitution gives the old balance, both signs and the original capacity inequality. No divisibility issue arises because the eliminated count had coefficient one in the balance.
-/

theorem iDEliminate (x y d a b B : ℤ) :
    (0 ≤ x ∧ 0 ≤ y ∧ x+y = d ∧ a*x+b*y ≤ B) ↔
    (0 ≤ x ∧ x ≤ d ∧ y = d-x ∧
      (a-b)*x ≤ B-b*d) := by
  constructor
  · rintro ⟨hx, hy, eq, cap⟩
    have e : y = d-x := by omega
    rw [e] at cap
    exact ⟨hx, by omega, e, by linarith⟩
  · rintro ⟨hx, hd, rfl, cap⟩
    exact ⟨hx, by omega, by omega, by linarith⟩

/-!
One variable is an explicit reconstruction witness on the right. Its equation prevents the equivalence from mistakenly declaring every pair with the same first coordinate feasible. Integer arithmetic handles the interval and balance. The nonlinear products are related by polynomial normalization after substitution.
-/

/-!
## 22.5 The constant that accompanies a column

Keeping only the coefficient of the remaining activity can change the reported optimum. Let $`p` and $`q` be real unit profits and let the balance be $`x+y=d`. Here quantities may be real, which includes integer counts viewed in real units.

**Theorem.** Every balanced pair has

$$`px+qy=(p-q)x+qd.`

**Proof.** Solve for the eliminated activity and substitute $`d-x` in the reward. Distributing the second profit rate produces the two terms $`qd` and $`-qx`. The latter combines with the original first-coordinate reward, yielding the new coefficient $`p-q`. The former term depends only on the balance and the profit of the eliminated activity. It must appear in the reported objective even when the two variable profit rates coincide.
-/

theorem iDOffset (x y d p q : ℝ)
    (balance : x+y = d) :
    p*x+q*y = (p-q)*x+q*d := by
  have e : y = d-x := by linarith
  rw [e]
  ring

/-!
The balance is first converted to a rewrite for the eliminated variable. Subsequent algebra is an identity in the remaining four parameters. This decomposition separates the assumption that defines the feasible slice from the symbolic computation of the objective on that slice.
-/

/-!
## 22.6 The missing congruence

Change the balance to $`x+2y=d`. Solving for $`y` over the reals is immediate. Eliminating an integer count now requires an additional condition.

**Theorem.** For integers $`x,d` there exists a nonnegative integer $`y` with $`x+2y=d` exactly when $`x\le d` and the remainder of $`d-x` modulo two is zero.

**Proof.** If a count exists, twice that count is nonnegative and equals the difference $`d-x`. This proves both the order and the divisibility condition. Conversely, take the integer quotient of that difference by two. Nonnegativity follows from the order. The remainder condition ensures that doubling the quotient gives the original difference exactly. Adding $`x` restores the required balance. The retained variable may have either sign in this equivalence.
-/

theorem iDParity (x d : ℤ) :
    (∃ y : ℤ, 0 ≤ y ∧ x+2*y = d) ↔
      x ≤ d ∧ (d-x)%2 = 0 := by
  constructor
  · rintro ⟨y, hy, eq⟩
    omega
  · rintro ⟨hx, hr⟩
    refine ⟨(d-x)/2, ?_, ?_⟩ <;> omega

/-!
The witness uses integer quotient, not a cast from a real division. The tactic supports division and remainder by a fixed positive integer. The existential quantifier is discharged by a particular formula before arithmetic checks its sign and the reconstructed balance.
-/

/-!
## 22.7 Auditing an elimination

**Exercise.** A proposed reduced model for $`x+2y=7` keeps $`0\le x\le7` and drops $`y\ge0`, assuming it can be recovered later. Both variables were required to be integers. Give a retained value that passes the proposed model but has no reconstruction. Repair the reduced model and characterize exactly which nonnegative values of $`x` survive.

**Solution.** The integer six lies in the interval. It would leave one unit to be supplied in lots of two. This is impossible. The preceding result shows that a nonnegative retained count must be at most seven and that seven minus the count must be even. Equivalently the retained count is odd. The interval then leaves precisely one, three, five and seven. For every one of those counts the quotient construction recovers a nonnegative integer partner.
-/

theorem iDOddList :
    ((0:ℤ) ≤ 6 ∧ (6:ℤ) ≤ 7 ∧
      ¬ ∃ y : ℤ, 0 ≤ y ∧ 6+2*y = 7) ∧
    (∀ x : ℤ,
      (0 ≤ x ∧ ∃ y : ℤ, 0 ≤ y ∧ x+2*y = 7) ↔
      x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) := by
  constructor
  · rw [iDParity]
    omega
  · intro x
    rw [iDParity]
    omega

/-!
Both parts invoke the same projection equivalence. The first checks the advertised counterexample and the second certifies that the short list is exhaustive. Checking four successful substitutions alone would leave open whether some further permitted value had been omitted.
-/

/-!
# 23. A proof tree and its local assumptions

Imagine finding a line in an optimization log saying that the objective is at most eighteen. A few lines later the same log reports a plan worth nineteen. Before discarding either line, check which hypotheses were active when the bound was derived. It may apply only to plans with a small value of the first coordinate.

The distinction between local and global assertions is central to [Satisfiability Modulo Theories for Verifying MILP Certificates](https://arxiv.org/abs/2312.10420). We study a small proof language with integer-valued tests and integer upper bounds. A tree records the split and both children. Each leaf needs a separate mathematical justification within its own region. The main theorem combines these local justifications. The tree contains no instructions for choosing a useful test or obtaining a good relaxation bound.
-/

/-!
## Plate Bounds travel upward

Read the tree in two directions. From the top, an individual integer plan follows a test into one child and eventually reaches a leaf. From the bottom, the ceiling operation compares the two bounds at each fork.

The right child in the exercise is inaccessible to every feasible plan. Its large label still participates in the maximum. This difference between a path and the whole tree is why the soundness argument separates what the plan actually reads from the global ceiling reported to the user.
-/

/-!
## 23.1 The two sides of an integer test

A model may include continuous coordinates as well as integer ones. A test is any integer-valued function $`q` on its plans. At threshold $`k` the left child requires $`q(x)\le k` and the right requires $`q(x)\ge k+1`.

**Theorem.** For every plan exactly one of these two child conditions holds.

**Proof.** Compare the integer test value with the threshold. If it is at most the threshold, it cannot reach the larger number $`k+1`. If it exceeds the threshold, its integer difference from the threshold is positive and therefore at least one. This gives membership on the right. The inequalities are incompatible in both cases. In particular, a negative threshold needs no special convention for rounding. It is the codomain of the test that warrants this reasoning.
-/

theorem iDSplit {X : Type}
    (q : X → ℤ) (k : ℤ) (x : X) :
    (q x ≤ k ∨ k+1 ≤ q x) ∧
    ¬ (q x ≤ k ∧ k+1 ≤ q x) := by
  omega

/-!
Coverage and disjointness are separate conjuncts. Only coverage is necessary when combining upper bounds, while disjointness explains why a deterministic traversal chooses the unique eligible branch. The underlying plan is left entirely abstract. The arithmetic proof treats its test value as a single integer.
-/

/-!
## 23.2 The ceiling stored by a tree

A leaf records an integer bound. A fork records a test, an integer threshold and two subtrees. Define the tree ceiling recursively as the leaf label or the maximum of the two child ceilings. Let $`L(t,x)` be the bound read by following a plan through the tree.

**Theorem.** For every finite tree $`t` and plan $`x`, $`L(t,x)` is at most the tree ceiling $`M(t)`.

**Proof.** Induct on the tree. For a leaf both values are the same label. At a fork, compare the test value with the threshold. If it passes to the left, induction bounds the returned label by the left ceiling. The maximum dominates this ceiling. The right branch works by the other defining inequality of the maximum. No claim about feasibility or the actual objective is needed.
-/

inductive iDTree (X : Type) where
  | leaf (b : ℤ)
  | fork (q : X → ℤ) (k : ℤ) (l r : iDTree X)

def iDTop {X : Type} : iDTree X → ℤ
  | .leaf b => b
  | .fork _ _ l r => max (iDTop l) (iDTop r)

def iDRead {X : Type} (x : X) : iDTree X → ℤ
  | .leaf b => b
  | .fork q k l r =>
    if q x ≤ k then iDRead x l else iDRead x r

theorem iDReadLe {X : Type} (x : X) (t : iDTree X) :
    iDRead x t ≤ iDTop t := by
  induction t with
  | leaf b => exact le_rfl
  | fork q k l r il ir =>
    rw [iDRead, iDTop]
    split
    · exact il.trans (le_max_left _ _)
    · exact ir.trans (le_max_right _ _)

/-!
The tree is finite because every value is assembled by the two constructors. Reading a point and computing a ceiling both recurse on proper subtrees. One function uses the test and the other ignores it. This separation lets us examine numerical labels before considering the proof of their validity.
-/

/-!
## 23.3 Empty leaves and valid labels

Let $`P` describe the plans admitted at a node and let $`f` be an integer objective. Define validity of a leaf with label $`b` to mean $`f(x)\le b` for every $`P`-plan. At a fork both children must be valid after adding the appropriate side condition to $`P`.

**Theorem.** If no plan satisfies the node predicate, any leaf label is valid at that node.

**Proof.** Choose an arbitrary plan and assume it has the predicate. It then gives an explicit witness to existence, contradicting the stated emptiness. This contradiction implies the required bound for the assumed plan, and the universal implication follows. Emptiness must concern all the plans admitted at this node. Failure of a single proposed plan provides no such certificate.
-/

def iDValid {X : Type} (f : X → ℤ) :
    iDTree X → (X → Prop) → Prop
  | .leaf b, P => ∀ x, P x → f x ≤ b
  | .fork q k l r, P =>
    iDValid f l (fun x => P x ∧ q x ≤ k) ∧
    iDValid f r (fun x => P x ∧ k+1 ≤ q x)

theorem iDEmpty {X : Type} (f : X → ℤ)
    (b : ℤ) (P : X → Prop)
    (h : ¬ ∃ x, P x) :
    iDValid f (.leaf b) P := by
  intro x hx
  exact (h ⟨x, hx⟩).elim

/-!
Validity consumes a tree and a domain. Both child predicates retain their entire parent predicate. Thus an assumption made earlier on the path remains in force further down. The emptiness proof starts with an explicit infeasibility certificate, which could come from a contradiction between priced rows.
-/

/-!
## 23.4 A local bound along the path

The tree stores only tests and numbers. The claim of validity relates those data to a feasible region. We now give a meaning to the number returned when we follow a particular plan.

**Theorem.** If $`t` is valid on $`P` for $`f` and $`P(x)` holds, then $`f(x)\le L(t,x)`.

**Proof.** Induct on the tree while allowing the current predicate to change. At a leaf apply the very inequality required by validity. At a fork examine the test. If it takes the left branch, the plan satisfies both the parent predicate and the added upper bound. Left validity and induction give the result. Otherwise integer coverage gives the added lower bound for the right branch. Use right validity and induction there. In either case the recursive reading is precisely the selected child's reading.
-/

theorem iDPath {X : Type} (f : X → ℤ)
    (t : iDTree X) (P : X → Prop)
    (h : iDValid f t P) (x : X) (hx : P x) :
    f x ≤ iDRead x t := by
  induction t generalizing P with
  | leaf b => exact h x hx
  | fork q k l r il ir =>
    rw [iDValid] at h
    rw [iDRead]
    split
    · rename_i s
      exact il _ h.1 ⟨hx, s⟩
    · rename_i s
      have u := (iDSplit q k x).1.resolve_left s
      exact ir _ h.2 ⟨hx, u⟩

/-!
Generalizing the predicate is essential. The induction hypotheses must apply to domains narrower than the original one. The test value, the plan and the objective stay fixed as the proof descends. The second branch explicitly discharges the integer step using the earlier coverage theorem.
-/

/-!
## 23.5 Closing the root

It is now possible to forget which leaf a plan reaches. The resulting bound applies to the entire original model and can be passed to a reader who has no particular competitor in mind.

**Theorem.** If the tree is valid for objective $`f` on domain $`P`, then $`M(t)` bounds $`f(x)` for all $`x` satisfying $`P`.

**Proof.** Fix a feasible competitor. The path result bounds its reward by the label read in its own leaf. The ceiling estimate for an arbitrary tree bounds that label by the maximum assembled across all leaves. Combining the inequalities removes any dependence of the right side on the competitor. Since the chosen point was arbitrary, the claim holds throughout the feasible domain. It also holds if the domain is empty.
-/

theorem iDRoot {X : Type} (f : X → ℤ)
    (t : iDTree X) (P : X → Prop)
    (h : iDValid f t P) :
    ∀ x, P x → f x ≤ iDTop t := by
  intro x hx
  exact (iDPath f t P h x hx).trans (iDReadLe x t)

/-!
The tree ceiling may include contributions from empty leaves. Such contributions affect the strength of the resulting estimate, while soundness follows entirely from the path and ceiling inequalities. No claim about the attainment of the maximum label by an actual plan appears in this theorem.
-/

/-!
## 23.6 Adding a primal witness

A feasible plan is often called an incumbent. Its reward supplies a lower bound on the best attainable reward. The final comparison can be expressed without introducing a separate optimum variable.

**Theorem.** If $`t` is valid on $`P`, a point $`z` satisfies $`P`, and $`M(t)\le f(z)`, then $`f(z)=M(t)` and $`f(x)\le f(z)` for every feasible $`x`.

**Proof.** Apply the root comparison to the witness itself. Its reward cannot exceed the ceiling, so together with the proposed reverse comparison this gives equality. Next apply the same universal comparison to an arbitrary feasible plan. Its reward is at most the ceiling and hence at most the witness reward. The result simultaneously supplies a consistency check on the submitted certificate and proves optimality of the proposed plan.
-/

theorem iDMatch {X : Type}
    (f : X → ℤ) (t : iDTree X) (P : X → Prop)
    (h : iDValid f t P) (z : X) (hz : P z)
    (close : iDTop t ≤ f z) :
    f z = iDTop t ∧ ∀ x, P x → f x ≤ f z := by
  have b := iDRoot f t P h
  exact ⟨le_antisymm (b z hz) close,
    fun x hx => (b x hx).trans close⟩

/-!
A numerical assertion that the incumbent reaches a target would be insufficient on its own. The hypothesis about membership in the original domain is the ingredient that makes equality follow. The two conclusions use the same universal bound at different arguments, first the witness and then every competitor.
-/

/-!
## 23.7 An unreachable large label

**Exercise.** Suppose all feasible plans satisfy $`q(x)\le k` and $`f(x)\le b`. Build a one-fork certificate with labels $`b` and $`b+100`. Prove validity, calculate the global ceiling, and determine what label feasible plans actually read.

**Solution.** Use the stated test at threshold $`k`. In the left leaf the original reward bound still applies. In the right leaf the test would have to be at least $`k+1`, contradicting the global assumption. The right label is therefore valid by emptiness. The maximum of the labels is $`b+100`. Every feasible plan travels left and reads $`b`. This discrepancy is possible even with a completely valid certificate. Reading the largest printed label can conceal a tighter guarantee available from the domain information.
-/

theorem iDLoose {X : Type}
    (P : X → Prop) (q f : X → ℤ) (k b : ℤ)
    (dom : ∀ x, P x → q x ≤ k)
    (pay : ∀ x, P x → f x ≤ b) :
    let t := iDTree.fork q k (.leaf b) (.leaf (b+100))
    iDValid f t P ∧ iDTop t = b+100 ∧
      ∀ x, P x → iDRead x t = b := by
  dsimp only
  refine ⟨⟨fun x h => pay x h.1, ?_⟩, ?_, ?_⟩
  · intro x hx
    have a := dom x hx.1
    have c := hx.2
    omega
  · simp [iDTop]
  · intro x hx
    simp [iDRead, dom x hx]

/-!
The concrete tree appears in all three parts of the formal conclusion. Its right validity proof can ignore the reward entirely because the two test inequalities already contradict each other. The computation of a maximum and the evaluation of a path, in contrast, use different pieces of the data.
-/

/-!
# 24. An optimal factory plan, fully checked

A plant has seven units of each of two resources. Product A consumes two units of the first and one of the second, earning five. Product B reverses the resource requirements and earns four. How much profit can whole units of production deliver? A continuous plan offers a tempting answer. The final certificate has to say exactly where integrality changes it.

The motivation for checking every local claim is discussed in Hoen and Gleixner's [analysis of numerical decisions in branch-and-bound](https://arxiv.org/abs/2412.14710). Here the instance is small enough that we can inspect the entire argument. First we price both resource rows. Then we record three separate regions of the integer domain and justify their bounds. Finally we study the effect of changing one profit rate. A verified optimum belongs to its specified data, and sensitivity is a new question.
-/

/-!
## Plate The three regions of the plant

These are all the leaves of the factory certificate. The upper labels describe the coordinate tests. The lower labels are upper bounds on profit. Only one leaf can match the best integer plan.

Compare the root ceiling of nineteen with the value of the divisible plan. The two-unit difference belongs to the model domains. Each child bound has a separate argument, and the final uniqueness proof returns to those arguments after the maximum has been computed. The last exercise asks when changing a profit coefficient keeps the same plan optimal.
-/

/-!
## 24.1 The best divisible plan

Let $`x` be the output of A and $`y` the output of B. Start with nonnegative real quantities satisfying $`2x+y\le7` and $`x+2y\le7`. The objective is $`5x+4y`.

**Theorem.** The best continuous reward is $`21`, attained at $`x=y=7/3`.

**Proof.** Multiply the first resource inequality by two. Add the second. The coefficients on the left now agree exactly with the profit rates. The combined limit on the right is twenty-one. For attainment, split output equally between the products at the stated quantities. The consumption of each resource is three times seven thirds, so both limits are met exactly. The resulting reward is nine times seven thirds and equals the bound. This certificate says nothing yet about a whole-number plan achieving that profit.
-/

theorem iDFactoryLP :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2*x+y ≤ 7 → x+2*y ≤ 7 → 5*x+4*y ≤ 21) ∧
    (let z := (7:ℝ)/3
     0 ≤ z ∧ 2*z+z ≤ 7 ∧ z+2*z ≤ 7 ∧
       5*z+4*z = 21) := by
  constructor
  · intro x y _ _ r s
    linarith
  · norm_num

/-!
The actual fractional output appears in the second conjunct. Its type annotation forces division in the reals. In the universal claim even the sign conditions are unnecessary for the upper bound. They remain part of the model and are checked explicitly for the equality witness.
-/

/-!
## 24.2 The high A branch

From now on the quantities are integers. Denote the feasible set by $`P` and the reward by $`f`. Consider the first region $`x\ge3`. Increasing A has a particularly visible effect on the remaining capacity of the first resource.

**Theorem.** For a feasible point in this region, $`f\le19`. Equality holds exactly at $`(3,1)`.

**Proof.** Write the reward as $`4(2x+y)-3x`. The first resource and the lower bound on $`x` give an upper estimate of $`28-9=19`. Equality forces both estimates to be exact because both lost terms are nonnegative. Thus $`x=3` and $`2x+y=7`, which gives $`y=1`. Conversely at these coordinates the first limit is tight, the second consumption is five, and the reward is nineteen.
-/

def iDPlant (v : ℤ × ℤ) :=
  0 ≤ v.1 ∧ 0 ≤ v.2 ∧
  2*v.1+v.2 ≤ 7 ∧ v.1+2*v.2 ≤ 7

def iDProfit (v : ℤ × ℤ) := 5*v.1+4*v.2

theorem iDHigh (v : ℤ × ℤ) (h : iDPlant v)
    (a : 3 ≤ v.1) :
    iDProfit v ≤ 19 ∧
    (iDProfit v = 19 ↔ v = (3,1)) := by
  rcases v with ⟨x,y⟩
  simp only [iDProfit, iDPlant, Prod.mk.injEq] at *
  omega

/-!
The proof decomposes an arbitrary pair into two coordinates. Equality between pairs becomes two scalar equalities before the integer arithmetic step. The reverse implication concerns a plan already assumed feasible. A separate witness check later establishes feasibility independently of this assumption.
-/

/-!
## 24.3 The small output rectangle

The complementary region satisfies $`x\le2`. If we use only this fact and the second resource constraint, the estimate can still overpay for B. Split once more, first considering the case $`y\le2`.

**Theorem.** Throughout the rectangle $`x\le2`, $`y\le2`, reward is at most eighteen. The bound is attained by a feasible point.

**Proof.** Both profit coefficients are positive. Replace each coordinate by its upper endpoint. This gives $`5\cdot2+4\cdot2=18`. No further restriction from the resource rows was necessary for the upper estimate. To check attainment, use the corner $`(2,2)`. The two resource requirements are six and six, hence within their limits. Both outputs are whole and nonnegative. The same objective calculation now evaluates the reward at this feasible corner.
-/

theorem iDLow :
    (∀ v : ℤ × ℤ, v.1 ≤ 2 → v.2 ≤ 2 →
      iDProfit v ≤ 18) ∧
    (iDPlant (2,2) ∧ iDProfit (2,2) = 18) := by
  constructor
  · intro v x y
    unfold iDProfit
    omega
  · norm_num [iDPlant, iDProfit]

/-!
The first part deliberately uses a larger set than the relevant portion of the factory model. An upper bound on this larger region is still valid on the branch. The witness check has a different role. It must use the actual factory constraints to rule out a spurious corner.
-/

/-!
## 24.4 The remaining region

The last region satisfies $`x\le2` and $`y\ge3`. The second resource becomes the important one. Ignoring integrality of the test value would have left an unaccounted interval between the two low A regions.

**Theorem.** Every feasible point with $`y\ge3` earns at most seventeen. The plan $`(1,3)` is feasible and earns exactly seventeen.

**Proof.** Multiply the second capacity row by five, yielding $`5x+10y\le35`. To obtain profit subtract $`6y` from the left. This removes at least eighteen, so the result is at most seventeen. The argument used only the lower bound on B and the second row. For the proposed witness the two consumptions are five and seven. Both are allowed. Substitution gives reward $`5+12=17`.
-/

theorem iDTall :
    (∀ v : ℤ × ℤ, iDPlant v → 3 ≤ v.2 →
      iDProfit v ≤ 17) ∧
    (iDPlant (1,3) ∧ iDProfit (1,3) = 17) := by
  constructor
  · intro v h b
    unfold iDPlant at h
    unfold iDProfit
    omega
  · norm_num [iDPlant, iDProfit]

/-!
The second test's high branch will carry a redundant restriction on A. The universal statement established here omits it. When checking the leaf, we can forget that restriction and retain the feasible point together with its lower bound on B. This is one direction of reuse of a local result.
-/

/-!
## 24.5 Assembling the three leaves

At the root compare the first coordinate with two. On the left compare the second coordinate with two. Record the child labels eighteen and seventeen there. Give the right child of the root the label nineteen.

**Theorem.** This tree is valid for the factory problem and its ceiling is nineteen.

**Proof.** Unfold the root split. On its right, the plan has at least three units of A, so the high A estimate applies. On its left the next split gives two obligations. If the second coordinate is at most two, both coordinates lie in the small rectangle. Otherwise the integer comparison gives at least three units of B, and the preceding estimate applies. These are all the leaves. The greater of eighteen and seventeen is eighteen. Comparing that number with nineteen gives the asserted root ceiling.
-/

def iDPlanTree : iDTree (ℤ × ℤ) :=
  .fork Prod.fst 2
    (.fork Prod.snd 2 (.leaf 18) (.leaf 17))
    (.leaf 19)

theorem iDPlantProof :
    iDValid iDProfit iDPlanTree iDPlant ∧
    iDTop iDPlanTree = 19 := by
  constructor
  · simp only [iDPlanTree, iDValid]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x h
      exact iDLow.1 x h.1.2 h.2
    · intro x h
      exact iDTall.1 x h.1.1 h.2
    · intro x h
      exact (iDHigh x h.1 h.2).1
  · norm_num [iDPlanTree, iDTop]

/-!
The nested projections correspond to the assumptions carried down the path. In the left subtree the first component of the first component is original feasibility. Its neighbor is the condition on the first coordinate. A misplaced projection would supply the wrong hypothesis and fail verification.
-/

/-!
## 24.6 Closing the gap

We now have a bound on all integer competitors. To certify the answer, restore the witness from the high A branch. A tie would require an additional argument, since a maximum of several bounds need not identify a unique point.

**Theorem.** The unique maximizing integer plan is $`(3,1)`, its profit is nineteen, and the continuous bound exceeds this value by two.

**Proof.** The plan consumes seven units of the first resource and five of the second. Its reward reaches the verified ceiling, so the matching theorem proves optimality. A plan earning nineteen cannot have both coordinates at most two. Nor can it have at least three units of B. Thus its first coordinate is at least three by integrality. Equality in the high A estimate pins down both coordinates. Subtract the achieved profit from the continuous optimum to obtain the gap.
-/

theorem iDFactory :
    iDPlant (3,1) ∧ iDProfit (3,1) = 19 ∧
    (∀ v, iDPlant v → iDProfit v ≤ 19 ∧
      (iDProfit v = 19 → v = (3,1))) ∧
    21 - iDProfit (3,1) = 2 := by
  have h : iDPlant (3,1) := by norm_num [iDPlant]
  have p : iDProfit (3,1) = 19 := by norm_num [iDProfit]
  obtain ⟨a,b⟩ := iDPlantProof
  have m := iDMatch _ _ _ a (3,1) h (by rw [b, p])
  refine ⟨h, p, ?_, by omega⟩
  intro v hv
  refine ⟨(m.2 v hv).trans_eq p, ?_⟩
  intro e
  by_cases x : 3 ≤ v.1
  · exact (iDHigh v hv x).2.mp e
  by_cases y : 3 ≤ v.2
  · have t := iDTall.1 v hv y
    omega
  · have t := iDLow.1 v (by omega) (by omega)
    omega

/-!
The final arithmetic clause expresses the gap in whole reward units. The continuous optimum was independently verified over the reals in the opening result. The proof of uniqueness uses stronger information than the root ceiling, namely the local strict losses and the equality condition in the remaining region.
-/

/-!
## 24.7 Changing the value of A

**Exercise.** Keep both resource limits at seven and B's reward at four. Give A an integer reward $`p`. For exactly which $`p` does the plan $`(3,1)` remain optimal, allowing ties?

**Solution.** Compare with $`(2,2)`. The proposed plan exchanges one B for one A, so it needs $`p\ge4`. For sufficiency, add the two resource constraints. Three times total output is at most fourteen. Integrality therefore limits total output to four. Also $`x\le3` by the first resource and nonnegativity of $`y`. Write profit as $`4(x+y)+(p-4)x`. With $`p\ge4` both coefficients in this representation are nonnegative. Substituting the two upper limits gives $`16+3(p-4)=3p+4`, exactly the proposed reward. This proves the whole interval of optimality.
-/

theorem iDPriceRange (p : ℤ) :
    (∀ v, iDPlant v →
      p*v.1+4*v.2 ≤ 3*p+4) ↔ 4 ≤ p := by
  constructor
  · intro h
    have e := h (2,2) iDLow.2.1
    change p*2+4*2 ≤ 3*p+4 at e
    omega
  · intro hp v hv
    unfold iDPlant at hv
    have a : v.1+v.2 ≤ 4 := by omega
    have b : v.1 ≤ 3 := by omega
    have c := mul_le_mul_of_nonneg_left b
      (sub_nonneg.mpr hp)
    linarith

/-!
The first direction tests a particular competitor. The other direction contains a product of a changing profit rate and a changing quantity. A monotonicity lemma justifies that multiplication explicitly before linear arithmetic combines the inequalities. The same feasible witness works across the entire reported range.
-/

end C33
end
