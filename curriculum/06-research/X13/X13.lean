import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace X13

/-!
# Mathematics and Machine Learning

A classifier can be right on every example it has seen and wrong on every example it will see tomorrow. To draw a conclusion from a score, we need to specify the experiment that produced it. This book follows that question from counting errors to predicting sets of labels in the presence of distribution shift.

## Who chooses the next example?

Imagine a tagger trained to recognize tools in photographs. Someone asks whether its accuracy is at least ninety percent. A statistician imagines drawing another photograph from a fixed population. A game theorist asks what a camera operator who knows the current prediction can do. A verification engineer wants to know whether moving a few pixels changes the predicted tag. A curator would be content to receive a short list of tags, provided the correct one is seldom absent.

These are four legitimate requests. Each needs a definition of failure, a population or history of inputs, and a statement of what was known to the learner at the time of its decision. This book develops all four through explicit mathematical models. Each part ends with a theorem about a procedure one can actually run, together with examples that expose a limit of the guarantee.

## Scope and preparation

This is X13 in the research curriculum. It assumes F24, Large-Scale Formalization, C12, Mathematics of Machine Learning, and D7, Extremal Combinatorics. You should be comfortable with finite probability spaces, functions on vectors, induction and the distinction between a predictor and a training algorithm. Basic familiarity with Lean will help you change the experiments, but the mathematical arguments can be read continuously.

The central objects are finite lists, functions, trees and integer-valued scores. An observation may occur multiple times. When the experiment is uniform over positions, each occurrence gets its own ticket even if the values coincide. A positive integer weight can also be read as a count of identical tickets. We usually keep the numerator of an average as a count and compare products. This exposes the direction of rounding and the role of a zero denominator.

A sample size, a depth and a horizon are variables in the general results. The score and feature types vary from chapter to chapter. The formal claims use exact arithmetic. They do not assume that a floating-point implementation computes the same prediction or that a dataset has been sampled as advertised. Those are obligations for applying the theory.

## Four experiments

**Choosing a rule.** Chapters 1–15 move from a single decision to an empirical minimizer chosen from a catalogue. Follow the order in which the minimum and the draw of a sample occur. The argument returns to the whole catalogue to account for a choice that uses the training data.

**Learning from a sequence.** Chapters 16–30 separate the prediction from the label revealed afterwards. The same accounting ideas support an adversarial construction, a weighted vote, a regret comparison and a margin analysis. The unit of time is a round, even on a history with very few mistakes.

**Computing with a network.** Chapters 31–45 treat a network as an expression with a specified semantics. We certify a response to perturbations and examine what a representation forgets. The attention chapters store a numerator and a mass separately. This permits exact comparisons between direct evaluation and a streaming implementation.

**Deciding when to include a label.** Chapters 46–65 ask who is hidden, which score ranks are computed, and how a calibration rule responds to changes in the population. A second thread controls graded losses when an observation is missing. A final feedback experiment replaces a random hidden index with an ordered log. The last chapter of the part gives a two-row obstruction to a stronger risk guarantee.

## How to read the proofs

Each numbered statement or exercise is followed by its argument and the Lean theorem for that statement. Definitions are introduced near their first use. In a code block, a list is ordered, Nat denotes natural numbers including zero, and Int allows negative values. Subtraction on Nat stops at zero. A Boolean test returns true or false, whereas a proposition asks for a proof. A function taking evidence of an assumption need only work when that evidence is available.

To audit a result, read the quantifiers, inspect the definitions used in its type and compare the conclusion with the words above it. The proof index links each result to its declaration. Chapter 66 gives reading paths into the literature and a subject index. The cited papers provide context and directions for further work. Their results beyond the specified models are outside the theorem list.

An instructive seminar exercise is to change one piece of an experiment before changing any code. Replace a draw with replacement by a history chosen after the prediction, or replace an inclusive rank by a strict count. Locate the first line that would no longer be justified. Then decide whether a revised statement is plausible. This habit matters whenever a theorem is asked to support a decision in a new setting.
-/

/-!
# 1. What is being averaged?

A quality inspector looks at a tray of components. The instrument on the bench reports a single bit. The inspector can stop the line or let it run. A second inspector sees the same tray and records a different answer, the cost of the action in minutes lost. To compare their decisions we need a common unit, a list of cases and a rule for how many times each case counts.

**Figure 1 · Tickets and values.** The draw is over five positions. Two pairs of positions repeat their values, so treating the three values as equally likely would change the experiment.

We begin with the last item. A population in these chapters is a finite list of tickets. Each ticket carries a record, and different tickets can carry identical records. Order will matter when we train a predictor. For scoring it we start with an additive convention. A cost function sends each record to an integer. Its total on the population is called its load. A rebate can have negative cost. For an ordinary classification error the cost is zero or one.

On a nonempty list of M tickets we define risk as load in units of M, meaning the fraction with that numerator and denominator. Throughout the finite model we write comparisons in cleared units. This makes a tie at a decision boundary as exact as a strict inequality away from it. The total on an empty list is useful for recursion. We leave its average undefined.

## Concatenating populations

Imagine two factories that use the same grading procedure. A report containing the total cost and the number of tickets can be combined with a second such report. What law should a single factory implement so that a combined audit has the same cost as a fresh pass over both trays? The recursive definition below is also our evaluation algorithm. It consumes a head and passes the remaining list to the same procedure.
-/

def riskSum (s : List α) (f : α → Int) : Int :=
  match s with
  | [] => 0
  | x :: xs => f x + riskSum xs f

/-!

**Lemma 1.1 · Pooling.** For any two lists and a common integer cost function the load on their concatenation is the sum of their loads.

**Proof.** Induct on the first list. When it is empty the second list contributes the whole sum. For a head followed by a tail, remove the cost of the head, use the induction hypothesis on the concatenation starting with the tail and associate the head cost with the first subtotal.
-/

theorem riskPool (s t : List α) (f : α → Int) :
    riskSum (s ++ t) f = riskSum s f + riskSum t f := by
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih => simp [riskSum, ih, Int.add_assoc]

/-!

**Exercise 1.2 · A fixed fee.** A laboratory charges the same integer c on every ticket. Compute the load as a function of list length, including length zero.

**Solution.** The answer is the length times c. It is zero initially. Adding one ticket adds c, precisely the increment from replacing the old length by its successor in the product. Induction covers all finite lists.
-/

theorem riskFlat (s : List α) (c : Int) :
    riskSum s (fun _ => c) = (s.length : Int)*c := by
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    simp [riskSum, ih, Int.add_mul, Int.add_comm]

/-!
## Comparing policies without inspecting a distribution

Suppose a proposed policy carries a certificate for each ticket that it costs no more than the incumbent. The certificate need only apply to records actually present in the audit. For example, two inspection rules might disagree on what to do with a missing sensor reading even though the audit contains no such case. The following result is deliberately restricted to membership in the supplied list. Later we use that detail when a rule is only known to work on training sequences of a prescribed length.

**Proposition 1.3 · Dominance on the support.** Let f and g be integer costs. If f is at most g on each record in a list, the same comparison holds for the loads.

**Proof.** The two empty sums coincide. In a nonempty list the head belongs to the list and every member of the tail belongs to it as well. Use the given comparison at the head and the inductive comparison on the tail. Add the two inequalities.
-/

theorem riskMono (s : List α) (f g : α → Int)
    (h : ∀ x ∈ s, f x ≤ g x) :
    riskSum s f ≤ riskSum s g := by
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    have h₁ := h x (by simp)
    have h₂ := ih (fun y hy => h y (by simp [hy]))
    simp only [riskSum]
    omega

/-!
A financial contract can combine two ways of grading a ticket. It might apply a penalty per rejected component and a rebate for each test avoided. When we later center a random variable we will use the same algebra with a negative coefficient. Try the next problem with coefficients of both signs. A comparison of totals under scaling would require attention to their signs, while this exercise concerns an identity.

**Exercise 1.4 · Two accounts.** Given integer costs f,g and integer coefficients a,b, show that summing af+bg ticket by ticket yields a times the first load plus b times the second.

**Solution.** For an empty list both sides vanish. Split off the head of a nonempty list. Apply the formula to the tail. Distribute the coefficients over each head and tail pair and collect the terms for the two accounts.
-/

theorem riskLinear (s : List α) (f g : α → Int)
    (a b : Int) :
    riskSum s (fun x => a*f x + b*g x) =
    a*riskSum s f + b*riskSum s g := by
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    simp only [riskSum, ih]
    grind

/-!
# 2. The Bayes decision on a ticket table

The inspector can read a feature such as a temperature band. Every ticket in a given band receives the same decision. Write a row of the inspection table as a feature x and two natural numbers p and n. These count defective and sound components. The action true means stop and false means continue. Under unit error loss the first action costs n and the second costs p. This chapter scores a table by adding these row costs. A row is a data summary and can represent many tickets.

A rule may use the feature at prediction time. Whether it can also use the counts requires care. We first compute the ideal decision from the counts, the Bayes action for this row. Later we ask whether a single function of the feature can reproduce it on a given table. Keeping the two questions separate lets us handle repeated features without silently granting extra information.

## Which mistakes can be avoided?

The unavoidable row charge is defined to be the smaller count. We use a tie convention that stops on equality. A natural measure of confidence here is the absolute difference of the counts. For a fraction one would also need the size of the row. The next identity uses the difference itself because the performance criterion is a total over tickets.
-/

structure riskRow (α : Type) where
  key : α
  pos : Nat
  neg : Nat

def riskCost (r : riskRow α) (v : Bool) : Int :=
  if v then r.neg else r.pos

def riskVote (r : riskRow α) : Bool :=
  decide (r.neg ≤ r.pos)

def riskFloor (r : riskRow α) : Int :=
  min (r.pos : Int) (r.neg : Int)

def riskGap (r : riskRow α) : Int :=
  max (r.pos : Int) (r.neg : Int) - riskFloor r

def riskExtra (r : riskRow α) (v : Bool) : Int :=
  if v = riskVote r then 0 else riskGap r

/-!

**Theorem 2.1 · Regret on a row.** For every row and action the cost equals the floor plus a surcharge. The surcharge is zero on agreement with the Bayes action and the larger count minus the smaller on disagreement.

**Proof.** If the negative count is at most the positive count, stopping pays the smaller count and continuing pays the larger. If the inequality fails, continuing pays the smaller and stopping the larger. In each case subtracting the floor gives the specified charge, also when the counts tie.
-/

theorem riskRegret (r : riskRow α) (v : Bool) :
    riskCost r v = riskFloor r + riskExtra r v := by
  unfold riskCost riskExtra riskGap riskFloor riskVote
  cases v <;> simp <;> split <;> omega

/-!

**Exercise 2.2 · Uniqueness and ties.** Characterize the actions paying exactly the floor without using a maximum or a minimum in the answer.

**Solution.** An action is optimal precisely when it agrees with the Bayes action or the two counts coincide. By the identity the only other possibility would be a disagreement of zero gap. The difference of the larger and smaller counts vanishes exactly at equality.
-/

theorem riskTie (r : riskRow α) (v : Bool) :
    riskCost r v = riskFloor r ↔
    v = riskVote r ∨ r.pos = r.neg := by
  rw [riskRegret]
  unfold riskExtra riskGap riskFloor
  by_cases h : v = riskVote r <;> simp [h] <;> omega

/-!
## One decision per observable feature

Think of an analyst who draws a line through the table wherever a rule disagrees with the Bayes action. Counting the lines gives a measure of disagreement between rules. The quantity below instead charges each marked line its own gap. This makes an error in a nearly tied row different from an error on a pure row of the same size.

A table may have separate rows for the same temperature band on different dates. The scoring function evaluates the decision on the band alone. To draw a conclusion about an attainable Bayes rule we will need a compatibility hypothesis. We first give the decomposition that makes sense even in its absence.

**Theorem 2.3 · Table decomposition.** For any table and any function from features to actions the load equals the sum of row floors plus the sum of the disagreement surcharges.

**Proof.** Start with zero on all three accounts. On adjoining a new row apply the row identity to the action determined by its feature. Replace the tail load by its decomposition and regroup the two accounts.
-/

theorem riskTable (s : List (riskRow α)) (h : α → Bool) :
    riskSum s (fun r => riskCost r (h r.key)) =
    riskSum s riskFloor +
    riskSum s (fun r => riskExtra r (h r.key)) := by
  induction s with
  | nil => simp [riskSum]
  | cons r rs ih =>
    simp only [riskSum, ih]
    rw [riskRegret]
    omega

/-!

**Exercise 2.4 · An attainable optimum.** Suppose b is a function of the feature agreeing with the Bayes action on every row of the table. Show that its load is no greater than that of any feature rule h.

**Solution.** Fix a row of the table. The cost of b on it is the floor by the agreement hypothesis. The surcharge for h is nonnegative since the maximum of the two counts is at least their minimum. Apply dominance on the support to these row comparisons.
-/

theorem riskBayes (s : List (riskRow α)) (b h : α → Bool)
    (fit : ∀ r ∈ s, b r.key = riskVote r) :
    riskSum s (fun r => riskCost r (b r.key)) ≤
    riskSum s (fun r => riskCost r (h r.key)) := by
  apply riskMono
  intro r hr
  rw [riskRegret, riskRegret, fit r hr]
  unfold riskExtra riskGap riskFloor
  simp only [↓reduceIte]
  split <;> omega

/-!
# 3. The price of hiding a feature

A factory decides to remove the date from the inspection display. There are two dates and only one temperature band. Management estimates the loss in accuracy by asking how often the two date-specific rules would have disagreed. To audit this estimate we need a counterfactual. Imagine a station where the operator can see the date and a second station where that information is hidden. Give both operators complete knowledge of the table. Which additional cost is attributable to the restriction on the second operator?

**Figure 3 · Coarsening the observation.** Each row has a different majority. In the pooled row the two labels are tied.

Model the two dates by rows r and s. At the restricted station the two rows share a new name, the sole element of the unit type. We erase both original names in the merger. In the comparison benchmark each date can use its own row vote, even if both original rows bore the same name. The problem therefore concerns the decision constraint itself.

## Comparing a joint and a separate choice

The merge operation adds positive counts and adds negative counts. Any fixed decision can be tested on either side of the operation. This is a way to check that the cost accounting is consistent before studying optimality.
-/

def riskMerge (r s : riskRow α) : riskRow Unit :=
  ⟨(), r.pos+s.pos, r.neg+s.neg⟩

/-!

**Lemma 3.1 · Action before aggregation.** The cost of a common action on the merged row is the sum of its costs on the two original rows.

**Proof.** Stopping reads the negative count in each table and continuing reads the positive count. In each case the selected entry of the merger is the sum of the corresponding entries. Converting natural counts to integers preserves that sum.
-/

theorem riskMergeCost (r s : riskRow α) (v : Bool) :
    riskCost (riskMerge r s) v =
    riskCost r v + riskCost s v := by
  cases v <;> simp [riskCost, riskMerge]

/-!

**Exercise 3.2 · Can hiding help?** Compare the sum of floors to the floor after merging. State a weak inequality valid even with empty rows.

**Solution.** Separate floors sum to at most the joint floor. Each separate minimum is at most its own positive count and at most its own negative count. Adding shows that the sum is a lower bound for both merged counts and hence for their minimum.
-/

theorem riskHide (r s : riskRow α) :
    riskFloor r + riskFloor s ≤ riskFloor (riskMerge r s) := by
  simp only [riskFloor, riskMerge, Int.natCast_add]
  omega

/-!
## The smaller margin pays

What number should a designer place on the benefit of adding the date to the display? A useful formulation keeps the two row sizes arbitrary. There are four possible pairs of preferred actions. In the two agreeing cases a common action can realize both minima. In the other two cases compare the prices of overriding one preference. The next result includes ties under our original convention and puts a number on this comparison.

**Theorem 3.3 · Exact value of separation.** Subtract the two separate floors from the merged floor. The difference is zero if the two row votes agree. Otherwise it equals the smaller of the two row gaps.

**Proof.** Split on whether each negative count is at most its positive count. With two affirmative answers the merged minimum is the sum of the negatives. With two negative answers it is the sum of the positives. For opposite answers subtract the separate minima from each merged count. One remainder is the gap of the row preferring to stop and the other is the gap of the row preferring to continue. Taking the smaller gives the formula in both orders.
-/

theorem riskInfo (r s : riskRow α) :
    riskFloor (riskMerge r s) - (riskFloor r + riskFloor s) =
    if riskVote r = riskVote s then 0
    else min (riskGap r) (riskGap s) := by
  simp only [riskMerge, riskVote, riskGap, riskFloor,
    Int.natCast_add]
  by_cases p : r.neg ≤ r.pos <;>
    by_cases q : s.neg ≤ s.pos <;> simp [p,q] <;> omega

/-!
A laboratory can use this theorem backwards. Given a table and a proposed merger, it can ask which pairs are certified safe by their preferences and which require a look at the gaps. The next problem tests a particularly severe loss of information. A pure row has only one kind of component. Use m and n to denote the two sizes and allow zero so that the construction does not presuppose an observed example on each date.

**Exercise 3.4 · Two pure dates.** Put m defective components and no sound components on the first date and n sound components and no defective ones on the second. Compute the separate total and the merged floor for arbitrary m,n.

**Solution.** The separate total is zero. Each row contains a zero as one of its two counts. The merger has counts m,n so its floor is their minimum. This calculation also applies when a date has no tickets and the tie convention determines its vote.
-/

theorem riskPure (m n : Nat) :
    let r : riskRow Unit := ⟨(),m,0⟩
    let s : riskRow Unit := ⟨(),0,n⟩
    riskFloor r + riskFloor s = 0 ∧
      riskFloor (riskMerge r s) = min (m : Int) (n : Int) := by
  simp [riskFloor, riskMerge] <;> omega

/-!
# 4. Forecasts before decisions

A plant may ask for a probability forecast so that different departments can apply their own stopping rules. We now grade that forecast directly. Fix a positive integer q as the resolution of a scale. A report a represents a fraction a/q. Record a defective component as q and a sound one as zero. Squared loss charges the square of the distance from the report to this encoded outcome. All costs are in units of one over q squared.

For a row with p positives and n negatives the score is p(q−a)²+na². We allow any integer report in the comparison. A calibrated report m is one satisfying the balance equation (p+n)m = pq. This definition is local to a row. In a coarse scale there may be a rounding question, so we will explicitly ask for a solution to the equation or construct one. The algebra also makes sense when q is zero or negative. We impose positivity when interpreting the results as probability forecasts.

## Testing a proposed center

Write T for the row size and u for a signed change of report. Instead of differentiating the score we expand a finite difference. This keeps the score defined only on the reporting grid. The coefficient of the linear term will tell us which balance equation to solve. It will also expose exactly how a claim of optimality depends on the resolution.
-/

def riskSquare (r : riskRow α) (q a : Int) :=
  (r.pos : Int)*(q-a)^2 + (r.neg : Int)*a^2

def riskSize (r : riskRow α) : Int :=
  (r.pos : Int) + r.neg

def riskBalance (r : riskRow α) (q a : Int) :=
  riskSize r*a - (r.pos : Int)*q

/-!

**Lemma 4.1 · A signed perturbation.** The change of score from a to a+u is twice u times the balance residual Ta−pq, plus Tu². The identity holds for arbitrary integral q,a,u.

**Proof.** On positives, the change per ticket is −2u(q−a)+u². On negatives it is 2ua+u². Multiply the first by the positive count and the second by the negative count. Combining the two terms in ua and the two in u² yields their common row weight T.
-/

theorem riskPerturb (r : riskRow α) (q a u : Int) :
    riskSquare r q (a+u) - riskSquare r q a =
    2*u*riskBalance r q a + riskSize r*u^2 := by
  unfold riskSquare riskBalance riskSize
  grind

/-!

**Exercise 4.2 · Choose the reporting grid.** Use the row size T as q. Find a report with zero balance residual and give the exact score difference between any integer a and your report.

**Solution.** Choose p as the report. The balance residual is Tp−pT, hence zero. In the signed perturbation identity put u = a−p. Only T(a−p)² remains. This is a polynomial assertion even for an empty row, where we do not read a probability from the grid.
-/

theorem riskExactGrid (r : riskRow α) (a : Int) :
    riskBalance r (riskSize r) r.pos = 0 ∧
    riskSquare r (riskSize r) a -
      riskSquare r (riskSize r) r.pos =
      riskSize r*(a-(r.pos : Int))^2 := by
  unfold riskSquare riskBalance riskSize
  grind

/-!
## Calibrated and rounded reports

An analyst asked to certify a forecast need not know how the reported number was found. The balance equation is a short certificate that can be checked by multiplication. Our first test is whether a report meeting it minimizes the score on a fixed grid. A separate test asks whether a report with a nonzero residual might still be useful. The distinction matters when the same scale is mandated across many populations.

**Theorem 4.3 · A certificate for a squared-loss optimum.** Given any grid parameter q and a report m with zero balance residual, the score at m is at most the score at every integer a.

**Proof.** Apply the perturbation identity at m with u = a−m. The term containing the balance residual vanishes. The squared change is nonnegative and the row size is a sum of nonnegative counts. Their product is nonnegative, proving the comparison.
-/

theorem riskSquareMin (r : riskRow α) (q m a : Int)
    (hm : riskBalance r q m = 0) :
    riskSquare r q m ≤ riskSquare r q a := by
  have h := riskPerturb r q m (a-m)
  rw [hm, Int.mul_zero, Int.zero_add] at h
  have hu : 0 ≤ (a-m)^2 := by
    rw [show (a-m)^2 = (a-m)*(a-m) by grind]
    by_cases h : 0 ≤ a-m
    · exact Int.mul_nonneg h h
    · have t : 0 ≤ m-a := by omega
      have p := Int.mul_nonneg t t
      rw [show (a-m)*(a-m) = (m-a)*(m-a) by grind]
      exact p
  have ht : 0 ≤ riskSize r := by unfold riskSize; omega
  rw [show m+(a-m) = a by omega] at h
  have t := Int.mul_nonneg ht hu
  omega

/-!
Suppose now that the instrument can display only whole ticks of the chosen scale. A calibration engineer tests the two neighbors of m, leaving the row and resolution unchanged. The following exercise characterizes that specific diagnostic. It makes no assumption about the availability of a perfectly balanced report.

**Exercise 4.4 · A two-neighbor test.** Show that the score at m is no greater than the scores at m−1 and m+1 precisely when twice its balance residual lies in the closed interval from −T to T.

**Solution.** For the lower neighbor the score change is T minus twice the residual. For the upper it is T plus twice the residual. Requiring both changes to be nonnegative gives the two endpoint comparisons, and each can be reversed to recover the original test.
-/

theorem riskNeighbors (r : riskRow α) (q m : Int) :
    (riskSquare r q m ≤ riskSquare r q (m-1) ∧
     riskSquare r q m ≤ riskSquare r q (m+1)) ↔
    (-riskSize r ≤ 2*riskBalance r q m ∧
     2*riskBalance r q m ≤ riskSize r) := by
  have a := riskPerturb r q m (-1)
  have b := riskPerturb r q m 1
  rw [show m+(-1) = m-1 by omega] at a
  simp only [show (-1 : Int)^2 = 1 by decide, Int.one_pow,
    Int.mul_one, show (2 : Int)*(-1) = -2 by decide] at a b
  omega

/-!
# 5. Choosing from a catalogue

At the end of the shift the inspector receives a sample with outcomes. Several prediction rules have been proposed, each of which can be scored on every sampled case. Management wants the rule with the smallest empirical risk. Before we ask how well it will perform tomorrow we should verify what the selection algorithm actually returns.

A catalogue entry can be a parameter vector, a decision tree, a name pointing to software or an entire function. Our search algorithm needs only an integer score on entries. It does not use a test for equality of entries. That detail matters for functions, where an arbitrary equality test would be a substantial additional assumption. Given a cost ℓ(h,z) on a model h and observation z, the score we have in mind is the sum of ℓ over the sample. The algorithm applies just as well to scores computed in another way.

## An incumbent and a challenger

Supply a distinguished starting entry a and a list of further entries. At each visit replace the incumbent only on a strict improvement. This convention is part of the algorithm. One reason to write it down is that two models can have the same score and very different behavior on a new record. In the code the recursive call carries the current winner into the tail. The symbol H denotes the type of a catalogue entry.
-/

def riskPick (f : H → Int) (a : H) : List H → H
  | [] => a
  | b :: bs =>
    riskPick f (if f b < f a then b else a) bs

/-!

**Lemma 5.1 · Membership.** The returned entry belongs to the list consisting of the initial entry followed by its challengers.

**Proof.** With no challengers the only returned entry is the initial one. At a nonempty list the induction hypothesis puts the answer either in the tail or at the new incumbent. The latter is one of the first two entries by the comparison rule. Both alternatives belong to the original list.
-/

theorem riskPickMem (f : H → Int) (a : H) (s : List H) :
    riskPick f a s ∈ a :: s := by
  induction s generalizing a with
  | nil => simp [riskPick]
  | cons b bs ih =>
    rw [riskPick]
    have h := ih (if f b < f a then b else a)
    rw [List.mem_cons] at h
    rcases h with h | h
    · rw [h]
      split <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-!

**Exercise 5.2 · Protect the starting score.** Show that no list of challengers can make the score of the final choice exceed the score of the initial entry.

**Solution.** Use induction with the starting entry free to change. For a nonempty list the tail returns a score no larger than the score of the updated incumbent. In the replacement branch this score is strictly below the initial one. In the other branch it is equal. With no challengers the bound holds by equality.
-/

theorem riskProtect (f : H → Int) (a : H) (s : List H) :
    f (riskPick f a s) ≤ f a := by
  induction s generalizing a with
  | nil => simp [riskPick]
  | cons b bs ih =>
    rw [riskPick]
    apply Int.le_trans (ih _)
    split <;> omega

/-!
## What is certified by a training minimum?

A common audit takes a saved predictor, recomputes its score and compares it with the old deployed score. The previous exercise certifies that comparison for the scanning procedure. A full empirical minimum requires comparison with every challenger as well. To prove this we will fix a competitor h and follow the proof through the first comparison that could remove h.

**Theorem 5.3 · Exact finite minimization.** For every integer score f and every member h of the catalogue including its initial entry, the returned score is at most f(h).

**Proof.** Induct on the challengers, allowing any initial entry. For an empty list membership forces h to be the initial entry. Otherwise h can be the initial entry, the first challenger or a member of the tail. For the first case use the protection bound. For the second, the updated incumbent has score at most that of the first challenger and the tail protects it. For a member of the tail use the induction hypothesis with the updated incumbent.
-/

theorem riskERM (f : H → Int) (a h : H) (s : List H)
    (mem : h ∈ a :: s) : f (riskPick f a s) ≤ f h := by
  induction s generalizing a with
  | nil => simp at mem; simp [mem, riskPick]
  | cons b bs ih =>
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | hm
    · exact riskProtect _ _ _
    · rw [riskPick]
      apply Int.le_trans (riskProtect _ _ _)
      split <;> omega
    · rw [riskPick]
      exact ih _ (by simp [hm])

/-!

**Exercise 5.4 · Ties as a policy.** Suppose no challenger has a score strictly below the starting score. Identify the returned entry itself, even when several entries are minimizers.

**Solution.** It is the starting entry. The head cannot trigger replacement by the hypothesis. The remaining list satisfies the same hypothesis because all its members also belonged to the original list. Induction finishes with the initial entry still in place. The conclusion is equality of entries, a stronger statement here than equality of scores.
-/

theorem riskRetain (f : H → Int) (a : H) (s : List H)
    (best : ∀ b ∈ s, f a ≤ f b) : riskPick f a s = a := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    have he := best b (by simp)
    rw [riskPick, ite_eq_right (show ¬f b < f a by omega)]
    exact ih (fun b hb => best b (by simp [hb]))

/-!
# 6. When is a training winner trustworthy?

Imagine two scoreboards in the inspection room. One shows a score S from the sample. The other, behind a locked door, shows the desired population score P. For a fixed input to the learner each is a map from models to integers. We require the same units on both boards. If loads are computed on lists of different lengths we use the product of the two lengths as a common denominator. The observed load is then multiplied by the population size and the population load by the sample size.

**Figure 6 · Two score tables.** A bound that holds on both the chosen row and its competitor permits two changes of table in the risk comparison.

We can now ask a deterministic question. How much can go wrong if we optimize S in place of P? This is the logical part of a generalization argument. The counting part, which will follow, has to show that the required agreement occurs on many possible samples. Separating the two lets us check the choice of signs and the price of searching the catalogue without any sampling assumptions.

## Follow the comparison through both boards

Let w be the proposed winner and h a competing model. The dangerous error for w is a population score larger than its training score. For h it is the other way round. Track these two errors separately. Include a third allowance e for an imperfect search, measured on the training board. The algebra makes sense for signed allowances, including a known advantage over a particular competitor.

**Lemma 6.1 · One-sided transfer.** Suppose P(w) ≤ S(w)+a, S(w) ≤ S(h)+e and S(h) ≤ P(h)+b. Then P(w) ≤ P(h)+a+b+e.

**Proof.** Substitute the search guarantee into the upper bound for the population score of w. Next substitute the comparison at h into the resulting right side. Associativity and commutativity put the three allowances in the stated order.
-/

theorem riskTransfer (P S : H → Int) (w h : H) (a b e : Int)
    (win : P w ≤ S w+a) (fit : S w ≤ S h+e)
    (cmp : S h ≤ P h+b) : P w ≤ P h+a+b+e := by
  omega

/-!
For a simultaneous audit we define a tube of radius d on a list of entries. It asks for both one-sided comparisons at every entry in that list. Testing only a named entry chosen before training would be a weaker requirement than testing the whole catalogue. The exercise below also asks when the second side of the tube can be dispensed with for a specific choice of comparator.
-/

def riskTube (s : List H) (P S : H → Int) (d : Int) :=
  ∀ h ∈ s, P h ≤ S h+d ∧ S h ≤ P h+d

/-!

**Exercise 6.2 · A trusted reference.** Assume the winner is in a catalogue with a tube of radius d. Suppose its training score is at most that of a reference h and the two boards agree exactly on h. Bound the population score of the winner by P(h)+d, allowing the reference to lie outside the catalogue.

**Solution.** Use the first side of the tube at the winner. Replace its training score by the larger reference score, then use exact agreement at the reference. This pays only the winner's allowance and never needs membership of h.
-/

theorem riskReference (s : List H) (P S : H → Int)
    (d : Int) (w h : H) (tube : riskTube s P S d)
    (m : w ∈ s) (fit : S w ≤ S h) (ref : S h = P h) :
    P w ≤ P h+d := by
  have h₀ := (tube w m).1
  omega

/-!
## A guarantee that survives selection

The training winner depends on the very scores being audited. We want a statement into which we may substitute a different score table for every possible training sample. It should not ask for the identity of tomorrow's winner in advance. The catalogue including its starting entry is fixed here. A tube is an assumption about that whole list for the given pair of boards.

**Theorem 6.3 · Generalization from a tube.** If the two scoreboards satisfy a tube of radius d on the initial entry a and the list s of challengers, the population score of the training choice is at most P(h)+2d for every entry h of that catalogue.

**Proof.** The search returns a member by Lemma 5.1. Use the population upper comparison at this member and the reverse comparison at h. By Theorem 5.3 the search allowance is zero. Apply the one-sided transfer with the two remaining allowances equal to d.
-/

theorem riskTubeERM (a : H) (s : List H) (P S : H → Int)
    (d : Int) (tube : riskTube (a :: s) P S d)
    (h : H) (mem : h ∈ a :: s) :
    P (riskPick S a s) ≤ P h+2*d := by
  have t := riskTransfer P S (riskPick S a s) h d d 0
    (tube _ (riskPickMem S a s)).1
    (by simpa using riskERM S a h s mem)
    (tube h mem).2
  omega

/-!

**Exercise 6.4 · A sharp tie.** For every nonnegative integer d construct two models and two scoreboards in a tube of radius d for which selection leaves population score exactly 2d above the competitor.

**Solution.** Use false as the initial model and true as the challenger. Give both training score d. Set the population scores to 2d and zero respectively. The two comparisons on each model follow from d being nonnegative. The strict replacement test leaves false in place. Its population score exceeds that of true by 2d, including equality of scores when d is zero.
-/

theorem riskTight (d : Int) (hd : 0 ≤ d) :
    let P := fun b : Bool => if b then (0 : Int) else 2*d
    let S := fun _ : Bool => d
    riskTube [false,true] P S d ∧
    P (riskPick S false [true]) = P true+2*d := by
  dsimp
  constructor
  · intro b _
    cases b <;> simp <;> omega
  · simp [riskPick]

/-!
# 7. Charging the first bad model

We have a reason to ask for an entire catalogue of comparisons. We still need a way to count how often one of them goes wrong. Return to the ticket model, this time with a whole experiment written on each ticket. An experiment may include a sequence of data and a training outcome. An event is a Boolean test on the ticket. Its mass is the number of passing tickets, computed as an integer load with marks zero and one. A failure probability on a nonempty experiment list is its failure mass in units of the list length.

Consider a row for each possible training experiment and a column for each model in a catalogue. Place a mark in column h of row x when a test for that model fails on x. One bad row may have several marks. Selecting a model after reading the row can take advantage of the locations of these marks. Our counting argument will allow the selection rule to look at the entire row.

## An event can have several witnesses

For visual clarity imagine circling each row that contains a mark. The target of the audit may be a narrower set of rows. We ask only that every targeted row has at least one mark. No independence between the columns will be needed.
-/

def riskMark (b : Bool) : Int := if b then 1 else 0

def riskMass (s : List α) (p : α → Bool) :=
  riskSum s (fun x => riskMark (p x))

/-!

**Lemma 7.1 · Enlarge an event.** If on the given list every ticket passing test p passes test q, the mass of p is at most that of q.

**Proof.** Compare the marks on each listed ticket. A zero is below either mark. A one forces the second mark to be one by hypothesis. Apply dominance on the support.
-/

theorem riskEnlarge (s : List α) (p q : α → Bool)
    (h : ∀ x ∈ s, p x = true → q x = true) :
    riskMass s p ≤ riskMass s q := by
  apply riskMono
  intro x hx
  have t := h x hx
  cases hp : p x <;> cases hq : q x <;>
    simp_all [riskMark]

/-!

**Exercise 7.2 · Pay for overlap once.** Show that the mass of the disjunction plus the mass of the conjunction equals the sum of the two individual masses.

**Solution.** The empty list contributes zero. At the next ticket, zero, one or two tests may pass. With two passes the disjunction and conjunction each contribute one. With a single pass only the disjunction contributes. With none both vanish. Add the identity on the remaining list.
-/

theorem riskOverlap (s : List α) (p q : α → Bool) :
    riskMass s (fun x => p x || q x) +
    riskMass s (fun x => p x && q x) =
    riskMass s p + riskMass s q := by
  unfold riskMass
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    simp only [riskSum]
    cases h : p x <;> cases j : q x <;>
      simp only [riskMark, Bool.false_or, Bool.true_or,
        Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte] at * <;> omega

/-!
## An envelope for data-dependent failures

A row is flagged if any column passes its failure test. In the program, the list operation any stops at the first witness and returns false on an empty list. The proof charges the first column and then the tail of the catalogue. We keep a separate mass allowance B(h) for each column. This allows some parts of the catalogue to be assessed at different levels of accuracy.

**Theorem 7.3 · Finite union with unequal allowances.** Let p(h,x) be a test for entry h on ticket x. If each listed entry has mass at most its integer allowance, the mass of tickets on which some listed test passes is at most the sum of allowances over the catalogue.

**Proof.** An empty catalogue flags nothing. For the induction step the flag is the disjunction of the head test and the tail flag. Their overlap has nonnegative mass since each of its marks is nonnegative. Drop that mass from the identity of the exercise. Bound the head by its allowance and use the induction hypothesis for the tail. Add the resulting bounds.
-/

theorem riskUnion (s : List α) (c : List H)
    (p : H → α → Bool) (B : H → Int)
    (h : ∀ k ∈ c, riskMass s (p k) ≤ B k) :
    riskMass s (fun x => c.any (fun k => p k x)) ≤
    riskSum c B := by
  induction c with
  | nil => simp [riskMass, riskSum, riskMark, riskFlat]
  | cons a cs ih =>
    let q := fun x => cs.any (fun k => p k x)
    have hd := h a (by simp)
    have ht := ih (fun k hk => h k (by simp [hk]))
    have ov := riskOverlap s (p a) q
    have nn : 0 ≤ riskMass s (fun x => p a x && q x) := by
      have l := riskMono s (fun _ => 0)
        (fun x => riskMark (p a x && q x))
        (by intro x _; unfold riskMark; split <;> omega)
      simpa [riskFlat, riskMass] using l
    change riskMass s (fun x => p a x || q x) ≤
      B a + riskSum cs B
    change riskMass s q ≤ _ at ht
    omega

/-!

**Exercise 7.4 · A common budget for a selected failure.** Suppose every listed model test has mass at most B. Let e be an event such that each passing ticket in the experiment list has some listed witness passing its model test. Bound the mass of e by the catalogue length times B.

**Solution.** The witness implies the flag used in the union theorem. Apply enlargement and the union bound with constant allowance B. The fixed fee identity from Chapter 1 evaluates the sum of these allowances.
-/

theorem riskCover (s : List α) (c : List H)
    (p : H → α → Bool) (B : Int) (e : α → Bool)
    (h : ∀ k ∈ c, riskMass s (p k) ≤ B)
    (w : ∀ x ∈ s, e x = true → ∃ k ∈ c, p k x = true) :
    riskMass s e ≤ (c.length : Int)*B := by
  have t := riskUnion s c p (fun _ => B) h
  rw [riskFlat] at t
  apply Int.le_trans _ t
  apply riskEnlarge
  intro x hx ex
  exact List.any_eq_true.mpr (w x hx ex)

/-!
# 8. Enumerating a training experiment

How much confidence should an auditor place in a successful trial? Answering requires an experiment list as well as an event. We specify sampling with replacement by constructing that list explicitly. Fix a population s of records. For zero draws we have exactly one possible history, the empty list. To pass from n draws to n+1, take each history of length n in turn and prepend every possible ticket from s. This stores the latest draw first. It also fixes the multiplicities of histories when the population contains repeated records.

**Figure 8 · A sample tree.** With two choices at each of two draws, four ordered leaves are possible. The repeated observations are legitimate histories.

This is our definition of the sampling model. It is suitable for proving identities by recursion. It is not a suggestion to print the experiment list for a large population. The reader may instead regard each recursive call as an instruction for summing over one additional choice. The key to that interpretation is a change of variables for a sum over a list, followed by a rule for summing lists of lists.

## Two changes of index

A preprocessing pipeline replaces a record by a transformed record. Different inputs may yield the same output, and an audit should still count the corresponding tickets separately. The operation map below keeps one output position per input. The second operation, flatMap, allows the number of outputs to depend on the input.

**Lemma 8.1 · A transformed record.** For any transformation t from records to another type and integer cost f on that type, the load of f on the mapped list equals the load of x ↦ f(t(x)) on the input list.

**Proof.** No costs occur when there are no inputs. A new head x contributes f(t(x)) on both sides. The two tail loads agree by induction.
-/

theorem riskMap (s : List α) (t : α → β) (f : β → Int) :
    riskSum (s.map t) f = riskSum s (fun x => f (t x)) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, riskSum, ih]

/-!

**Exercise 8.2 · A tray per record.** Now let t send each record to a list of outputs. Concatenate the lists in order. Show that the total cost of the resulting list is the load on the input list with each record charged the total on its own tray.

**Solution.** An empty set of trays contributes zero. Separate the head tray from the remaining trays using pooling. Retain its entire cost as the new head charge and replace the remaining sum by the induction formula.
-/

theorem riskTrays (s : List α) (t : α → List β)
    (f : β → Int) :
    riskSum (s.flatMap t) f =
      riskSum s (fun x => riskSum (t x) f) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, riskPool, riskSum, ih]

/-!
## The denominator of a probability

Write M for the length of the population and n for the requested sample length. Each item of the experiment list is itself a list. This introduces two sizes that are easy to confuse. A probability over possible histories uses the length of the outer list. The empirical risk within a given history uses the length of that inner list. We establish both sizes from the same recursion.

The integer form of the next identity lets us use it directly in comparisons of signed scores. There is a single convention at n equal to zero, even when the population is empty. The unique empty history carries the whole experiment. The positive number of draws needed for an empirical average will be specified separately.
-/

def riskCube (s : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => (riskCube s n).flatMap
    (fun xs => s.map (fun z => z :: xs))

/-!

**Theorem 8.3 · Number of histories.** For every finite population of size M and every natural n the experiment list has length M raised to n, counting positions with multiplicity.

**Proof.** At zero draws the length is one. For the next draw compute length by charging one per output. By the tray formula each old history is charged the length of the mapped population. This is M. Summing a fixed fee gives M times the previous length, which yields the next power by induction.
-/

theorem riskCubeSize (s : List α) (n : Nat) :
    ((riskCube s n).length : Int) = (s.length : Int)^n := by
  induction n with
  | zero => simp [riskCube]
  | succ n ih =>
    have t := riskTrays (riskCube s n)
      (fun xs => s.map (fun z => z :: xs)) (fun _ => 1)
    simp only [riskFlat, List.length_map, Int.mul_one, ih] at t
    rw [riskCube, t, Int.pow_succ]

/-!

**Exercise 8.4 · Length of one history.** If xs occurs in the experiment list with parameter n, prove that its length is n. Do not assume that the records in xs are distinct.

**Solution.** The sole zero-draw history is empty. For a successor, membership in the concatenated trays identifies an old history and membership in its mapped population. The latter provides a ticket prepended to that history. By induction the old length is n and the new length is its successor.
-/

theorem riskHistory (s : List α) (n : Nat) (xs : List α)
    (m : xs ∈ riskCube s n) : xs.length = n := by
  induction n generalizing xs with
  | zero =>
    simp [riskCube] at m
    simp [m]
  | succ n ih =>
    rw [riskCube] at m
    obtain ⟨ys, hy, hz⟩ := List.mem_flatMap.mp m
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hz
    simp [ih ys hy]

/-!
# 9. How often can an error hide?

Fix a prediction rule and a population of labeled observations. A test p on one observation returns true for a correct prediction. The rule is consistent with a sample if p passes every observation in it. We ask for the number of histories on which this happens. The question concerns a rule specified before the draw. Selecting the rule after seeing the history will be the issue in the next chapter.

It is useful to think of a printed inspection ticket with a colored dot for a mistake. A single dot on a sampled ticket disqualifies the rule from a competition for perfect training accuracy. In the experiment list the disqualifying event can happen at many positions. To count it, we will count its complement directly by adding one ticket at a time.

## A gate on the next tray

Denote by A the mass of p on a single draw. When we construct a new tray over one old history the old history either passes or fails. There is a simple description of how many of the new histories can pass in terms of A. We first give it for any Boolean gate b so we can later plug in the consistency of an arbitrary history.

**Lemma 9.1 · A shared gate.** The mass of tickets on which both p and a fixed Boolean b pass equals the mass of p times the mark of b.

**Proof.** When b is true, the test is unchanged and the multiplier is one. When b is false all marks vanish and the multiplier is zero. Evaluate the zero load by the fixed fee rule.
-/

theorem riskGate (s : List α) (p : α → Bool) (b : Bool) :
    riskMass s (fun x => p x && b) =
    riskMass s p * riskMark b := by
  cases b <;> simp [riskMass, riskMark, riskFlat]

/-!

**Exercise 9.2 · Count the other color.** Let M be the population length and A the mass of p. Show that the mass of tickets failing p equals M−A.

**Solution.** At each position the two complementary marks add to one. Induct on the population, adding that one to the sum of the two masses for the tail. The zero-length case has two zero masses. Moving A to the other side gives the difference.
-/

theorem riskComplement (s : List α) (p : α → Bool) :
    riskMass s (fun z => !(p z)) =
    (s.length : Int) - riskMass s p := by
  unfold riskMass
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    simp only [riskSum, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    cases hp : p x <;> simp [riskMark] at * <;> omega

/-!
## Survival through all draws

Write the consistency event with the list operation all. It returns true on an empty list. This is the boundary value needed to start the induction. For a nonempty list it asks for both the head test and the tail event. The next formula concerns exact masses, so no division by the population length appears.

For context, a finite consistency calculation is one way to approach the link between short descriptions and generalization studied by Blumer, Ehrenfeucht, Haussler and Warmuth in Occam’s Razor. Here we are still counting the survival of a single possible description. We will charge a catalogue for the freedom to choose among descriptions. Time needed to search the catalogue is outside this counting question.

**Theorem 9.3 · Exact survival count.** If the passing mass of test p is A, the mass of consistent histories in the n-draw experiment is A raised to n.

**Proof.** At zero draws the single history passes. For a successor, sum first over the old histories and then over the prepended tickets by the tray and transformation formulas. At an old history the gate lemma gives A times the mark that the old history passes. Pull out A by linearity. The remaining sum is the old survival mass, which is A raised to n by induction. Multiplying gives the successor power.
-/

theorem riskSurvive (s : List α) (p : α → Bool) (n : Nat) :
    riskMass (riskCube s n) (fun xs => xs.all p) =
    (riskMass s p)^n := by
  induction n with
  | zero => simp [riskMass, riskCube, riskSum, riskMark]
  | succ n ih =>
    have step (xs : List α) :
        riskSum (s.map (fun z => z :: xs))
          (fun ys => riskMark (ys.all p)) =
        riskMass s p * riskMark (xs.all p) := by
      rw [riskMap]
      exact riskGate s p (xs.all p)
    have t := riskLinear (riskCube s n)
      (fun xs => riskMark (xs.all p)) (fun _ => 0)
      (riskMass s p) 0
    simp only [Int.mul_zero, Int.zero_mul, Int.add_zero] at t
    unfold riskMass at ih
    rw [ih] at t
    rw [riskMass, riskCube, riskTrays]
    simp only [step]
    rw [t, Int.pow_succ, Int.mul_comm] <;> rfl

/-!

**Exercise 9.4 · The first visible error by a deadline.** Among n-draw histories, count those for which the all test returns false in terms of M, A and n. Include the case n equal to zero.

**Solution.** Apply complementation on the experiment list. Its length is M raised to n and the consistent mass is A raised to n. The difference gives the requested count. At n equal to zero both powers use the same empty-product convention.
-/

theorem riskDetected (s : List α) (p : α → Bool) (n : Nat) :
    riskMass (riskCube s n) (fun xs => !(xs.all p)) =
    (s.length : Int)^n - (riskMass s p)^n := by
  rw [riskComplement, riskCubeSize, riskSurvive]

/-!
# 10. The freedom to search

A designer is offered a menu of prediction rules. On each training run the designer may try every rule and pick a favorite using the full sample. The choice might favor high accuracy, low latency or simply an attractive diagnostic. We wish to control a specific failure. The chosen rule passes every training ticket yet passes at most B tickets in the entire population. We call such population performance poor relative to the specified cutoff B. Passing the training histories and passing the population threshold are separate tests.

Let M denote the population length, K the catalogue length and n the number of draws. On nonempty populations we will express the failure bound as a count in units of M raised to n. If the accuracy criterion concerns a fraction of errors, one can use the complementary count in Exercise 9.2 to specify poor performance. We keep B integral to make the choice of including or excluding the endpoint unambiguous.

## Preparing a uniform allowance

A fixed model with poor performance is governed by the exact count of the last chapter. A model with good performance should consume none of the failure allowance. To cover them together we need to compare powers of counts. First check the sign. Although our sums allow rebates, the passing mass has a much more restrictive range.

**Lemma 10.1 · Mass is a count.** For any list and Boolean test, the mass lies between zero and the length inclusive.

**Proof.** An empty list has zero mass. On adding one ticket the mark increases the total by either zero or one, while the length increases by exactly one. Both bounds persist by induction.
-/

theorem riskRange (s : List α) (p : α → Bool) :
    0 ≤ riskMass s p ∧ riskMass s p ≤ (s.length : Int) := by
  unfold riskMass
  induction s with
  | nil => simp [riskSum]
  | cons x xs ih =>
    simp only [riskSum, List.length_cons, Int.natCast_add,
      Int.natCast_one]
    unfold riskMark at *
    split <;> omega

/-!

**Exercise 10.2 · Uniform allowance.** If 0 ≤ a ≤ b are integers, prove for every natural exponent n that a raised to n is no greater than b raised to n.

**Solution.** Both initial powers are one. In the induction step multiply the old comparison by the nonnegative a. Then replace the last factor a by b, using nonnegativity of the old power of b. This gives the comparison for the successor exponent.
-/

theorem riskPower (a b : Int) (n : Nat)
    (ha : 0 ≤ a) (hab : a ≤ b) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih hab ha (Int.pow_nonneg (by omega))

/-!
## A learner can be arbitrary within the catalogue

For a given rule k, test a history by asking if all its tickets pass and if the population passing mass of k is at most B. The second part is constant across histories for fixed k. The same formula makes sense with k replaced by a choice depending on the history. This is a change in the order of the inputs. Our proof keeps the population test inside the event so that it accounts only for bad choices.
-/

def riskPoor (s : List α) (p : H → α → Bool)
    (B : Int) (k : H) (xs : List α) :=
  xs.all (p k) && decide (riskMass s (p k) ≤ B)

/-!

**Theorem 10.3 · Consistent selection.** Let B be nonnegative. Suppose the selector A returns a catalogue member on every history in the n-draw experiment. The mass of histories on which A returns a consistent but poor model is at most K times B raised to n.

**Proof.** Fix k. On the poor side of the population comparison its failure mass is its passing count raised to n by the shared gate and survival formulas. This is at most B raised to n by the preceding exercise. On the other side the gate shuts, giving zero. Now every targeted history has a witness in the catalogue, namely the selector's output there. Apply Exercise 7.4 with the common allowance B raised to n.
-/

theorem riskSelect (s : List α) (c : List H)
    (p : H → α → Bool) (A : List α → H)
    (B : Int) (n : Nat) (hb : 0 ≤ B)
    (mem : ∀ xs ∈ riskCube s n, A xs ∈ c) :
    riskMass (riskCube s n)
      (fun xs => riskPoor s p B (A xs) xs) ≤
    (c.length : Int)*B^n := by
  apply riskCover _ c (riskPoor s p B) (B^n)
  · intro k _
    unfold riskPoor
    rw [riskGate, riskSurvive]
    by_cases h : riskMass s (p k) ≤ B
    · simp only [riskMark, decide_eq_true h, ↓reduceIte,
        Int.mul_one]
      exact riskPower _ _ _ (riskRange s (p k)).1 h
    · simpa [riskMark, h] using (Int.pow_nonneg (m := n) hb)
  · intro xs hx he
    exact ⟨A xs, mem xs hx, he⟩

/-!

**Exercise 10.4 · Halving the passing fraction.** Let F be any integer satisfying F ≤ K times B raised to n. If K and B are nonnegative and twice B is at most M, prove the cleared bound that two raised to n times F is at most K times M raised to n.

**Solution.** Multiply the given comparison by the nonnegative power of two. Regroup the right side as K times the n-th power of twice B. Apply monotonicity of powers and then multiply by K. This statement is in count units and also covers a zero denominator.
-/

theorem riskHalf (F K B M : Int) (n : Nat)
    (hk : 0 ≤ K) (hb : 0 ≤ B) (h : 2*B ≤ M)
    (t : F ≤ K*B^n) : 2^n*F ≤ K*M^n := by
  have a := Int.mul_le_mul_of_nonneg_left t
    (Int.pow_nonneg (m := n) (show (0 : Int) ≤ 2 by decide))
  have b := Int.mul_le_mul_of_nonneg_left
    (riskPower (2*B) M n (by omega) h) hk
  rw [Int.mul_pow] at b
  rw [Int.mul_left_comm] at a
  exact Int.le_trans a b

/-!
# 11. A message and a validation sample

A team proposes to send a compressed model to a second laboratory. The recipient already has a small training archive. A message k identifies a recipe that turns the archive into a prediction test. The sender can see a validation sample when choosing the message. Should the cost of the search depend on every model that might ever be constructed from every possible archive?

**Figure 11 · Separate roles.** Freeze the archive before a validation draw. A message can choose one entry in the catalogue generated by the archive.

We will count a two-stage experiment in which a fresh validation sample accompanies each archive. We require the same list of possible validation histories, with the same multiplicities, at each fixed archive. The receiver builds its test from the archive and the message alone. These are mathematical restrictions on what the receiver sees. The sender retains the freedom to choose the message after reading the validation history.

## Product lists

The first experiment can have arbitrary ticket type U. An element u can itself be a list of retained records. The second experiment has type V, later specialized to a validation history. Form a list of pairs by giving each u its own copy of the full second list. This is our meaning of independently drawing the two parts. We shall bound the total over pairs by applying a bound within each copy. A message catalogue may be used differently in different copies.
-/

def riskPairs (a : List U) (b : List V) :=
  a.flatMap (fun u => b.map (fun v => (u,v)))

/-!

**Lemma 11.1 · Slice a product event.** For a Boolean event p on pairs, its mass in the product list equals the load on the first list that charges each u the mass of v with p(u,v) true in the second list.

**Proof.** Apply the tray rule to the list of pairs. Within each tray use the change of variables for the map v ↦ (u,v). The inner sum of marks is exactly the specified mass at u.
-/

theorem riskSlice (a : List U) (b : List V)
    (p : U × V → Bool) :
    riskMass (riskPairs a b) p =
    riskSum a (fun u => riskMass b (fun v => p (u,v))) := by
  unfold riskPairs riskMass
  rw [riskTrays]
  simp only [riskMap]

/-!

**Exercise 11.2 · A uniform bound over archives.** Suppose every u in the first list has a slice of mass at most D. Show that the total event mass is at most the first length times D.

**Solution.** Slice the product. On the first list, dominate each slice charge by a fixed fee D. Summing the comparison gives the result after evaluating that fee by Exercise 1.2.
-/

theorem riskSlices (a : List U) (b : List V)
    (p : U × V → Bool) (D : Int)
    (h : ∀ u ∈ a, riskMass b (fun v => p (u,v)) ≤ D) :
    riskMass (riskPairs a b) p ≤ (a.length : Int)*D := by
  rw [riskSlice, ← riskFlat]
  exact riskMono _ _ _ h

/-!
## Counting messages in place of possible models

Let an archive have k tickets drawn with replacement and the validation history have n tickets. Write M for population size and K for the number of available messages. For an archive u and message h the predicate p(u,h,z) is true exactly when the reconstructed rule succeeds on observation z. A selector A can use both u and the validation list v. We require A to return a listed message on the experiment. We test consistency only on v.

This is a restricted compression model. Archive positions are fixed by the experimental design, and the receiver is given their contents. No claim about a compression scheme that itself chooses retained positions from the combined sample is needed. The question here is how many validation histories can be fooled by selecting from descriptions that use this shared information.

**Theorem 11.3 · Validation with shared data.** Let B be nonnegative. The mass of experiment pairs on which the reconstructed rule passes the whole validation list but passes at most B population tickets is at most M raised to k times K times B raised to n.

**Proof.** Fix the archive. Now each listed message determines a single predicate on observations. The selector with this archive fixed is allowed to see the whole validation history. Theorem 10.3 bounds the mass on this slice by K times B raised to n. Use the preceding exercise to sum over archives. Their number is M raised to k by the history count.
-/

theorem riskMessage (s : List α) (c : List H)
    (p : List α → H → α → Bool)
    (A : List α → List α → H)
    (B : Int) (k n : Nat) (hb : 0 ≤ B)
    (mem : ∀ u ∈ riskCube s k, ∀ v ∈ riskCube s n,
      A u v ∈ c) :
    riskMass (riskPairs (riskCube s k) (riskCube s n))
      (fun w => riskPoor s (p w.1) B (A w.1 w.2) w.2) ≤
    (s.length : Int)^k*((c.length : Int)*B^n) := by
  rw [← riskCubeSize]
  apply riskSlices
  intro u hu
  exact riskSelect s c (p u) (A u) B n hb (mem u hu)

/-!
## An information leak

If the receiver has the validation history as well as the archive, the reconstructed rule might depend on the very list on which it is judged. A one-bit population suffices to expose the problem. Use one validation ticket. Define a leaked rule whose passing predicate asks whether an observation occurs in that validation history. In the following exercise the message alphabet has one symbol, so no choice needs to be encoded. We test the inequality one would get by pretending that the leaked rule was fixed.

**Exercise 11.4 · Memorizing the test ticket.** For the population consisting of false and true once each, compute the mass of one-ticket histories on which the leaked rule is consistent and passes at most one population ticket. Compare to the allowance for one predetermined model at B = 1.

**Solution.** The two histories each pass the test. On either of them the rule accepts exactly its one stored bit. The count is therefore two, strictly greater than the single-model allowance one. This is a count of the leaked experiment, where reconstruction accesses the validation list directly.
-/

theorem riskLeak :
    let s := [false,true]
    let p := fun xs : List Bool => fun z => xs.contains z
    let e := fun xs : List Bool => riskPoor s p 1 xs xs
    riskMass (riskCube s 1) e = 2 ∧
      (1 : Int)*1^1 < riskMass (riskCube s 1) e := by
  decide

/-!
# 12. Centering a noisy score

A rule for stopping production may occasionally be wrong even on the training data we would most like to see. In the presence of noisy labels we would like a guarantee that does not demand a perfect training record. Return to the two scoreboards. The question becomes how often a score computed on the sample deviates substantially from the population score. We will build a finite second-moment calculation for this purpose.

Fix one integer cost function f on a population s. Write M for its length and T for the total of f on it. To measure deviations without fractions give each record z the signed charge g(z) = M f(z)−T. One such charge compares a single cost with the population benchmark. The sum of such charges compares two totals with different denominators. A ticket whose cost is below average can now help offset one whose cost is above.

## The role of a common denominator

Let xs be an observed list of length m. We will use the score M times the observed total on the training board and m times T on the population board. This puts the two in units of the product mM for nonempty lists. The use of T in defining the centered charge is for the analysis. In an audit in which the population is unknown, constructing these charges would itself require further information.
-/

def riskCenter (s : List α) (f : α → Int) (z : α) :=
  (s.length : Int)*f z - riskSum s f

def riskEnergy (s : List α) (g : α → Int) :=
  riskSum s (fun z => (g z)^2)

/-!

**Lemma 12.1 · The two boards on one scale.** The load of the centered charge on any list xs equals M times its observed load of f minus the length of xs times T.

**Proof.** Apply the two-account formula to f and the constant T with coefficients M and minus one. The total of the constant is the length of xs times T. This yields the claimed difference, regardless of whether xs was sampled from s.
-/

theorem riskBoards (s xs : List α) (f : α → Int) :
    riskSum xs (riskCenter s f) =
    (s.length : Int)*riskSum xs f -
      (xs.length : Int)*riskSum s f := by
  have h := riskLinear xs f (fun _ => riskSum s f)
    (s.length : Int) (-1)
  unfold riskCenter
  simpa [riskFlat, Int.sub_eq_add_neg] using h

/-!

**Exercise 12.2 · Balance the population.** Prove that the centered load on the population itself is zero. Include the empty population.

**Solution.** Substitute s for xs. The two products are now both MT. Their difference is zero, without a division by M.
-/

theorem riskCentered (s : List α) (f : α → Int) :
    riskSum s (riskCenter s f) = 0 := by
  rw [riskBoards]
  omega

/-!
## A sum of squares that can be audited

Call the sum of squared charges the energy of a list with respect to that charge. Write Q for the energy of f on the population. To audit the variability of a cost rule an analyst might receive only M,T,Q. The next formula specifies what centered energy can be recovered from these three numbers. The leading power of M reflects our decision to clear denominators inside each charge.

**Theorem 12.3 · Exact centered energy.** For every finite population and every integer score f the energy of its centered charge equals M times the difference MQ−T².

**Proof.** Expand (M f(z)−T)² into M² f(z)²−2MT f(z)+T². The two-account formula on the first two terms gives M²Q−2MT². The last term contributes MT² by the fixed fee identity. Adding and collecting terms gives M(MQ−T²).
-/

theorem riskVariance (s : List α) (f : α → Int) :
    riskEnergy s (riskCenter s f) =
    (s.length : Int)*((s.length : Int)*riskEnergy s f -
      (riskSum s f)^2) := by
  let M : Int := s.length
  let T := riskSum s f
  let F := fun z => (f z)^2
  let W := fun z => M^2*F z + (-2*M*T)*f z
  have t : (fun z => (riskCenter s f z)^2) =
      (fun z => 1*W z + 1*T^2) := by
    funext z
    unfold W F M T riskCenter
    grind
  have u : riskSum s W =
      M^2*riskEnergy s f + (-2*M*T)*T :=
    riskLinear s F f (M^2) (-2*M*T)
  rw [riskEnergy, t, riskLinear s W (fun _ => T^2),
    u, riskFlat]
  unfold M T
  grind

/-!
A prediction error has mark zero or one. Its energy is especially convenient because each mark equals its square. We seek an upper bound depending only on population size. Rather than rounding a location such as half a ticket, the following question asks for a bound and an identity measuring all the slack in it. The identity will keep track of what is lost by applying the same bound to every model.

**Exercise 12.4 · Binary energy.** Let T be the mass of an error event and E the centered energy of its marks on M tickets. Show that 4E + M(M−2T)² = M³ and deduce 4E ≤ M³.

**Solution.** The uncentered energy is T by checking the two Boolean cases. Insert Q = T in the centered energy formula. Expand the correction term M(M−2T)². Its terms in T cancel the four copies of the energy. The correction is nonnegative because M is nonnegative and the other factor is a square.
-/

theorem riskBinary (s : List α) (p : α → Bool) :
    let M : Int := s.length
    let T := riskMass s p
    let E := riskEnergy s (riskCenter s (fun z => riskMark (p z)))
    4*E + M*(M-2*T)^2 = M^3 ∧ 4*E ≤ M^3 := by
  let f := fun z => riskMark (p z)
  have t : (fun z => (f z)^2) = f := by
    funext z
    unfold f
    cases p z <;> decide
  have u : riskEnergy s f = riskSum s f := by
    rw [riskEnergy, t]
  let M : Int := s.length
  have v : 4*riskEnergy s (riskCenter s f) +
      M*(M-2*riskSum s f)^2 = M^3 := by
    rw [riskVariance, u]
    unfold M
    grind
  have b := Int.mul_nonneg (show 0 ≤ M by unfold M; omega)
    (Int.sq_nonneg (M-2*riskSum s f))
  exact ⟨v, show 4*riskEnergy s (riskCenter s f) ≤ M^3 by omega⟩

/-!
# 13. Repeating a centered experiment

We have a single-ticket fluctuation g whose population load is zero. For an old history xs write u for its accumulated charge, the sum of g along that history. At the next draw the possible totals are g(z)+u as z ranges through the population. Our question concerns the sum of the squares of these new totals over every old history and possible next draw.

There are two uses of a sum in that question. Inside the square we add signed charges along a particular history. Outside the square we add nonnegative values over different histories. Exchanging the order in which the square and the first sum are taken would change what is being measured. The next lemma is the step at which the product structure of the sample space will matter.

## A single old total

Write E for the energy of g on s and M for the size of s. In the next result u can be any signed integer. It will be important to allow it to be different at each old history. The argument takes u as fixed when processing the full list of choices available for the additional draw.

**Lemma 13.1 · Shift a balanced charge.** If the load of g on the population is zero, the energy of the charge g+u is E+Mu² for every integer u.

**Proof.** Expand the square as g²+2ug+u². The two-account rule applied to the first two terms gives E plus twice u times the zero load. Add the fixed charge u² for each of the M records. The result is E+Mu².
-/

theorem riskShift (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (u : Int) :
    riskEnergy s (fun z => g z+u) =
    riskEnergy s g + (s.length : Int)*u^2 := by
  let F := fun z => (g z)^2
  let W := fun z => 1*F z + (2*u)*g z
  have t : (fun z => (g z+u)^2) =
      (fun z => 1*W z + 1*u^2) := by
    funext z
    unfold W F
    grind
  have v : riskSum s W = riskEnergy s g := by
    unfold W
    rw [riskLinear, h, Int.mul_zero, Int.add_zero, Int.one_mul]
    rfl
  rw [riskEnergy, t, riskLinear s W (fun _ => u^2), v,
    riskFlat, Int.one_mul, Int.one_mul]

/-!
## From an individual tray to every history

Use D(n) for the energy on the experiment list of the map sending a history to its accumulated charge. The input to this map is itself a list. For example, in the two-ticket history containing z followed by w the quantity squared is g(z)+g(w). In an implementation one might maintain the total while reading a sample. Our proof evaluates it by the head and tail recursion of Chapter 1 so that it matches the construction of the experiment list.
-/

def riskPath (s : List α) (g : α → Int) (n : Nat) :=
  riskEnergy (riskCube s n) (fun xs => riskSum xs g)

/-!

**Exercise 13.2 · The initial energy.** Determine D(0) for any population and any g. Does this require a zero-load hypothesis?

**Solution.** There is one history. Its accumulated charge is the sum over the empty list, namely zero. Its squared charge is zero as well. Thus D(0) vanishes without any restriction on the charge function.
-/

theorem riskPathZero (s : List α) (g : α → Int) :
    riskPath s g 0 = 0 := by
  simp [riskPath, riskEnergy, riskCube, riskSum]

/-!
The induction step has two contributions. Each old history receives a new tray containing a full copy of the single-ticket experiment. Its current squared charge also appears once for each possible next record. The two contributions involve the sizes of different lists, respectively the number of old histories and the number of choices per history. Keeping both factors visible makes it possible to check the count when n is zero.

**Theorem 13.3 · Second-moment recursion.** For a charge with zero population load, D(n+1) equals M raised to n times E plus M times D(n).

**Proof.** Use the tray formula to sum over old histories. Within one tray transform the cost on a prepended history into the square of g(z)+u. By Lemma 13.1 the sum over the tray is E+Mu². Sum these two accounts over old histories. The fixed fee E occurs M raised to n times and the remaining account totals M times the old energy.
-/

theorem riskPathStep (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (n : Nat) :
    riskPath s g (n+1) =
    (s.length : Int)^n*riskEnergy s g +
      (s.length : Int)*riskPath s g n := by
  let F := fun xs => (riskSum xs g)^2
  let M : Int := s.length
  let E := riskEnergy s g
  have tray (xs : List α) :
      riskSum (s.map (fun z => z :: xs)) F =
      1*E + M*F xs := by
    rw [riskMap, Int.one_mul]
    exact riskShift s g h (riskSum xs g)
  change riskSum (riskCube s (n+1)) F =
    M^n*E + M*riskSum (riskCube s n) F
  rw [riskCube, riskTrays]
  simp only [tray]
  rw [riskLinear (riskCube s n) (fun _ => E) F, riskFlat,
    riskCubeSize, Int.one_mul]

/-!

**Exercise 13.4 · Solve the recurrence.** Assume g has zero population load. For each positive sample length n+1 prove that D(n+1) is exactly (n+1) times M raised to n times E. Give a proof that involves no cancellation of a power of M.

**Solution.** At one draw the recursion gives E from the single empty history and the old zero energy. In the induction step the new fixed account contributes M raised to n+1 times E. The old energy multiplied by M contributes n+1 copies of this same quantity. Together these give n+2 copies. This proof also evaluates the expression when the population is empty.
-/

theorem riskPathExact (s : List α) (g : α → Int)
    (h : riskSum s g = 0) (n : Nat) :
    riskPath s g (n+1) =
    ((n : Int)+1)*(s.length : Int)^n*riskEnergy s g := by
  induction n with
  | zero => simp [riskPathStep s g h, riskPathZero]
  | succ n ih =>
    rw [riskPathStep s g h, ih, Int.pow_succ]
    simp only [Int.natCast_add, Int.natCast_one]
    grind

/-!
# 14. From squared deviations to exception counts

The auditor wants to identify a set of unreliable training samples. For a fixed score f take the absolute deviation of the two boards, in the common units of Chapter 12. Flag a history if the deviation is strictly greater than a chosen integer d. This choice of a strict comparison will leave an inclusive interval of radius d on every history that escapes the flag.

**Figure 14 · Pricing a deviation.** A lower charge on every exceptional history converts an upper bound on the total squared deviation into a count.

A squared deviation is a resource for counting flags. An unflagged history can still have substantial squared deviation, and our bound will make no use of that contribution. A flagged history must contribute enough by itself to justify its mark. The method is useful even when the costs assigned to different records differ by orders of magnitude. The final bound will depend on the energy of their centered charges.

## A pointwise certificate

The Boolean test below accepts a signed integer u on either of two conditions, u exceeds d or u falls below minus d. For d nonnegative these are disjoint possibilities. The test is deliberately symmetric. For instance, an unusually optimistic estimate when proposing a new policy and an unusually pessimistic estimate when judging an alternative can both harm model selection.
-/

def riskOut (d u : Int) := decide (d < u ∨ u < -d)

/-!

**Lemma 14.1 · Pay for a flag.** If d is nonnegative, d² times the mark of the test on any integer u is at most u².

**Proof.** With no flag the left side vanishes. With a high flag we have u ≥ d ≥ 0 so multiplying the inequality by itself gives u² ≥ d². With a low flag use −u ≥ d ≥ 0 in the same argument and observe that the sign disappears on squaring.
-/

theorem riskPay (d u : Int) (hd : 0 ≤ d) :
    d^2*riskMark (riskOut d u) ≤ u^2 := by
  unfold riskMark riskOut
  split
  next h =>
    rw [Int.mul_one]
    rcases of_decide_eq_true h with hi | lo
    · have t := Int.mul_le_mul (show d ≤ u by omega)
        (show d ≤ u by omega) hd (by omega)
      grind
    · have t := Int.mul_le_mul (show d ≤ -u by omega)
        (show d ≤ -u by omega) hd (by omega)
      grind
  next =>
    rw [Int.mul_zero]
    exact Int.sq_nonneg _

/-!

**Exercise 14.2 · Finite second-moment inequality.** Let g assign any integer to each experiment in a list a. Bound d² times the mass of experiments for which g is flagged by the energy of g on a, for d nonnegative.

**Solution.** Apply the pointwise certificate at each experiment. Dominance on the support bounds the total charges by the energy. The coefficient d² can be pulled out by the linearity identity, using a zero second account. The remaining sum of marks is the flagged mass.
-/

theorem riskSecond (a : List U) (g : U → Int)
    (d : Int) (hd : 0 ≤ d) :
    d^2*riskMass a (fun x => riskOut d (g x)) ≤
    riskEnergy a g := by
  let m := fun x => riskMark (riskOut d (g x))
  have h := riskLinear a m (fun _ => 0) (d^2) 0
  simp only [Int.zero_mul, Int.add_zero] at h
  change d^2*riskSum a m ≤ _
  rw [← h]
  exact riskMono a _ _ (fun x _ => riskPay d (g x) hd)

/-!
## The exception list for a fixed policy

The count we need is over whole samples, whereas the energy we would like to use is on the population of individual tickets. This is where the exact repetition formula enters. The exponent of M depends on the number of free coordinates left when one draw contributes its own single-ticket energy. We will use sample size n+1 so that the exponent is a natural number even with one draw.

We write the deviation event with a sum of centered charges. By Lemma 12.1 this is exactly the difference between the sample and population boards at the observed length. One can therefore test the event by either formula. The input score f is fixed throughout this calculation. We will need an additional argument before substituting a predictor learned from this history.
-/

def riskException (s : List α) (f : α → Int)
    (d : Int) (xs : List α) :=
  riskOut d (riskSum xs (riskCenter s f))

/-!

**Theorem 14.3 · One policy on a product experiment.** Let E be the population energy of the centered charge for f. For d nonnegative, d² times the mass of exceptional histories with n+1 draws is at most (n+1) times M raised to n times E.

**Proof.** Apply the preceding second-moment inequality to the experiment list with the history score given by the load of the centered charge. Its energy is D(n+1) in the notation of Chapter 13. The centered charge has zero population load by Exercise 12.2. The exact formula of Exercise 13.4 therefore evaluates this energy as the stated right side.
-/

theorem riskFixed (s : List α) (f : α → Int)
    (d : Int) (hd : 0 ≤ d) (n : Nat) :
    d^2*riskMass (riskCube s (n+1)) (riskException s f d) ≤
    ((n : Int)+1)*(s.length : Int)^n *
      riskEnergy s (riskCenter s f) := by
  rw [← riskPathExact s _ (riskCentered s f) n]
  exact riskSecond _ (fun xs => riskSum xs (riskCenter s f))
    d hd

/-!
## An integer allowance

A later audit will compare many models. To keep the eventual sum of allowances integral we round each separate allowance down. This requires a positive threshold. A tolerance of zero still defines an event but does not support division by the price of a flag. We allow a common upper bound V on the individual energies, which can also be useful when the detailed population score distribution varies from one model to another.

**Exercise 14.4 · Convert a moment bound into a count.** Assume d is positive and the centered energy for f is at most V. Bound the exceptional mass on n+1 draws by the integer quotient of (n+1) times M raised to n times V by d², rounded down.

**Solution.** Multiply the energy comparison by the nonnegative factor (n+1) times M raised to n. Compose with Theorem 14.3. The square d² is positive. For integer counts the inequality after multiplication by this positive divisor is equivalent to the comparison with the floor quotient.
-/

theorem riskAllowance (s : List α) (f : α → Int)
    (d V : Int) (n : Nat) (hd : 0 < d)
    (hv : riskEnergy s (riskCenter s f) ≤ V) :
    riskMass (riskCube s (n+1)) (riskException s f d) ≤
    (((n : Int)+1)*(s.length : Int)^n*V) / d^2 := by
  have hsq : 0 < d^2 := by
    rw [show d^2 = d*d by grind]
    exact Int.mul_pos hd hd
  apply (Int.le_ediv_iff_mul_le hsq).mpr
  rw [Int.mul_comm]
  apply Int.le_trans (riskFixed s f d (by omega) n)
  apply Int.mul_le_mul_of_nonneg_left hv
  exact Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))

/-!
# 15. A guarantee for the trained predictor

The inspector must finally choose a policy on the evidence of a training history. Which question can an auditor answer before seeing that history? We will count runs on which the training choice has population risk substantially worse than some catalogue entry. The competing entry is allowed to vary from one run to the next.

Keep an initial entry a and a list c of challengers. Each entry h specifies a cost f(h,z) on an observation z. Put M equal to the population size, m equal to the training length and K equal to the length of the full catalogue, including a. All costs are integers. We compare the population board P(h) = m times the population load with the training board S(h) = M times the observed load. The rule under study scans the training board by the strict improvement procedure of Chapter 5.

## Uniformity before selection

The gap between the two boards is measured in common units. As a first step forget the selection rule and look only at the event that some gap leaves the band from −d to d. Different models may be inaccurate on precisely the same histories. The union argument allows for that overlap. We retain a single upper bound V for all centered energies to make the size of the catalogue visible.

For further reading, the paper of Vapnik and Chervonenkis on uniform convergence of relative frequencies asks how a whole family of events can be assessed from the same data. Here the family is supplied explicitly as a finite list. We count its entries, including repetitions, and make no assumption about the patterns it can induce on unseen observations.
-/

def riskAlarm (s : List α) (c : List H)
    (f : H → α → Int) (d : Int) (xs : List α) :=
  c.any (fun h => riskException s (f h) d xs)

def riskBudget (M V d : Int) (n : Nat) :=
  (((n : Int)+1)*M^n*V) / d^2

/-!

**Theorem 15.1 · Uniform deviation.** Suppose d is positive and every entry in a catalogue of size K has centered population energy at most V. In the experiment with n+1 draws the mass of histories with any exceptional entry is at most K times the floor of (n+1) times M raised to n times V divided by d².

**Proof.** For each entry use Exercise 14.4 to bound its exception mass by the same integer budget. Apply the finite union theorem with that budget as constant allowance. Its total is the catalogue length times the budget.
-/

theorem riskUniform (s : List α) (c : List H)
    (f : H → α → Int) (d V : Int) (n : Nat)
    (hd : 0 < d)
    (hv : ∀ h ∈ c, riskEnergy s (riskCenter s (f h)) ≤ V) :
    riskMass (riskCube s (n+1)) (riskAlarm s c f d) ≤
    (c.length : Int)*riskBudget s.length V d n := by
  rw [← riskFlat]
  exact riskUnion _ c (fun h => riskException s (f h) d) _
    (fun h hm => riskAllowance s (f h) d V n hd (hv h hm))

/-!
## The audit event

Define the failure event by asking whether some entry beats the training choice on the population board by strictly more than 2d. To evaluate this event one would need the population. The training algorithm uses only the observed score for each candidate and the common population size in this formulation. The population board is part of the mathematical audit.

The next step connects two searches over the catalogue. The first searches for a population improvement on the selected model. The second searches for any entry whose training score left its tube. The searches need not use the same witness. This is why the certificate is expressed as an implication between events.
-/

def riskPop (s xs : List α) (f : H → α → Int) (h : H) :=
  (xs.length : Int)*riskSum s (f h)

def riskTrain (s xs : List α) (f : H → α → Int) (h : H) :=
  (s.length : Int)*riskSum xs (f h)

def riskFailure (s : List α) (a : H) (c : List H)
    (f : H → α → Int) (d : Int) (xs : List α) :=
  let P := riskPop s xs f
  let w := riskPick (riskTrain s xs f) a c
  (a :: c).any (fun h => decide (P h+2*d < P w))

/-!

**Exercise 15.2 · A bad selection triggers an alarm.** On any population and observed list, show that a failure of the selected model implies an exception somewhere in the full catalogue.

**Solution.** Suppose there is no alarm. For each entry the centered sum is between −d and d. By Lemma 12.1 this sum is the training board minus the population board. These comparisons give the tube of Chapter 6. The selected score on the population board is thus at most each competing score plus 2d, contradicting the witness in the failure event.
-/

theorem riskWitness (s xs : List α) (a : H) (c : List H)
    (f : H → α → Int) (d : Int)
    (hf : riskFailure s a c f d xs = true) :
    riskAlarm s (a :: c) f d xs = true := by
  apply Decidable.byContradiction
  intro no
  have tube : riskTube (a :: c) (riskPop s xs f)
      (riskTrain s xs f) d := by
    intro h hm
    have ok : ¬riskException s (f h) d xs = true :=
      fun he => no (List.any_eq_true.mpr ⟨h, hm, he⟩)
    unfold riskException riskOut at ok
    rw [riskBoards, decide_eq_true_eq] at ok
    unfold riskTrain riskPop
    omega
  unfold riskFailure at hf
  obtain ⟨h, hm, e⟩ := List.any_eq_true.mp hf
  exact Int.not_lt_of_ge (riskTubeERM a c _ _ d tube h hm)
    (of_decide_eq_true e)

/-!

**Theorem 15.3 · Excess risk of the training choice.** With positive d and centered energy at most V for every entry of the full catalogue, the failure mass on n+1 draws is at most K times the integer budget from Theorem 15.1.

**Proof.** Enlarge the failure event to the alarm event by the preceding implication on every history. The uniform deviation bound applies to the full catalogue, including the starting entry, and gives the claimed count.
-/

theorem riskLearn (s : List α) (a : H) (c : List H)
    (f : H → α → Int) (d V : Int) (n : Nat)
    (hd : 0 < d)
    (hv : ∀ h ∈ a :: c,
      riskEnergy s (riskCenter s (f h)) ≤ V) :
    riskMass (riskCube s (n+1)) (riskFailure s a c f d) ≤
    ((a :: c).length : Int)*riskBudget s.length V d n := by
  apply Int.le_trans _ (riskUniform s (a :: c) f d V n hd hv)
  exact riskEnlarge _ _ _ (fun xs _ => riskWitness s xs a c f d)

/-!
## A rate in ordinary error units

For the final calculation let errors be Boolean. The score function is the mark of the error, with one for a wrong prediction. Take a population with M positive and an observed list of size m = n+1. We express a target half-width as a positive fraction A/B and choose a positive integer d satisfying Bd = AmM. This restriction states exactly which tolerances are represented on the grid. The population board comparison in the definition of failure therefore uses a tolerance of twice A/B in average cost units.

Write F for the number of failure histories. Its denominator as a frequency is M raised to m. We will bound this fraction by K times B² divided by 4mA². The proof keeps all factors on their respective sides of an integer inequality. This avoids reading a quotient of integers rounded down as a probability.

**Exercise 15.4 · A binary generalization rate.** For positive integers A, B, d and M satisfying Bd = AmM with m = n+1, prove that m(2A)² times F is at most B² times K times M raised to m, for every catalogue of Boolean error tests with an initial entry.

**Solution.** By Exercise 12.4 every centered energy is at most V, the integer quotient of M³ by four. Apply Theorem 15.3. Multiply by d² and use that the floor budget times its divisor is at most its numerator. This gives Fd² ≤ Km times M raised to n times V. Multiply by four and use 4V ≤ M³. Now multiply by B². Substitution of Bd = AmM makes the left side mM² times m(2A)²F. The right side is mM² times B²K times M raised to n+1. Cancel the positive factor mM².
-/

theorem riskBinaryRate (s : List α) (a : H) (c : List H)
    (p : H → α → Bool) (A B d : Int) (n : Nat)
    (hs : 0 < s.length) (_ha : 0 < A) (_hb : 0 < B)
    (hd : 0 < d)
    (ratio : B*d = A*((n : Int)+1)*(s.length : Int)) :
    let f := fun h z => riskMark (p h z)
    let F := riskMass (riskCube s (n+1)) (riskFailure s a c f d)
    ((n : Int)+1)*(2*A)^2*F ≤
      B^2*((a :: c).length : Int)*(s.length : Int)^(n+1) := by
  let M : Int := s.length
  let m : Int := (n : Int)+1
  let K : Int := (a :: c).length
  let f := fun h z => riskMark (p h z)
  let F := riskMass (riskCube s (n+1)) (riskFailure s a c f d)
  let V := M^3/4
  have hv (h : H) (_ : h ∈ a :: c) :
      riskEnergy s (riskCenter s (f h)) ≤ V := by
    apply (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 4)).mpr
    rw [Int.mul_comm]
    exact (riskBinary s (p h)).2
  have hM : 0 < M := by unfold M; omega
  have hm : 0 < m := by unfold m; omega
  have hk : 0 ≤ K := by unfold K; omega
  have hsq : 0 < d^2 := by
    rw [show d^2 = d*d by grind]
    exact Int.mul_pos hd hd
  have l : F ≤ K*((m*M^n*V)/d^2) :=
    riskLearn s a c f d V n hd hv
  have q : F*d^2 ≤ K*(m*M^n*V) := by
    apply Int.le_trans
      (Int.mul_le_mul_of_nonneg_right l (Int.sq_nonneg d))
    rw [Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left
      (Int.ediv_mul_le _ (by omega)) hk
  have u : V*4 ≤ M^3 := Int.ediv_mul_le _ (by decide)
  have nn : 0 ≤ K*(m*M^n) :=
    Int.mul_nonneg hk (Int.mul_nonneg (by omega)
      (Int.pow_nonneg (by omega)))
  have t : 4*(F*d^2) ≤ K*(m*M^n*M^3) := by
    have e := Int.mul_le_mul_of_nonneg_left u nn
    have r := Int.mul_le_mul_of_nonneg_left q
      (by decide : (0 : Int) ≤ 4)
    grind
  change B*d = A*m*M at ratio
  have eq : m*M^2*(m*(2*A)^2*F) = B^2*(4*(F*d^2)) := by
    rw [show B^2*(4*(F*d^2)) = 4*F*(B*d)^2 by grind, ratio]
    grind
  have pos : 0 < m*M^2 := by
    rw [show M^2 = M*M by grind]
    exact Int.mul_pos hm (Int.mul_pos hM hM)
  change m*(2*A)^2*F ≤ B^2*K*M^(n+1)
  apply Int.le_of_mul_le_mul_left _ pos
  rw [eq, Int.pow_succ M n]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left t
    (Int.sq_nonneg B))
  grind

/-!
# 16. A prediction before the label

Imagine watching a stream of decisions about whether a packet will arrive on time. At the moment of prediction one can see earlier delivery outcomes and the route of the current packet. The present outcome becomes available only after a decision has been recorded. A table of features and labels by itself does not encode this order of access. How should a mathematical experiment represent the information the predictor can use?

**Figure 16 · Information before action.** The prediction may see the preceding log and current features. The label enters the log only after the decision.

## The record of a round

Use a type X for the possible observations and a Boolean for each outcome. Read true as a positive decision and false as a negative one. An observation with its revealed label will be a pair. A transcript is a finite list of these pairs in time order. To evaluate a rule we supply two separate arguments, the past transcript and the current observation. The current label appears only in the scoring operation and in the history at the following round.

A deterministic rule can use the entire supplied history. Later rules will store much smaller states. We start with this deliberately unrestricted type in order to ask a lower bound question. Can an opponent force errors even against a rule that forgets nothing? First we need a count whose behavior under cutting and joining experiments is fully specified.
-/

abbrev OlLog (X : Type) := List (X × Bool)
abbrev OlRule (X : Type) := OlLog X → X → Bool

def olBit (b y : Bool) : Nat := if b = y then 0 else 1

def olLoss {X : Type} (p : OlRule X) (h : OlLog X) :
    OlLog X → Nat
  | [] => 0
  | (x,y) :: t =>
    olBit (p h x) y + olLoss p (h ++ [(x,y)]) t

/-!

**Lemma 16.1 · Binary loss.** For every prediction and label the loss is zero exactly on agreement. It is one exactly on disagreement.

**Proof.** Fix the two bits. There are two equal pairs and two unequal pairs. Evaluation of the definition on each of the four pairs gives the stated two equivalences.
-/

theorem olInvoice (b y : Bool) :
    (olBit b y = 0 ↔ b = y) ∧ (olBit b y = 1 ↔ b ≠ y) := by
  cases b <;> cases y <;> decide

/-!
## Where a history begins

Think of h as a training prefix on which scoring has already stopped and t as a test sequence on which labels are revealed between calls. The function olLoss p h t charges no losses for the prefix. It does allow p to use the prefix when predicting at the start of t. To calculate the loss on two adjacent test blocks we must therefore specify the history used at the seam.

**Proposition 16.2 · Join without restarting.** On the concatenation of two test blocks a and b, the loss from history h equals the loss on a from h plus the loss on b from the history obtained by appending a to h.

**Proof.** Induct on a with the initial history left arbitrary. An empty first block adds nothing. On a nonempty block evaluate the first prediction on both sides. Apply the induction hypothesis to its tail with the revealed pair appended to the old history. Associativity of list concatenation identifies the two descriptions of the history at the seam. Associativity of addition then finishes the comparison.
-/

theorem olJoin {X : Type} (p : OlRule X) (h a b : OlLog X) :
    olLoss p h (a ++ b) = olLoss p h a + olLoss p (h ++ a) b := by
  induction a generalizing h with
  | nil => simp [olLoss]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    simp only [List.cons_append, olLoss]
    rw [ih]
    simp [List.append_assoc,Nat.add_assoc]

/-!

**Exercise 16.3 · The largest possible count.** Prove that no rule incurs more losses than the length of the test block, for any initial history. The rule may change its prediction at every round.

**Solution.** Induct on the block. At a first pair, the immediate charge is either zero or one. The induction hypothesis on the new history bounds the remaining count by the tail length. Adding the two bounds yields the new length.
-/

theorem olLength {X : Type} (p : OlRule X) (h t : OlLog X) :
    olLoss p h t ≤ t.length := by
  induction t generalizing h with
  | nil => simp [olLoss]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    rw [olLoss,List.length_cons]
    have m := ih (h ++ [(x,y)])
    unfold olBit
    split <;> omega

/-!
## A test for accidental access to a label

For an implementation, repeat a call twice with the same past and observation. Reveal one positive label in the first experiment and one negative label in the second. If the call receives these labels by mistake, the two outputs may both be correct. The following unit test describes the exact constraint on the two losses of a single deterministic prediction. It concerns a pair of hypothetical continuations from the same point in time. Two actual consecutive calls generally have different pasts.

**Exercise 16.4 · Complementary continuations.** Given a rule p, a history h and a current observation x, evaluate the sum of the losses on the two one-round continuations with labels false and true.

**Solution.** Both experiments call p on exactly h and x. The output bit equals one of the two labels. One continuation contributes zero and the other contributes one. The tails are empty, so the total is one.
-/

theorem olAlternatives {X : Type} (p : OlRule X)
    (h : OlLog X) (x : X) :
    olLoss p h [(x,false)] + olLoss p h [(x,true)] = 1 := by
  simp only [olLoss]
  cases p h x <;> decide

/-!
# 17. An opponent who sees the prediction

Consider an opponent who chooses a label after observing the learner's current decision. Give the opponent no freedom in the features. Fix every observation in advance, allowing repetition. How large a loss can still be forced? A second question is whether that loss says anything about performance compared with the best constant prediction selected after the experiment.

## A recursive adversary

The following function receives the rule, the public history and an unlabeled schedule. At each observation it computes the decision, attaches the opposite label and appends the resulting pair to the history used in the recursive call. The schedule supplied to the function may be empty. The generated log is an ordinary list of labeled observations, so a separate evaluator can replay it with the same rule.

The order of quantifiers is a useful part of the experiment. We first fix a rule and only then build a log for that rule. We do not ask for one common log defeating every rule. Nothing in this construction specifies an opponent with access to the unrevealed coins of a randomized procedure.
-/

def olAgainst {X : Type} (p : OlRule X) (h : OlLog X) :
    List X → OlLog X
  | [] => []
  | x :: xs =>
    let y := !(p h x)
    (x,y) :: olAgainst p (h ++ [(x,y)]) xs

def olConst {X : Type} (b : Bool) : OlRule X := fun _ _ => b

/-!

**Theorem 17.1 · Replay the opponent.** For every rule p, initial history h and schedule xs, projecting the generated log to its observations gives xs. Replaying the rule from h on that log incurs exactly the length of xs in mistakes.

**Proof.** The empty schedule gives an empty log and zero loss. For a first observation x, the first pair projects to x by construction. Its label is the opposite of the bit returned on replay, so its loss is one. The generator and evaluator then append precisely the same pair to their histories. Apply the two induction conclusions at that updated history and prepend the observation or add the unit loss as appropriate.
-/

theorem olForce {X : Type} (p : OlRule X) (h : OlLog X)
    (xs : List X) :
    (olAgainst p h xs).map Prod.fst = xs ∧
    olLoss p h (olAgainst p h xs) = xs.length := by
  induction xs generalizing h with
  | nil => simp [olAgainst,olLoss]
  | cons x xs ih =>
    have e := ih (h ++ [(x,!(p h x))])
    have g : olBit (p h x) (!(p h x)) = 1 := by
      cases p h x <;> decide
    simp only [olAgainst,List.map_cons,olLoss,List.length_cons,
      g,e.1,e.2]
    exact ⟨True.intro,Nat.add_comm _ _⟩

/-!
## Change the benchmark

A constant rule has no access to a changing prediction strategy. Its only choice is a bit, used at every observation. Measure the better constant's loss by taking the minimum of the two counts on the realized log. The minimum is computed after seeing the labels. In the language of online learning it is a comparator in hindsight.

**Lemma 17.2 · The two constant accounts.** On any log from any initial history the two constant losses sum to the length of the log.

**Proof.** Induct on the log. Each new label disagrees with exactly one fixed bit and agrees with the other. Add the unit charge to the tail identity with the same updated history in both terms.
-/

theorem olConstants {X : Type} (h t : OlLog X) :
    olLoss (olConst false) h t +
    olLoss (olConst true) h t = t.length := by
  induction t generalizing h with
  | nil => simp [olLoss]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    have e := ih (h ++ [(x,y)])
    rw [olLoss,olLoss,List.length_cons]
    have b : olBit (olConst false h x) y +
        olBit (olConst true h x) y = 1 := by
      cases y <;> rfl
    omega

/-!

**Exercise 17.3 · A regret lower bound.** On the generated log write M for the rule's loss and B for the smaller constant loss. Show that M is at least B plus half the schedule length, in the precise sense that twice M is at least twice B plus the length.

**Solution.** Theorem 17.1 identifies M with the schedule length and identifies that length with the length of the generated log by projecting the list. By Lemma 17.2 the smaller constant pays at most half that length. Substitute the two comparisons. Doubling keeps the statement exact for odd horizons.
-/

theorem olRegretFloor {X : Type} (p : OlRule X) (h : OlLog X)
    (xs : List X) :
    let t := olAgainst p h xs
    let b := min (olLoss (olConst false) h t)
                 (olLoss (olConst true) h t)
    2*b+xs.length ≤ 2*olLoss p h t := by
  obtain ⟨a,e⟩ := olForce p h xs
  have l := congrArg List.length a
  rw [List.length_map] at l
  have s := olConstants h (olAgainst p h xs)
  dsimp only
  omega

/-!
## A smallest case of quantifier reversal

The opponent's construction might tempt us to search for a particularly difficult fixed log before specifying the predictor. The test below uses just the two constant rules. It also explains why a proof about a fixed predictor against responsive labels cannot be converted to a claim about an oblivious data source by merely erasing the predictor from the notation.

**Exercise 17.4 · Simultaneous errors by both constants.** Characterize logs on which both constant rules make a mistake at every round. Include the case with no observations.

**Solution.** If both losses equal the length, the identity of Lemma 17.2 says that twice the length equals the length. It must be zero, so the log is empty. Conversely both counts and the length vanish on the empty log.
-/

theorem olBothMiss {X : Type} (h t : OlLog X) :
    (olLoss (olConst false) h t = t.length ∧
      olLoss (olConst true) h t = t.length) ↔ t = [] := by
  constructor
  · intro p
    have a := olConstants h t
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    simp [olLoss]

/-!
# 18. A list of surviving explanations

Suppose the labels must come from one fixed member of a supplied class of hypotheses. The opponent may still watch the predictions and decide what to reveal next, but each new pair must preserve the possibility of a common explanation. We shall track that possibility explicitly in the learner's state.

## Keep the names

Let E be a type of expert names. Associate each expert e with a function taking an observation x to a bit. Two names can give identical decisions, and a list may even contain repeated copies of one name. This is useful when a list is assembled from competing models with different initial representation. We count list entries with multiplicity. Membership asks only whether at least one copy remains.

Use a filter to keep the experts predicting the observed bit. Start from a list V, filter once for each pair in order and write the resulting list as the version space of the transcript. The medical or economic interpretation of an expert plays no role in the definition. The essential restriction is that its decision at x is a fixed function of x and its name. Learning procedures that update the experts themselves would require a different state.
-/

abbrev OlPanel (E X : Type) := E → X → Bool

def olKeep {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (y : Bool) :=
  V.filter (fun e => f e x == y)

def olLive {E X : Type} (f : OlPanel E X) :
    List E → OlLog X → List E
  | V, [] => V
  | V, (x,y) :: t => olLive f (olKeep f V x y) t

/-!

**Proposition 18.1 · The exact membership test.** An expert e survives a log from V exactly when e belongs to V and predicts the correct label on every pair occurring in that log.

**Proof.** Use induction on the log with V arbitrary. For the empty log consistency is vacuous. At a first pair, membership in the filtered list is equivalent to initial membership and agreement on that pair. Use the induction hypothesis with the filtered list and separate the universal condition on the new log into agreement on the first pair and agreement on all tail pairs.
-/

theorem olMembership {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) :
    e ∈ olLive f V t ↔
      e ∈ V ∧ ∀ z ∈ t, f e z.1 = z.2 := by
  induction t generalizing V with
  | nil => simp [olLive]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    simp [olLive,ih,olKeep,and_assoc]

/-!
## A checkpoint that can be resumed

For a long log a system might store surviving expert identifiers at a checkpoint and replay only the suffix later. Correctness of this procedure requires more than identifying the set of remaining predictions if the next algorithm counts votes from all copies. We prove equality as ordered lists. This also avoids needing an equality test on the expert functions.

**Lemma 18.2 · Restart from the survivors.** Filtering a concatenated log equals filtering the second block from the ordered list obtained on the first. The equality holds for every panel and initial list.

**Proof.** Induct on the first block. The empty prefix leaves V unchanged. With a first pair, both computations begin with precisely the same filtered list. Invoke the induction hypothesis for that list. No reordering of experts occurs in the proof.
-/

theorem olLiveJoin {E X : Type} (f : OlPanel E X)
    (V : List E) (a b : OlLog X) :
    olLive f V (a ++ b) = olLive f (olLive f V a) b := by
  induction a generalizing V with
  | nil => rfl
  | cons xy a ih =>
    rcases xy with ⟨x,y⟩
    simp only [List.cons_append,olLive]
    exact ih _

/-!

**Exercise 18.3 · Contradictory evidence.** If a log contains both (x,false) and (x,true) for some common observation x, prove that the final list is empty. The conflicting records can occur anywhere in the log.

**Solution.** Assume the result has a first expert. By Proposition 18.1 this expert must agree with each of the two records. Its value at the common x would then equal both distinct bits, an impossibility. The only other form of a list is the empty one.
-/

theorem olConflict {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (x : X)
    (p : (x,false) ∈ t) (q : (x,true) ∈ t) :
    olLive f V t = [] := by
  cases a : olLive f V t with
  | nil => rfl
  | cons e us =>
    have m : e ∈ olLive f V t := by rw [a]; simp
    have k := ((olMembership f V t e).mp m).2
    have b : f e x = false := k _ p
    have c : f e x = true := k _ q
    rw [b] at c
    contradiction

/-!
## What is recorded by a duplicate?

The next problem distinguishes two operations that can look like the same form of repetition. One is a duplication in the list of expert names. The other is repeated scoring of a previous observation. A simple two-name panel allows us to inspect the stored list directly before introducing numerical bounds on its size.

**Exercise 18.4 · A repeated test.** Use Boolean names, one possible observation and experts returning their own names. Begin with the list true, false, true. Run the positive observation twice and then, in a separate run, append a negative observation. Compute the two resulting ordered lists.

**Solution.** The first filter removes the middle entry. The second positive test lets both remaining copies through. A subsequent negative test removes them both. This gives a log for which the duplicate copies survive the duplicate test together.
-/

theorem olRepeat :
    let f : OlPanel Bool Unit := fun e _ => e
    let V := [true,false,true]
    let t := [((),true),((),true)]
    olLive f V t = [true,true] ∧
    olLive f V (t ++ [((),false)]) = [] := by
  decide

/-!
# 19. Which branch can an error enter?

At a new observation x, imagine sorting every surviving expert into a left tray for false or a right tray for true. The label is still hidden. If one tray holds many more entries than the other, it is tempting to predict the more common bit. A proof needs to account for ties, empty trays and repeated experts. We first establish the counting statements independently of any assumption that an expert is correct throughout the run.

## Count entries before choosing

For a panel f and a list V, write the vote for a label as the length of the corresponding filtered list. The following predictor chooses true when its count is strictly larger. On equality it chooses false. This convention determines a prediction even for an empty list, making the method a total function on histories that might contradict its modeling assumptions.
-/

def olVotes {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (b : Bool) :=
  (olKeep f V x b).length

def olMajor {E X : Type} (f : OlPanel E X) (V : List E)
    (x : X) : Bool :=
  decide (olVotes f V x false < olVotes f V x true)

/-!

**Lemma 19.1 · Conservation of votes.** The sum of the false and true counts at x equals the length of V.

**Proof.** Induct on V. Both filters return empty lists at the base. On adding an expert at the front, split on its bit at x. For false the first length increases by one and the second stays fixed. For true the roles reverse. In both cases the sum increases by exactly the same amount as the list length.
-/

theorem olPartition {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) :
    olVotes f V x false + olVotes f V x true = V.length := by
  unfold olVotes olKeep
  induction V with
  | nil => rfl
  | cons e V ih =>
    cases k : f e x <;>
      simp [k] at * <;> omega

/-!
## A one-round bound that can be multiplied

We want a single formula for correct and incorrect predictions. The integer loss of Chapter 16 supplies a convenient exponent. Multiplying the new list length by two raised to that loss charges a factor of two exactly on mistakes. A statement in this form can later be inserted into a product without stopping to count how many rounds were successful.

**Proposition 19.2 · A charged survivor count.** At any observation x and revealed label y, twice the number of survivors on a mistake is bounded by the old length. The same bound holds with factor one on agreement. Equivalently, the survivor count times two raised to the binary loss is at most the old count.

**Proof.** If the false count is smaller, the rule predicts true. A false label retains the smaller count and a true label retains a count at most the total. Otherwise the rule predicts false. A true label retains a count at most the false count, including equality in a tie. A false label retains a count at most the total. Apply Lemma 19.1 to each case.
-/

theorem olPaid {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (y : Bool) :
    2^olBit (olMajor f V x) y * olVotes f V x y ≤ V.length := by
  have s := olPartition f V x
  by_cases b : olVotes f V x false < olVotes f V x true
  · have a : olMajor f V x = true := by simp [olMajor,b]
    cases y <;> rw [a] <;> simp [olBit] <;> omega
  · have a : olMajor f V x = false := by simp [olMajor,b]
    cases y <;> rw [a] <;> simp [olBit] <;> omega

/-!

**Exercise 19.3 · An equality case.** Suppose the two vote counts agree. Show that the prediction is false and that a true label then realizes equality in the doubled survivor bound. Do not assume a positive count.

**Solution.** A strict comparison fails on equal counts. Hence the prediction is false. The partition identity expresses the original length as the sum of two copies of the true count. The same proof includes two empty trays.
-/

theorem olTie {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X)
    (h : olVotes f V x false = olVotes f V x true) :
    olMajor f V x = false ∧ 2*olVotes f V x true = V.length := by
  have s := olPartition f V x
  constructor
  · simp [olMajor,h]
  · omega

/-!
## One-step optimality has a limited meaning

Compare deterministic choices by the number of entries that could remain if the choice proves wrong. This criterion ignores the future observations and the diversity of the predictions among those entries. A long list of identical predictors could be less difficult to distinguish from a rival class than a short list of very different ones. We will later ask how to represent this distinction in a tree. First settle exactly which one-round claim the vote count can establish.

**Exercise 19.4 · The smaller wrong branch.** For any alternative deterministic bit b, compare the count surviving an error by the majority rule with the count surviving an error by b. Prove that the former is at most the latter at the same observation and on the same starting list.

**Solution.** The wrong label for each prediction is its Boolean complement. If true has a strictly larger count, majority's wrong count is the false count, bounded by either available count. If true has a smaller or equal count, the wrong count is the true count and the same comparison works.
-/

theorem olMinWrong {E X : Type} (f : OlPanel E X)
    (V : List E) (x : X) (b : Bool) :
    olVotes f V x (!(olMajor f V x)) ≤ olVotes f V x (!b) := by
  by_cases h : olVotes f V x false < olVotes f V x true
  · have a : olMajor f V x = true := by simp [olMajor,h]
    cases b <;> rw [a] <;> simp <;> omega
  · have a : olMajor f V x = false := by simp [olMajor,h]
    cases b <;> rw [a] <;> simp <;> omega

/-!
# 20. A bound for the entire life of a panel

How many times could the retained list pay a factor of two? The question depends on the number of candidates at the end as well as the number at the beginning. We will prove an inequality keeping both counts. It will apply directly to the history-dependent protocol of Chapter 16, so there is no hidden assumption about how observations were chosen.

**Figure 20 · The price of three mistakes.** Three halvings can reduce a panel of eight to a single survivor. Equal splits illustrate the boundary.

## A rule that reconstructs its state

Define a rule by taking the initial panel V, filtering it on the supplied history and applying the majority rule to the next observation. The calculation uses the history for prediction and the test log for scoring. To make the inequality usable after a checkpoint, allow a nonempty initial history h. The initial amount available for the following block is the length of the list that survived h.

The number of survivors is an accounting device. It need not be known in advance by a designer trying to certify performance over a future horizon. In an actual run one can inspect it and see whether a stronger modeling assumption was met. For instance the designer might expect many identical predictors to remain because labels have only been tested in one part of the observation space.
-/

def olHalve {E X : Type} (f : OlPanel E X)
    (V : List E) : OlRule X :=
  fun h x => olMajor f (olLive f V h) x

/-!

**Theorem 20.1 · Pay all the mistakes.** On any test log t from history h, let M denote the loss of the reconstructed majority rule. Then two raised to M times the number of survivors after h followed by t is at most the number of survivors after h.

**Proof.** Induct on t, keeping h arbitrary. For the empty block the exponent is zero and the two survivor lists coincide. In the induction step append the first revealed pair to h and apply the tail inequality from that history. Multiply it by two raised to the first mistake bit. The new right side is bounded by Proposition 19.2 on the list surviving h, because appending a single pair filters that list once by Lemma 18.2. On the left, combine the exponents and associate the concatenations to recover the full test log.
-/

theorem olLife {E X : Type} (f : OlPanel E X)
    (V : List E) (h t : OlLog X) :
    2^olLoss (olHalve f V) h t * (olLive f V (h++t)).length ≤
      (olLive f V h).length := by
  induction t generalizing h with
  | nil => simp [olLoss]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    have a := ih (h ++ [(x,y)])
    have e := olPaid f (olLive f V h) x y
    rw [olLiveJoin f V h [(x,y)]] at a
    rw [olLoss,Nat.pow_add,Nat.mul_assoc]
    rw [List.append_assoc] at a
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) e

/-!
## Pass from a record to a realizability promise

Call a log realizable by V if some expert in V predicts each of its labels. This promise is about the joint log. A separate witness for every single pair would have a different order of quantifiers. The test in Chapter 18 already has exactly the quantifiers we need.

**Corollary 20.2 · A power bound under realizability.** If a specified expert e belongs to the initial panel and is correct on every pair of t, then from empty history the power of two at the total mistake count is at most the initial list length.

**Proof.** The membership theorem places e in the final list, whose length is therefore at least one. Insert this lower bound into the left side of Theorem 20.1. Empty starting history means the original list is the initial account.
-/

theorem olReal {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) (a : e ∈ V)
    (c : ∀ z ∈ t, f e z.1 = z.2) :
    2^olLoss (olHalve f V) [] t ≤ V.length := by
  have m := (olMembership f V t e).mpr ⟨a,c⟩
  have k : 1 ≤ (olLive f V t).length := by
    cases h : olLive f V t with
    | nil => rw [h] at m; contradiction
    | cons => simp
  have b := olLife f V [] t
  simp only [List.nil_append,olLive] at b
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ k) b

/-!

**Exercise 20.3 · Read a logarithmic threshold.** Suppose a log is realized by an expert in V and the length of V is strictly below two raised to k+1. Prove that the number of mistakes is at most k, using no real logarithms.

**Solution.** If there were at least k+1 mistakes, monotonicity of powers with base two would put the power from Corollary 20.2 at least at the forbidden threshold. Both inequalities would force the panel length to be simultaneously below and at least that threshold.
-/

theorem olBits {E X : Type} (f : OlPanel E X)
    (V : List E) (t : OlLog X) (e : E) (a : e ∈ V)
    (c : ∀ z ∈ t, f e z.1 = z.2) (k : Nat)
    (u : V.length < 2^(k+1)) :
    olLoss (olHalve f V) [] t ≤ k := by
  apply Nat.le_of_not_gt
  intro h
  have r := olReal f V t e a c
  have l : 2^(k+1) ≤ 2^olLoss (olHalve f V) [] t :=
    Nat.pow_le_pow_right (by decide) h
  omega

/-!
## What if the last expert vanishes?

A charging inequality with a zero final count can say very little about the exponent. The next example asks how badly the rule can behave after every candidate has been contradicted. Use just the constant false predictor and repeat the true label. It is important to follow the rule beyond the first failure of the model, since deployment need not stop when an assumption in a proof breaks.

**Exercise 20.4 · Prediction after the last expert leaves.** Start with one expert always predicting false. Give the rule three copies of the same observation with true labels. Compute the loss, the final list and the left side of the charged inequality.

**Solution.** The first call predicts false and removes the only expert. At each later call the counts are tied at zero and the prediction remains false. The final loss is three, the list is empty and multiplying its length by eight gives zero.
-/

theorem olNoSurvivor :
    let f : OlPanel Bool Unit := fun e _ => e
    let V := [false]
    let t := [((),true),((),true),((),true)]
    olLoss (olHalve f V) [] t = 3 ∧ olLive f V t = [] ∧
      2^3*(olLive f V t).length = 0 := by
  decide

/-!
# 21. Mistake trees that preserve an explanation

An opponent who answers every prediction with its opposite has to worry about using up the last correct expert. Imagine preparing a plan before the first round. Write an observation at the root. Below it prepare one plan for a false label and one for a true label. Observations used in the second round are allowed to depend on the first label. At every leaf require a surviving expert, possibly different from the witnesses of all other leaves.

**Figure 21 · A depth-two witness.** At the first node query the first bit. In either branch query the second. Each leaf retains one possible assignment.

## A recursive definition of depth

We use the complete binary tree criterion of Littlestone. A panel on a list V realizes depth zero if V is nonempty. It realizes depth n+1 if there is some observation x such that both lists obtained by revealing the two possible labels realize depth n. We use the term rich at depth n for this predicate. Its existential choices encode the different observations at different nodes. The universal difficulty for a learner comes from requiring both label branches at every node.

There is a distinction between a list of names and a tree of predictions. The predicate below asks for a structural witness. To apply it to an explicit list we can supply the observation at each internal node and prove the two smaller claims recursively. A lack of such a witness requires an argument covering all possible root observations.
-/

def olTree {E X : Type} (f : OlPanel E X) :
    Nat → List E → Prop
  | 0, V => V ≠ []
  | n+1, V => ∃ x,
      olTree f n (olKeep f V x false) ∧
      olTree f n (olKeep f V x true)

/-!

**Proposition 21.1 · A tree needs names.** A list realizing depth n has at least two raised to n entries.

**Proof.** Induct on n, allowing the list to vary. At depth zero nonemptiness gives a count of at least one. At positive depth take the root observation and apply induction to each of the two filtered lists. Their counts sum to the old count by Lemma 19.1. The two identical lower bounds sum to the required next power.
-/

theorem olTreeMass {E X : Type} (f : OlPanel E X)
    (n : Nat) (V : List E) (h : olTree f n V) :
    2^n ≤ V.length := by
  induction n generalizing V with
  | zero =>
    rw [olTree] at h
    cases V with
    | nil => contradiction
    | cons => simp
  | succ n ih =>
    rw [olTree] at h
    obtain ⟨x,a,b⟩ := h
    have l : 2^n ≤ olVotes f V x false := ih _ a
    have u : 2^n ≤ olVotes f V x true := ih _ b
    have s := olPartition f V x
    rw [Nat.pow_succ]
    omega

/-!
## Walk opposite the decision

At a node the opponent needs the observation first. Only after the learner predicts does the opponent select the outgoing branch. This order allows a tree to produce a different realized log for each deterministic predictor. The next result gives the full log, a loss count and the survivor test together. An initial history h is supplied to the predictor. The witness of feasibility concerns V and the new log. If V is itself the surviving list from a previous block, the result can be combined with the checkpoint identity.

**Theorem 21.2 · A realizable attack.** For every deterministic rule p and initial history h, if V realizes depth n, there exists a log of length n on which p incurs n mistakes from h and a nonempty list survives from V.

**Proof.** At depth zero use the empty log. For positive depth choose a witnessing observation x. Put y equal to the complement of p on h and x. The tree supplies a subtree on the filtered list for y, whichever bit the prediction returned. Recurse from the extended history on this subtree, prepend (x,y) and use the recursion equations for length, loss and survivors. The first loss is one and the nonempty final list is exactly that from the recursive call.
-/

theorem olAttack {E X : Type} (f : OlPanel E X) (p : OlRule X)
    (n : Nat) (V : List E) (h : OlLog X) (t : olTree f n V) :
    ∃ a : OlLog X, a.length = n ∧ olLoss p h a = n ∧
      olLive f V a ≠ [] := by
  induction n generalizing V h with
  | zero =>
    rw [olTree] at t
    exact ⟨[],rfl,rfl,t⟩
  | succ n ih =>
    rw [olTree] at t
    obtain ⟨x,l,r⟩ := t
    let y := !(p h x)
    have k : olTree f n (olKeep f V x y) := by
      cases y
      · exact l
      · exact r
    have b : olBit (p h x) y = 1 := by
      unfold y
      cases p h x <;> decide
    obtain ⟨a,u,v,w⟩ := ih _ (h ++ [(x,y)]) k
    refine ⟨(x,y) :: a,?_,?_,?_⟩
    · rw [List.length_cons,u]
    · rw [olLoss,b,v,Nat.add_comm]
    · exact w

/-!
## All Boolean response tables

For a small example of a complete tree, take a panel with a separate expert for each pair of possible responses. The two coordinates of a pair are predictions at two different observations. We can specify all the observations of a candidate tree directly, then check the leaves by evaluation.
-/

def olLookup (e : Bool × Bool) (x : Bool) :=
  if x then e.2 else e.1

def olFour :=
  [(false,false),(false,true),(true,false),(true,true)]

/-!

**Exercise 21.3 · Four possible tables.** Use observations false and true. An expert is a pair of bits giving the two predictions in order. List the four different tables once each. Show that this list realizes depth two.

**Solution.** Use false at the root and true at both second-level nodes. Splitting on the first entry leaves the tables with that entry fixed. The second test reads the other entry. The four resulting singleton lists certify all leaves. The proof gives each internal observation explicitly and evaluates the nonemptiness checks.
-/

theorem olFourTree : olTree olLookup 2 olFour := by
  rw [olTree]
  refine ⟨false,?_,?_⟩
  · rw [olTree]
    refine ⟨true,?_,?_⟩ <;> rw [olTree] <;> decide
  · rw [olTree]
    refine ⟨true,?_,?_⟩ <;> rw [olTree] <;> decide

/-!

**Exercise 21.4 · Stop at depth two.** Prove that the four-table list cannot realize depth three, even when different second observations may be selected in the two root branches.

**Solution.** Proposition 21.1 would require a list of length at least eight. The displayed list has length four. The proposition was proved without any assumption on agreement between observations at different nodes.
-/

theorem olFourStops : ¬ olTree olLookup 3 olFour := by
  intro h
  have e := olTreeMass _ _ _ h
  change 8 ≤ 4 at e
  omega

/-!
# 22. A strategy with a remaining mistake budget

The lower bound from a tree suggests a different prediction rule. Instead of comparing branch sizes, ask whether one branch already supports a complete tree as deep as the remaining mistake allowance. If so, we prefer to predict that label. A mistaken prediction should then discard the dangerous branch and justify a smaller allowance on the retained list.

## What is inherited by taking a sublist?

We shall use a weak notion of containment. Say V is included in W when every name in V occurs somewhere in W. It is permissible for V to use an entry more times than W. An upper bound based on the number of copies might fail to respect this form of containment. We first prove that tree existence respects it. The observation type need not have a finite enumeration.

**Lemma 22.1 · Grow a tree into a larger class.** If V is included in W and V realizes depth n, then W realizes depth n.

**Proof.** At depth zero a name in V also witnesses that W is nonempty. At positive depth use the same root x as for V. A name in either filtered sublist of V belongs to W and has the required bit at x, so it lies in the corresponding filtered sublist of W. Apply the induction hypothesis on each side to obtain the two subtrees.
-/

theorem olInherit {E X : Type} (f : OlPanel E X)
    (n : Nat) (V W : List E) (h : ∀ e ∈ V, e ∈ W)
    (t : olTree f n V) : olTree f n W := by
  induction n generalizing V W with
  | zero =>
    rw [olTree] at t ⊢
    intro k
    cases V with
    | nil => contradiction
    | cons e vs =>
      have q := h e (by simp)
      rw [k] at q
      contradiction
  | succ n ih =>
    rw [olTree] at t ⊢
    obtain ⟨x,a,b⟩ := t
    have sub (y : Bool) : ∀ e ∈ olKeep f V x y,
        e ∈ olKeep f W x y := by
      intro e u
      exact List.mem_filter.mpr
        ⟨h e (List.mem_filter.mp u).1,(List.mem_filter.mp u).2⟩
    exact ⟨x,ih _ _ (sub false) a,ih _ _ (sub true) b⟩

/-!
## A rule with a logical test

With allowance k, predict true if the true branch realizes depth k. Predict false otherwise. We make this definition using classical logic. Nothing here provides an efficient implementation of the question over all observations. Even in a finite application the problem of recognizing the trees may dominate the cost of prediction. Separating an information guarantee from the effort of computing the optimal decision is particularly useful in online learning.
-/

noncomputable def olChoose {E X : Type} (f : OlPanel E X)
    (k : Nat) (V : List E) (x : X) : Bool := by
  classical
  exact if olTree f k (olKeep f V x true) then true else false

/-!

**Proposition 22.2 · A mistaken branch loses a level.** Suppose V cannot realize depth k+1. If the revealed bit differs from the rule with allowance k, then the retained list cannot realize depth k.

**Proof.** If the true branch realizes depth k, the rule chooses true. A mistake means the other branch was taken. If it also realized depth k then x would be the root of a forbidden depth k+1 tree. In the remaining case the rule chooses false. A mistake retains the true branch, which by hypothesis does not realize depth k.
-/

theorem olDrop {E X : Type} (f : OlPanel E X)
    (k : Nat) (V : List E) (x : X) (y : Bool)
    (h : ¬ olTree f (k+1) V) (e : olChoose f k V x ≠ y) :
    ¬ olTree f k (olKeep f V x y) := by
  classical
  by_cases a : olTree f k (olKeep f V x true)
  · have b : olChoose f k V x = true := by simp [olChoose,a]
    rw [b] at e
    cases y with
    | false =>
      intro r
      apply h
      rw [olTree]
      exact ⟨x,r,a⟩
    | true => contradiction
  · have b : olChoose f k V x = false := by simp [olChoose,a]
    rw [b] at e
    cases y with
    | false => contradiction
    | true => exact a

/-!

**Exercise 22.3 · Correct predictions also preserve safety.** If V has no tree of depth n, show that filtering it on any observed bit leaves no tree of depth n. No assumption about the learner's chosen bit is needed.

**Solution.** The filtered list is included in V by the membership test for filtering. Any tree on that list extends to V by Lemma 22.1, a contradiction.
-/

theorem olPreserve {E X : Type} (f : OlPanel E X)
    (n : Nat) (V : List E) (x : X) (y : Bool)
    (h : ¬ olTree f n V) : ¬ olTree f n (olKeep f V x y) := by
  intro a
  exact h (olInherit f n _ V
    (fun _ b => (List.mem_filter.mp b).1) a)

/-!
## Run the strategy

At each step filter on the observed label. Keep the allowance if correct and decrease it by one if wrong, with natural subtraction at zero. The returned number is the sum of all mistakes, and counts even an error made at zero allowance. We will prove the bound from an invariant on the class. In particular, the formal test must exclude an erroneous step at zero on a realizable log. A definition that merely truncates the allowance would give no such proof.
-/

noncomputable def olSpend {E X : Type} (f : OlPanel E X) :
    Nat → List E → OlLog X → Nat
  | _, _, [] => 0
  | k, V, (x,y) :: t =>
    let m := olBit (olChoose f k V x) y
    m + olSpend f (k-m) (olKeep f V x y) t

/-!

**Exercise 22.4 · The complete budget argument.** Given no tree of depth k+1 on the initial list and a named expert surviving the entire log, prove that the strategy makes at most k mistakes on that log.

**Solution.** Induct on the log with arbitrary V and k. The named expert survives the suffix from the filtered list. On agreement invoke Exercise 22.3 and use the induction hypothesis with the same allowance. On disagreement Proposition 22.2 rules out depth k on the new list. If k is zero this would make the new list empty, contradicting the named survivor by Proposition 18.1. Otherwise reduce the allowance by one, apply induction to the tail and pay the first mistake.
-/

theorem olBudget {E X : Type} (f : OlPanel E X)
    (k : Nat) (V : List E) (t : OlLog X) (e : E)
    (h : ¬ olTree f (k+1) V) (m : e ∈ olLive f V t) :
    olSpend f k V t ≤ k := by
  induction t generalizing V k with
  | nil => simp [olSpend]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    rw [olLive] at m
    rw [olSpend]
    by_cases b : olChoose f k V x = y
    · have r := ih k _ (olPreserve f _ V x y h) m
      simpa only [olBit,b,ite_true,Nat.sub_zero,Nat.zero_add]
        using r
    · have a := olDrop f k V x y h b
      cases k with
      | zero =>
        have q := ((olMembership f _ t e).mp m).1
        exact False.elim (a (by
          rw [olTree]
          intro j
          rw [j] at q
          contradiction))
      | succ k =>
        have u := ih k _ a m
        simp [olBit,b] at *
        omega

/-!
# 23. Rewarding correct advice

A forecasting service has one expert in charge of weekends and another in charge of weekdays. A single mistake by either on an exceptional day would permanently remove that expert from the version space. Suppose we would still like to use the advice of both. What numerical quantity could take the place of the number of surviving explanations?

**Figure 23 · Two weights after a round.** A correct vote doubles its integer weight. An incorrect vote keeps its weight. Compare their relative influence at the next prediction.

Give each name e a nonnegative integer weight w e. At prediction time compare the total weights of the two camps. Break ties toward false. Once the correct label y is revealed, double the weight of every expert who predicted y and keep the other weights unchanged. This is a version of weighted majority in the tradition of Littlestone and Warmuth. The integer scale keeps the update exact even after a long string of erroneous predictions by a single expert.

## The total on each side

Use the same name list V on every round. The table of weights is a function on the entire name type E. Only entries in V contribute to the total. A repeated name has one weight and participates in the sum once per occurrence. This convention also makes sense for a panel assembled by concatenating two overlapping recommendation lists.
-/

def olMass {E : Type} (w : E → Nat) : List E → Nat
  | [] => 0
  | e :: V => w e + olMass w V

def olSide {E X : Type} (f : OlPanel E X) (V : List E)
    (w : E → Nat) (x : X) (b : Bool) :=
  olMass (fun e => if f e x = b then w e else 0) V

def olBump {E X : Type} (f : OlPanel E X) (w : E → Nat)
    (x : X) (y : Bool) (e : E) :=
  if f e x = y then 2 * w e else w e

def olPick {E X : Type} (f : OlPanel E X) (V : List E)
    (w : E → Nat) (x : X) :=
  decide (olSide f V w x false < olSide f V w x true)

/-!

**Lemma 23.1 · Partition of the weight.** For every list, weight function and observation the false and true totals add to the entire weight of the list.

**Proof.** Unfold the two masked sums. For the empty list both masks give zero. When a name is prepended, split on its reported bit. The two increments are its weight and zero in one order or the other. Add the tail identity.
-/

theorem olWeigh {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) :
    olSide f V w x false + olSide f V w x true =
      olMass w V := by
  unfold olSide
  induction V with
  | nil => rfl
  | cons e V ih =>
    simp only [olMass]
    cases b : f e x <;> simp <;> omega

/-!
## What the realized label buys

Write W for the total before feedback and W′ for the total after feedback. The new amount depends on who agreed with the realized label, even on a round when the learner happened to be right. For auditing purposes we want the exact amount first. Only then will we replace it by a bound using the bit the learner got wrong.

**Proposition 23.2 · Accounting after feedback.** The new total equals the old total plus the old weight of the camp reporting the realized label.

**Proof.** Proceed down the list. When the head agrees, its new contribution is twice its old weight, which pays both the old entry and the masked entry. On a disagreement the masked entry vanishes. The induction hypothesis supplies the remainder of the two totals in both cases.
-/

theorem olReward {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) (y : Bool) :
    olMass (olBump f w x y) V =
      olMass w V + olSide f V w x y := by
  unfold olSide
  induction V with
  | nil => rfl
  | cons e V ih =>
    simp only [olMass, ih]
    unfold olBump
    by_cases b : f e x = y <;> simp [b] <;> omega

/-!
## Two factors for one round

The next inequality uses powers to select one of two prices. Let a be the error bit. On a correct round we allow the largest possible growth. On an error the correct camp was small enough to discount that growth. This gives the local inequality needed later for a product over rounds.

**Exercise 23.3 · Price an error.** Prove 4ᵃ W′ ≤ 2 · 3ᵃ W for the weighted prediction rule, including the case of a tie.

**Solution.** Put F and T for the two camp weights. Split on F < T and then on the realized label. The two correct branches need only that the agreeing camp weighs at most W. The two wrong branches require twice its weight to be at most W. Use W = F + T and the corresponding comparison in each branch, with equality allowed on a true label following a tie.
-/

theorem olPrice {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (x : X) (y : Bool) :
    4 ^ olBit (olPick f V w x) y *
        olMass (olBump f w x y) V ≤
      2 * 3 ^ olBit (olPick f V w x) y * olMass w V := by
  rw [olReward]
  have h := olWeigh f V w x
  by_cases b : olSide f V w x false < olSide f V w x true
  all_goals
    cases y <;> simp [olPick, b, olBit] <;> omega

/-!
## The comparator hidden inside the total

The product calculation will compare a quantity attached to just one named expert with a total over all names. This comparison should survive duplicates, absent names with large assigned weights and zero weights. The following statement isolates the only membership requirement.

**Exercise 23.4 · Extract an entry.** If e occurs in V, prove w e ≤ W for any weight function.

**Solution.** Membership in the empty list is impossible. In a nonempty list either the head is e, in which case its weight is the first summand, or the tail contains e. In the second case the induction bound on the tail remains valid when the nonnegative head contribution is restored.
-/

theorem olEntry {E : Type} (w : E → Nat) (V : List E)
    (e : E) (h : e ∈ V) : w e ≤ olMass w V := by
  induction V with
  | nil => contradiction
  | cons a V ih =>
    rw [olMass]
    rcases List.mem_cons.mp h with b | b
    · subst a
      omega
    · have r := ih b
      omega

/-!
# 24. How much can a fallible expert cost?

Suppose a panel contains a local specialist who missed a few holidays. We want a guarantee in terms of that expert’s mistakes, measured on exactly the labels the learner saw. Picking the expert for comparison after seeing the log is allowed. The weights and aggregate predictions are computed without that choice.

Run the reward scheme with an arbitrary initial table. Write M for aggregate mistakes, m for the mistakes of the expert under consideration and n for the length of the log. The recursion for the final table is independent of the name list. The recursion for M uses the list to make a fresh decision on each round. The comparator sees the same examples in the same order.
-/

def olFinal {E X : Type} (f : OlPanel E X) :
    (E → Nat) → OlLog X → (E → Nat)
  | w, [] => w
  | w, (x,y) :: t => olFinal f (olBump f w x y) t

def olCost {E X : Type} (f : OlPanel E X) (V : List E) :
    (E → Nat) → OlLog X → Nat
  | _, [] => 0
  | w, (x,y) :: t =>
    olBit (olPick f V w x) y + olCost f V (olBump f w x y) t

def olMiss {E X : Type} (f : OlPanel E X) (e : E) :
    OlLog X → Nat
  | [] => 0
  | (x,y) :: t => olBit (f e x) y + olMiss f e t

/-!
## Two views of the same multiplications

**Theorem 24.1 · Aggregate account.** For initial total W and final total Z one has 4ᴹ Z ≤ 2ⁿ 3ᴹ W.

**Proof.** The empty log gives equality. For a nonempty log, call the head error a and the tail error count b. Use the induction bound on the tail with the already updated table. Multiply by 4ᵃ and regroup to expose 4ᵃ times the updated total. Apply the one-round price from Chapter 23. Combine powers with equal bases.
-/

theorem olAccount {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X) :
    4 ^ olCost f V w t * olMass (olFinal f w t) V ≤
      2 ^ t.length * 3 ^ olCost f V w t * olMass w V := by
  induction t generalizing w with
  | nil => simp [olCost, olFinal]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    let a := olBit (olPick f V w x) y
    let v := olBump f w x y
    let b := olCost f V v t
    rw [olCost, olFinal, List.length_cons, Nat.pow_succ,
      Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
    calc
      _ ≤ 4^a * (2^t.length * 3^b * olMass v V) :=
        Nat.mul_le_mul_left _ (ih v)
      _ = 2^t.length * 3^b * (4^a * olMass v V) := by ac_rfl
      _ ≤ 2^t.length * 3^b * (2 * 3^a * olMass w V) :=
        Nat.mul_le_mul_left _ (olPrice f V w x y)
      _ = _ := by unfold b a v; ac_rfl

/-!

**Lemma 24.2 · Individual account.** For every expert, multiplying its final weight by 2ᵐ gives precisely 2ⁿ times its initial weight, even if that expert is absent from the voting list.

**Proof.** For the empty log the table is unchanged. Apply the inductive identity to the tail. At the head, either the expert agrees and its weight doubles, or it misses and the factor for its new mistake doubles. In each branch the net increment is one factor of two.
-/

theorem olOwn {E X : Type} (f : OlPanel E X)
    (e : E) (w : E → Nat) (t : OlLog X) :
    2 ^ olMiss f e t * olFinal f w t e =
      2 ^ t.length * w e := by
  induction t generalizing w with
  | nil => simp [olMiss, olFinal]
  | cons xy t ih =>
    rcases xy with ⟨x,y⟩
    rw [olMiss, olFinal, Nat.pow_add, Nat.mul_assoc, ih,
      List.length_cons, Nat.pow_succ]
    by_cases b : f e x = y <;>
      simp [olBump, olBit, b] <;> ac_rfl

/-!
## Taking the horizon out of the comparison

The next cancellation keeps the prior weight of a particular expert in view. In applications, the ratio between that weight and the total can matter more than the size of the list. The product form avoids taking logarithms of a quantity that might be zero.

**Exercise 24.3 · Compare with a named expert.** If e belongs to the list and its initial weight is u, show 4ᴹ u ≤ 2ᵐ 3ᴹ W.

**Solution.** Multiply both sides by the positive 2ⁿ. On the left replace 2ⁿ u by the individual account. Bound the final weight of e by the final total and apply the aggregate account to the resulting product. Regroup the factors to obtain the required right side.
-/

theorem olNoisy {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X)
    (e : E) (h : e ∈ V) :
    4 ^ olCost f V w t * w e ≤
      2 ^ olMiss f e t * 3 ^ olCost f V w t * olMass w V := by
  let M := olCost f V w t
  let m := olMiss f e t
  let v := olFinal f w t
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos
    (by decide : 0 < 2) (n := t.length))
  calc
    _ = 4^M * (2^t.length * w e) := by unfold M; ac_rfl
    _ = 2^m * (4^M * v e) := by
      rw [← olOwn f e w t]
      unfold v m
      ac_rfl
    _ ≤ 2^m * (4^M * olMass v V) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (olEntry v V e h))
    _ ≤ 2^m * (2^t.length * 3^M * olMass w V) :=
      Nat.mul_le_mul_left _ (olAccount f V w t)
    _ = _ := by unfold M m; ac_rfl

/-!
## A budget stated in mistakes

**Exercise 24.4 · Three times a joint allowance.** Suppose e occurs in the list, has initial weight one and the entire initial total is at most 2ᵇ. Prove M ≤ 3(m + b).

**Solution.** Put k = m + b. The comparison gives 4ᴹ ≤ 2ᵏ 3ᴹ. For a block of three mistakes, 2 · 3³ ≤ 4³. Raising that to k gives 2ᵏ 3³ᵏ ≤ 4³ᵏ. If M exceeds 3k, write it as 3k + r with r positive. The leftover factor 3ʳ is strictly smaller than 4ʳ. Multiplication and the block inequality contradict the comparison.
-/

theorem olAllowance {E X : Type} (f : OlPanel E X)
    (V : List E) (w : E → Nat) (t : OlLog X)
    (e : E) (h : e ∈ V) (u : w e = 1)
    (b : Nat) (p : olMass w V ≤ 2 ^ b) :
    olCost f V w t ≤ 3 * (olMiss f e t + b) := by
  let M := olCost f V w t
  let k := olMiss f e t + b
  have a : 4^M ≤ 2^k * 3^M := by
    have s := olNoisy f V w t e h
    rw [u, Nat.mul_one] at s
    apply Nat.le_trans s
    unfold k M
    rw [Nat.pow_add, Nat.mul_right_comm _ _ (3 ^ olCost f V w t)]
    exact Nat.mul_le_mul_left _ p
  have d : 2^k * 3^(3*k) ≤ 4^(3*k) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) k
  change M ≤ 3*k
  apply Classical.byContradiction
  intro bad
  let r := M - 3*k
  have hr : 0 < r := by unfold r; omega
  have j : 3^r < 4^r := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [show M = 3*k + r by unfold r; omega,
    Nat.pow_add 4, Nat.pow_add 3, ← Nat.mul_assoc] at a
  have l := Nat.le_trans a (Nat.mul_le_mul_right (3^r) d)
  exact Nat.not_lt_of_ge l
    (Nat.mul_lt_mul_of_pos_left j (Nat.pow_pos (by decide)))

/-!
# 25. Choosing a signed position before a price arrives

Consider a participant who must announce an integer position x. An opponent then announces an integer rate g. The participant pays gx. A negative payment is allowed. Positive and negative positions are both available, subject to a symmetric limit R. A fixed position z in the same interval pays gz, so on this round the participant’s excess cost is g(x − z).

**Figure 25 · Clipping a signed proposal.** Both outside proposals return to the nearest endpoint. Values in the central interval stay fixed.

The order matters. The action x has to be chosen with the information available before seeing g. We can use g to set the next action. This is the linear loss setting of online gradient methods, treated here on a lattice. The question is how much excess cost a rule can accumulate against one fixed action, even when rates respond to the current position.

## Returning to the interval

Given an integer step t, first propose x − tg. Bring the proposal back into the interval by replacing any value beyond an endpoint by that endpoint. The step in this chapter can have either sign. A later division in the regret argument will require a strictly positive one.

Use D(a,b) for squared distance. This notation will distinguish three distances involving the old action, the proposal and the accepted action. In particular the distance from proposal to accepted action describes the correction made by the interval constraint.
-/

def olClip (R a : Int) :=
  if a < -R then -R else if R < a then R else a

def olStep (R t x g : Int) := olClip R (x - t*g)

def olSq (a b : Int) := (a - b) * (a - b)

/-!

**Proposition 25.1 · Feasibility and fixed positions.** For nonnegative R every clipped proposal lies between −R and R inclusive. Clipping leaves the proposal unchanged exactly when the proposal itself lies in that interval.

**Proof.** Split first on crossing the left endpoint. In that case the output is −R and the proposal is strictly smaller. Otherwise split on crossing the right endpoint. A crossing gives output R strictly below the proposal. In the remaining case both endpoint constraints hold and the output equals the proposal.
-/

theorem olInside (R a : Int) (h : 0 ≤ R) :
    (-R ≤ olClip R a ∧ olClip R a ≤ R) ∧
    (olClip R a = a ↔ -R ≤ a ∧ a ≤ R) := by
  unfold olClip
  split
  · omega
  · split <;> omega

/-!
## A correction can be credited

Imagine a proposal far beyond the right endpoint. Its overshoot and the distance from the endpoint to a feasible comparator have the same orientation. In expanding the squared distance from the proposal to the comparator, the product of those two displacements is the term to inspect. Keeping the square of the correction itself will sharpen the accounting for steps that hit the boundary.

**Lemma 25.2 · Projected distance.** Let z lie in the interval and put c equal to the clipped value of a. Then D(c,z) + D(a,c) ≤ D(a,z).

**Proof.** The difference between the right and left sides is 2(a − c)(c − z). Below the left endpoint its two displacement factors are nonpositive. Above the right endpoint both are nonnegative. Inside, the first factor is zero. Thus the difference is nonnegative in every case.
-/

theorem olProjection (R a z : Int) (l : -R ≤ z) (r : z ≤ R) :
    olSq (olClip R a) z + olSq a (olClip R a) ≤
      olSq a z := by
  let c := olClip R a
  have p : 0 ≤ (a - c) * (c - z) := by
    unfold c olClip
    split
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
    · split
      · exact Int.mul_nonneg (by omega) (by omega)
      · simp
  have e : olSq a z =
      olSq c z + olSq a c + 2 * ((a-c)*(c-z)) := by
    unfold olSq
    grind only
  change olSq c z + olSq a c ≤ olSq a z
  omega

/-!
## Paying for movement

Separate the algebra of the proposed step from the order properties of clipping. This lets us track the sign of the excess cost through the entire argument. Reversing that sign would switch which player the inequality protects.

**Exercise 25.3 · Price of a raw step.** For arbitrary integer inputs prove D(x − tg,z) + 2t g(x − z) = D(x,z) + t² g².

**Solution.** Write the raw displacement as (x − z) − tg. In the square the mixed term is −2tg(x − z). It cancels the charge for the current position, leaving the old squared distance and the squared step. The proof checks the polynomial identity directly.
-/

theorem olRaw (x z t g : Int) :
    olSq (x - t*g) z + 2*t*(g*(x-z)) =
      olSq x z + t*t*(g*g) := by
  unfold olSq
  grind only

/-!

**Exercise 25.4 · A one-round certificate.** For a feasible comparator z, write a = x − tg and c for the next action. Bound D(c,z) + 2t g(x − z) + D(a,c) by D(x,z) + t² g².

**Solution.** Use the projected distance inequality with a as proposal and move the excess charge into both sides. The raw step identity evaluates the right side. The correction square stays on the charged side and is available to sum over successive rounds.
-/

theorem olRound (R t x g z : Int) (l : -R ≤ z) (r : z ≤ R) :
    olSq (olStep R t x g) z + 2*t*(g*(x-z)) +
      olSq (x - t*g) (olStep R t x g) ≤
        olSq x z + t*t*(g*g) := by
  unfold olStep
  have p := olProjection R (x - t*g) z l r
  have e := olRaw x z t g
  omega

/-!
# 26. A cumulative guarantee for online linear losses

A participant receives an end-of-day list of rates. A useful audit should replay the exact positions and produce both excess cost and a certificate for its size. Since the rates could have been chosen in response to those positions, the audit should work for every list. All comparisons here charge the fixed comparator against the realized list. We make no prediction about how an opponent would have behaved in a different interaction.

## Three accumulators

Call cumulative excess cost regret. The first recursion sums it with the current position charged before the update. The second adds the squared clipping corrections and ends with the final squared distance to the comparator. Call this quantity the remainder. The third recursion is the sum of the squared rates, or energy. Its inputs contain no positions or comparators.
-/

def olReg (R t z : Int) : Int → List Int → Int
  | _, [] => 0
  | x, g :: s =>
    g*(x-z) + olReg R t z (olStep R t x g) s

def olRem (R t z : Int) : Int → List Int → Int
  | x, [] => olSq x z
  | x, g :: s =>
    olSq (x-t*g) (olStep R t x g) +
      olRem R t z (olStep R t x g) s

def olEnergy : List Int → Int
  | [] => 0
  | g :: s => g*g + olEnergy s

/-!

**Theorem 26.1 · Replay bound.** For every rate list, starting position x and feasible z, the remainder is nonnegative. Adding it to 2t times regret gives at most D(x,z) plus t² times the energy.

**Proof.** Every squared displacement is nonnegative by splitting on its sign. On an empty list only the initial distance remains. Otherwise replay the suffix from the accepted first step c. The suffix inequality charges D(c,z) on its right and the first round includes the same quantity on its left. Add these inequalities and cancel. Distribute the factors of regret and energy to match the recursions. Add the first correction square to the nonnegative suffix remainder.
-/

theorem olReplay (R t z x : Int) (s : List Int)
    (l : -R ≤ z) (r : z ≤ R) :
    0 ≤ olRem R t z x s ∧
    olRem R t z x s + 2*t*olReg R t z x s ≤
      olSq x z + t*t*olEnergy s := by
  have nn (a b : Int) : 0 ≤ olSq a b := by
    unfold olSq
    by_cases k : 0 ≤ a - b
    · exact Int.mul_nonneg k k
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  induction s generalizing x with
  | nil => simp [olRem, olReg, olEnergy, nn]
  | cons g s ih =>
    rcases ih (olStep R t x g) with ⟨a,b⟩
    have u := olRound R t x g z l r
    have v := nn (x - t*g) (olStep R t x g)
    rw [olRem, olReg, olEnergy, Int.mul_add, Int.mul_add]
    omega

/-!
## Unit rate experiments

A common protocol allows the three rates −1, 0 and 1. One can state the contract with interval bounds and leave the consequences of integrality to the proof. A zero rate still takes up a place in the horizon. The energy is useful if a laboratory records many such rounds.

**Lemma 26.2 · A coarse energy budget.** If all entries of a list s lie in the integer interval from −1 to 1, then its energy is at most its length.

**Proof.** Use induction on the list. The head must equal one of −1, 0 or 1. In each case its square is at most one. The interval contract holds for the tail by inclusion, providing the remaining allowance.
-/

theorem olUnit (s : List Int)
    (p : ∀ g ∈ s, -1 ≤ g ∧ g ≤ 1) :
    olEnergy s ≤ (s.length : Int) := by
  induction s with
  | nil => simp [olEnergy]
  | cons g s ih =>
    have a := p g (by simp)
    have b := ih (fun y m => p y (List.mem_cons_of_mem _ m))
    have c : g = -1 ∨ g = 0 ∨ g = 1 := by omega
    rw [olEnergy, List.length_cons]
    rcases c with c | c | c <;> rw [c] <;> omega

/-!
## Matching scale to the horizon

Instead of choosing a fractional step, describe the position limit as tq with q a nonnegative integer. We start at the origin and commit to at most q² rounds. Expressing the bound in these units makes the dependence on the position limit and the horizon visible in one formula.

**Exercise 26.3 · Square horizon.** For positive t, nonnegative q, limit tq, any feasible z and a unit rate list of length at most q², prove that regret from the origin is at most t q².

**Solution.** The product (tq − z)(tq + z) is nonnegative, giving D(0,z) ≤ t² q². Energy is at most q², hence t² times energy costs at most another t² q². Discard the nonnegative remainder in the replay bound. Cancel the positive factor 2t from the resulting inequality.
-/

theorem olSquareBudget (t q z : Int) (s : List Int)
    (a : 0 < t) (b : 0 ≤ q) (l : -(t*q) ≤ z) (r : z ≤ t*q)
    (p : ∀ g ∈ s, -1 ≤ g ∧ g ≤ 1)
    (n : (s.length : Int) ≤ q*q) :
    olReg (t*q) t z 0 s ≤ t*(q*q) := by
  have j : 0 ≤ t*q := Int.mul_nonneg (by omega) b
  have u : 0 ≤ (t*q-z)*(t*q+z) :=
    Int.mul_nonneg (by omega) (by omega)
  have d : olSq 0 z + (t*q-z)*(t*q+z) = t*t*(q*q) := by
    unfold olSq
    grind only
  have e := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans (olUnit s p) n)
    (Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t by omega))
  rcases olReplay (t*q) t z 0 s l r with ⟨v,w⟩
  apply Int.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
  rw [show 2*t*(t*(q*q)) = 2*(t*t*(q*q)) by grind only]
  omega

/-!
## Reading the sign

**Exercise 26.4 · An advantageous move.** Start from zero with limit and step both one. Against the comparator zero, compute regret and remainder on two consecutive rates of one. Show that the regret is −1 and the remainder is 2.

**Solution.** The first payment is zero and the next position is −1. The second payment is −1. The proposal −2 clips to −1, leaving a unit correction and a unit displacement from the comparator. The two squares account for the full remainder.
-/

theorem olCredit :
    olReg 1 1 0 0 [1,1] = -1 ∧
    olRem 1 1 0 0 [1,1] = 2 := by
  decide

/-!
# 27. Geometry for an integer scoring rule

A document classifier may record counts of selected words, flags for structural features and a constant field for an offset. Fix the fields that the learner will inspect. A weight vector gives an integer coefficient to each field and a score adds up products of coefficients and observed values. We want a mistake guarantee that can be checked without rounding a score or choosing a numerical tolerance for a tie.

The next chapters develop the geometry for a perceptron argument. The central tension is between progress along a good reference direction and growth of the learner’s own weight vector. Both are measured with the same list of coordinates. In this chapter we set up the two measurements and study a single addition to the weights. The learning rule will later decide when to perform such an addition.

## Which coordinates count?

Let I be any type of field names. A vector gives an integer for each name. The list J specifies how to read a vector. It can be empty or contain a repeated field. Write ⟨u,v⟩ for the sum of coordinate products over this list in order. Write Q(u) for ⟨u,u⟩, the squared size seen by J. Even when I is a large type, the recursion needs only the finitely many entries requested by J.

It is tempting to assume at the outset that a vector of squared size zero is the zero function. A field not examined by the list lies outside the scope of that test. We will formulate a precise zero condition that only asks about the examined fields.
-/

abbrev OlVec (I : Type) := I → Int

def olAdd {I : Type} (u v : OlVec I) : OlVec I :=
  fun i => u i + v i

def olDot {I : Type} : List I → OlVec I → OlVec I → Int
  | [], _, _ => 0
  | i :: J, u, v => u i * v i + olDot J u v

def olNorm {I : Type} (J : List I) (u : OlVec I) :=
  olDot J u u

/-!

**Lemma 27.1 · Exchange of arguments.** For every coordinate list and pair of integer vectors, ⟨u,v⟩ = ⟨v,u⟩.

**Proof.** On the empty list both sums are zero. On a nonempty list commute multiplication at the first field, then exchange the two vectors in the rest of the list by induction.
-/

theorem olExchange {I : Type} (J : List I) (u v : OlVec I) :
    olDot J u v = olDot J v u := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [olDot, olDot, Int.mul_comm (u i), ih]

/-!
## How a new example changes a score

Consider an update that adds a vector v to the current weights w. To track progress, a proof may repeatedly evaluate the updated vector against the same comparator u. The next identity separates the previous progress from the increment contributed by v. No property of the example selection process enters.

**Proposition 27.2 · Addition in the measured argument.** For every coordinate list and vectors u, w and v one has ⟨u,w + v⟩ = ⟨u,w⟩ + ⟨u,v⟩, where addition is pointwise.

**Proof.** The statement starts with three empty sums. On adding a field i at the head, distribute uᵢ over wᵢ + vᵢ. Apply the induction hypothesis to the tail and collect the terms from the same pair of vectors.
-/

theorem olDotAdd {I : Type} (J : List I) (u w v : OlVec I) :
    olDot J u (olAdd w v) = olDot J u w + olDot J u v := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    simp only [olDot, ih]
    unfold olAdd
    rw [Int.mul_add]
    omega

/-!
## What zero certifies

**Exercise 27.3 · Every examined field.** Show that Q(u) is nonnegative. If Q(u) is zero, prove uᵢ = 0 for every i occurring in J.

**Solution.** The assertions for the empty list are immediate. For the next field, its square is nonnegative whether its sign is positive or negative. Add the nonnegative tail sum. For equality to zero both nonnegative terms must vanish. The head value then vanishes by the zero product property of integers. The induction hypothesis gives the conclusion for every field in the tail.
-/

theorem olFields {I : Type} (J : List I) (u : OlVec I) :
    0 ≤ olNorm J u ∧
    (olNorm J u = 0 → ∀ i ∈ J, u i = 0) := by
  unfold olNorm
  induction J with
  | nil => simp [olDot]
  | cons i J ih =>
    rw [olDot]
    have a : 0 ≤ u i * u i := by
      by_cases b : 0 ≤ u i
      · exact Int.mul_nonneg b b
      · rw [← Int.neg_mul_neg]
        exact Int.mul_nonneg (by omega) (by omega)
    constructor
    · omega
    intro h j m
    rcases List.mem_cons.mp m with c | c
    · subst j
      have d : u i * u i = 0 := by omega
      rcases Int.mul_eq_zero.mp d with r | r <;> exact r
    · exact ih.2 (by omega) j c

/-!
## From two scores to a potential

**Exercise 27.4 · Full cost of an update.** Establish Q(w + x) = Q(w) + 2⟨w,x⟩ + Q(x) on every list.

**Solution.** First distribute the second copy of w + x in the squared size. Exchange arguments in each resulting term and distribute again. One exchange identifies the two mixed terms. Combining those two copies gives the coefficient two.
-/

theorem olUpdateCost {I : Type} (J : List I) (w x : OlVec I) :
    olNorm J (olAdd w x) =
      olNorm J w + 2 * olDot J w x + olNorm J x := by
  unfold olNorm
  rw [olDotAdd, olExchange J (olAdd w x) w,
    olExchange J (olAdd w x) x, olDotAdd, olDotAdd,
    olExchange J x w]
  omega

/-!
# 28. An integer proof of the score bound

Suppose we are handed only Q(u) and Q(w) for a reference vector and a learner. How large a score ⟨u,w⟩ could these two vectors produce? To use the answer in a mistake bound we need control of the square of the score, even when one of the vectors is invisible on the selected coordinates.

The usual geometric picture is to subtract a multiple of one vector from the other, as in an orthogonal projection. That picture suggests dividing by a squared length. For the present integer model we will instead measure a residual vector with both terms scaled by integers. The choice of scale will emerge from a formula with two free coefficients.

## Scaling and mixing

For an integer a write au for the vector with entries a times those of u. The vector can change at fields which are never queried by J. That freedom is important when discussing a zero measured length.
-/

def olScale {I : Type} (a : Int) (u : OlVec I) : OlVec I :=
  fun i => a * u i

/-!

**Lemma 28.1 · Pulling out a coefficient.** For every list J, integer a and vectors u and v, ⟨u,av⟩ = a⟨u,v⟩.

**Proof.** With no fields the identity reads zero equals a times zero. At the head, move a to the front of the product. On the tail apply the induction hypothesis and distribute a through the sum on the right.
-/

theorem olPull {I : Type} (J : List I) (a : Int)
    (u v : OlVec I) :
    olDot J u (olScale a v) = a * olDot J u v := by
  induction J with
  | nil => simp [olDot]
  | cons i J ih =>
    simp only [olDot, ih]
    unfold olScale
    grind only

/-!

**Proposition 28.2 · A binary quadratic form.** For arbitrary integer coefficients a and b, Q(au + bv) = a²Q(u) + 2ab⟨u,v⟩ + b²Q(v).

**Proof.** A score between two scaled vectors reduces to the unscaled score times the two coefficients. Pull out the right coefficient first, exchange the entries and pull out the other one. Exchange once more to restore the original order. Now apply the update formula to au and bv. Using the score reduction on the three terms gives the displayed polynomial.
-/

theorem olMix {I : Type} (J : List I) (u v : OlVec I)
    (a b : Int) :
    olNorm J (olAdd (olScale a u) (olScale b v)) =
      a*a*olNorm J u + 2*a*b*olDot J u v + b*b*olNorm J v := by
  have pair (c d : Int) (x y : OlVec I) :
      olDot J (olScale c x) (olScale d y) =
        c*d*olDot J x y := by
    rw [olPull, olExchange, olPull, olExchange J y x]
    ac_rfl
  rw [olUpdateCost]
  unfold olNorm
  rw [pair, pair, pair]
  grind only

/-!
## A degenerate measurement

**Exercise 28.3 · Invisible directions.** If Q(u) = 0 then ⟨u,v⟩ = 0 for every v on the same list.

**Solution.** Apply the zero condition of Chapter 27 to u, obtaining a zero entry for each named coordinate. Induct on the list with this condition. At each head the product vanishes, and membership of any tail field in the original list supplies the tail condition. The empty score is zero.
-/

theorem olInvisible {I : Type} (J : List I) (u v : OlVec I)
    (z : olNorm J u = 0) : olDot J u v = 0 := by
  have p := (olFields J u).2 z
  clear z
  induction J with
  | nil => rfl
  | cons i J ih =>
    have r := ih (fun j h => p j (List.mem_cons_of_mem _ h))
    rw [olDot, p i (by simp), r]
    simp

/-!
## The residual that clears a denominator

Write q = Q(u) and c = ⟨u,v⟩. Form the vector qv − cu, using −c as the coefficient on u. It is chosen to let the two terms involving c² in the expansion combine into a single subtraction. The score bound will then follow from a nonnegative square. The zero case needs its own argument because the positive factor used in cancellation would be unavailable there.

**Exercise 28.4 · Cauchy–Schwarz on a list of coordinates.** Show ⟨u,v⟩² ≤ Q(u)Q(v) for every list, including lists with repeated names and the empty list.

**Solution.** If q is zero, invisibility makes c zero and both sides vanish. Otherwise q is positive by nonnegativity. Apply the binary quadratic formula with coefficients −c and q to u and v. The squared size of the residual is q(q Q(v)) − q(c²), which is nonnegative. Cancel q in the resulting inequality between products.
-/

theorem olCauchy {I : Type} (J : List I) (u v : OlVec I) :
    olDot J u v * olDot J u v ≤ olNorm J u * olNorm J v := by
  by_cases z : olNorm J u = 0
  · rw [olInvisible J u v z, z]
    simp
  let q := olNorm J u
  let c := olDot J u v
  have p : 0 < q := by
    have h := (olFields J u).1
    unfold q
    omega
  have r := (olFields J
    (olAdd (olScale (-c) u) (olScale q v))).1
  have d : olNorm J (olAdd (olScale (-c) u) (olScale q v)) =
      q*(q*olNorm J v) - q*(c*c) := by
    rw [olMix]
    change -c * -c * q + 2 * -c * q * c + q*q*olNorm J v =
      q*(q*olNorm J v) - q*(c*c)
    grind only
  rw [d] at r
  change c*c ≤ q*olNorm J v
  apply Int.le_of_mul_le_mul_left _ p
  omega

/-!
# 29. The perceptron on signed examples

A learner stores a weight vector w. A labeled example consists of fields v and a sign y, either 1 or −1. We present feedback to the update rule as a single vector x = yv. In this representation a positive score ⟨w,x⟩ means strict agreement. We count a nonpositive score as a mistake and add x to w on that event. This is the perceptron convention in which a tie always triggers an update.

**Figure 29 · A signed update.** An example with nonpositive signed score contributes its vector. The zero case is counted as an update.

There is a distinction between making a prediction and recording its signed score. At prediction time the learner has the fields and its current weights. The signed vector belongs to the feedback record. A report of the number of updates under the convention used here includes ties on examples of either sign. It should be labeled accordingly when compared with results for a classifier that always resolves a tie toward a particular label.

## Replay from a checkpoint

The list s consists of signed examples. Write w′ for the weights after replay and M for the integer count of updates. Starting from arbitrary weights will let the proof cover a suffix of a training run without resetting the learner. The list of fields J stays fixed even if the examples themselves change adaptively.
-/

def olLearn {I : Type} (J : List I) :
    OlVec I → List (OlVec I) → OlVec I
  | w, [] => w
  | w, x :: s =>
    if olDot J w x ≤ 0 then olLearn J (olAdd w x) s
    else olLearn J w s

def olErrors {I : Type} (J : List I) :
    OlVec I → List (OlVec I) → Int
  | _, [] => 0
  | w, x :: s =>
    if olDot J w x ≤ 0 then 1 + olErrors J (olAdd w x) s
    else olErrors J w s

/-!
## A ceiling on growth

**Theorem 29.1 · Squared size after replay.** Suppose Q(x) ≤ B for every example in s. For any starting vector w, the count M is nonnegative and Q(w′) ≤ Q(w) + MB.

**Proof.** Use induction on the log with the starting vector free. For an empty log the count is zero and the vector stays fixed. On a positive first score the tail alone determines both outputs. On a nonpositive score the squared size of w + x is Q(w) + 2⟨w,x⟩ + Q(x), at most Q(w) + B. Use this as the initial allowance for the suffix bound. The first update adds one to the suffix count and supplies the extra B.
-/

theorem olGrowth {I : Type} (J : List I) (w : OlVec I)
    (s : List (OlVec I)) (B : Int)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    0 ≤ olErrors J w s ∧
    olNorm J (olLearn J w s) ≤ olNorm J w + olErrors J w s * B := by
  induction s generalizing w with
  | nil => simp [olErrors, olLearn]
  | cons x s ih =>
    have u := h x (by simp)
    have r := fun a => ih a
      (fun y m => h y (List.mem_cons_of_mem _ m))
    rw [olLearn, olErrors]
    split
    · have p := r (olAdd w x)
      rw [olUpdateCost] at p
      rw [Int.add_mul, Int.one_mul]
      omega
    · exact r w

/-!
## Paying for poor reference scores

An analyst chooses a reference vector u and a desired integer margin γ. Charge an example its shortfall max(0, γ − ⟨u,x⟩). This is a hinge loss on signed scores. Sum these charges over the entire list to get H. They are evaluated against the fixed reference vector, independently of the learner’s decisions to update. This arrangement permits a post hoc audit with a newly selected reference vector.
-/

def olHinge {I : Type} (J : List I) (u : OlVec I)
    (g : Int) : List (OlVec I) → Int
  | [] => 0
  | x :: s => max 0 (g - olDot J u x) + olHinge J u g s

/-!

**Theorem 29.2 · Progress with shortfalls.** For any signed log, starting weight w, reference vector u and integer γ, the inequality ⟨u,w⟩ + Mγ ≤ ⟨u,w′⟩ + H holds.

**Proof.** For an empty log the scores coincide and there are no charges. If the first example triggers an update, apply the induction bound starting at w + x. The new initial score is ⟨u,w⟩ + ⟨u,x⟩. Adding the head shortfall to the reference score on x supplies at least γ, which covers one more update. When the learner skips x, the suffix bound starts at w. Adding the nonnegative head shortfall preserves that bound.
-/

theorem olProgress {I : Type} (J : List I) (u w : OlVec I)
    (s : List (OlVec I)) (g : Int) :
    olDot J u w + olErrors J w s * g ≤
      olDot J u (olLearn J w s) + olHinge J u g s := by
  induction s generalizing w with
  | nil => simp [olErrors, olLearn, olHinge]
  | cons x s ih =>
    rw [olLearn, olErrors, olHinge]
    split
    · have p := ih (olAdd w x)
      rw [olDotAdd] at p
      rw [Int.add_mul, Int.one_mul]
      omega
    · have p := ih w
      omega

/-!
## Two starting conditions

For the clean margin case we want a way to eliminate H. For a fresh run we also want to eliminate both appearances of the initial vector in the replay bounds. These simplifications concern different inputs. The first is a condition on a fixed comparator and all the signed examples. The second is a choice made before replay.

**Exercise 29.3 · No shortfall.** Suppose every signed example x has reference score at least γ. Show H = 0 on the entire list.

**Solution.** Start with the empty sum. For a nonempty list the head difference γ − ⟨u,x⟩ is nonpositive, making its maximum with zero equal to zero. Every tail entry meets the same score condition, so induction gives zero for the rest.
-/

theorem olClean {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (g : Int)
    (h : ∀ x ∈ s, g ≤ olDot J u x) :
    olHinge J u g s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have a := h x (by simp)
    have b := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    rw [olHinge, b]
    omega

def olOrigin (I : Type) : OlVec I := fun _ => 0

/-!

**Exercise 29.4 · Initializing at zero.** For any list and reference vector, prove that the reference score on the origin and the squared size of the origin are both zero.

**Solution.** Show first that every score with the origin as second argument vanishes. In the induction step the head product has a zero factor and the tail score vanishes by induction. Use this identity once with the reference vector and once with the origin itself.
-/

theorem olFresh {I : Type} (J : List I) (u : OlVec I) :
    olDot J u (olOrigin I) = 0 ∧
    olNorm J (olOrigin I) = 0 := by
  have z (v : OlVec I) : olDot J v (olOrigin I) = 0 := by
    induction J with
    | nil => rfl
    | cons i J ih =>
      rw [olDot, ih]
      simp [olOrigin]
  exact ⟨z u, z (olOrigin I)⟩

/-!
# 30. Margin guarantees with and without exceptions

How much can be learned from a single pass if examples can arrive in any order? Imagine receiving an audit file with signed examples, an upper bound B on their squared sizes and a proposed reference vector u. A claim of separation at margin γ invites two checks. We need to inspect the reference scores on the examples. We also need to ask how large the reference vector was allowed to become.

Use the same coordinates J throughout. Start at the origin and write M for the number of updates. Denote the final weight by w′, the reference squared size by U = Q(u), and the final score against the reference by C = ⟨u,w′⟩. Let H be the total shortfall at the chosen margin. The quantity C is signed. An argument that squares a lower bound on C must first attend to its sign.

## Combining the two accounts

**Proposition 30.1 · The final score as intermediary.** Suppose every example has squared size at most B. For any integer margin one has M ≥ 0, Mγ ≤ C + H and C² ≤ U(MB).

**Proof.** The growth result supplies nonnegativity of M and an upper bound on the squared size of w′. At the origin both the initial reference score and initial squared size vanish. The progress inequality therefore gives Mγ ≤ C + H, and growth gives Q(w′) ≤ MB. Use Cauchy–Schwarz on u and w′ and multiply the size bound by the nonnegative U.
-/

theorem olLedger {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    let M := olErrors J (olOrigin I) s
    let C := olDot J u (olLearn J (olOrigin I) s)
    0 ≤ M ∧ M*g ≤ C + olHinge J u g s ∧
      C*C ≤ olNorm J u * (M*B) := by
  rcases olGrowth J (olOrigin I) s B h with ⟨m,p⟩
  have r := olProgress J u (olOrigin I) s g
  rcases olFresh J u with ⟨a,b⟩
  rw [a, Int.zero_add] at r
  rw [b, Int.zero_add] at p
  exact ⟨m, r, Int.le_trans (olCauchy J u _)
    (Int.mul_le_mul_of_nonneg_left p (olFields J u).1)⟩

/-!
## The separable case

The following statement gives a margin guarantee in the spirit of the classical perceptron convergence argument. It is an inequality about a finite run. There is no random draw of a training sample and no independent test distribution in its hypotheses. It is useful to keep the claim in this form when reproducing a mistake count on a sequence chosen by an opponent.

**Theorem 30.2 · A margin budget.** Assume B ≥ 0 and γ > 0. If every signed example has squared size at most B and reference score at least γ, then Mγ² ≤ UB.

**Proof.** The shortfall is zero. Thus 0 ≤ Mγ ≤ C, and squaring preserves the inequality. By the previous result (Mγ)² ≤ U(MB). If M is positive, cancel one copy from the two sides after regrouping. If M is zero the desired statement follows from nonnegativity of U and B.
-/

theorem olSeparable {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int) (b : 0 ≤ B) (a : 0 < g)
    (h : ∀ x ∈ s, olNorm J x ≤ B)
    (p : ∀ x ∈ s, g ≤ olDot J u x) :
    olErrors J (olOrigin I) s * (g*g) ≤ olNorm J u * B := by
  let M := olErrors J (olOrigin I) s
  let C := olDot J u (olLearn J (olOrigin I) s)
  rcases olLedger J u s B g h with ⟨m,r,q⟩
  rw [olClean J u s g p, Int.add_zero] at r
  change 0 ≤ M at m
  change M*g ≤ C at r
  have z : 0 ≤ M*g := Int.mul_nonneg m (by omega)
  have v := Int.mul_le_mul r r z (by omega)
  change M*(g*g) ≤ olNorm J u * B
  by_cases y : M = 0
  · rw [y, Int.zero_mul]
    exact Int.mul_nonneg (olFields J u).1 b
  apply Int.le_of_mul_le_mul_left _ (show 0 < M by omega)
  calc
    M * (M*(g*g)) = M*g*(M*g) := by ac_rfl
    _ ≤ C*C := v
    _ ≤ olNorm J u * (M*B) := q
    _ = M * (olNorm J u * B) := by ac_rfl

/-!
## When a few examples spoil the margin

A list may contain a mislabeled entry or observations close to a decision boundary. Insisting on zero H would make the preceding result inapplicable. To retain a guarantee, distinguish the case where the observed shortfall is large enough to pay for half the claimed progress from the case where the final score must supply that half. This avoids solving a quadratic equation for M.

**Exercise 30.3 · A loss-sensitive alternative.** Assume B ≥ 0, γ > 0 and Q(x) ≤ B on every example. With no restriction on reference scores, show that Mγ ≤ 2H or Mγ² ≤ 4UB.

**Solution.** If the first inequality holds there is nothing to prove. Otherwise the progress inequality forces Mγ ≤ 2C. Both sides are nonnegative, so squaring and using the intermediary result gives (Mγ)² ≤ 4U(MB). To justify cancellation, distinguish zero updates first. With zero updates the second bound follows from U ≥ 0 and B ≥ 0. With positive count, cancel one M.
-/

theorem olExceptions {I : Type} (J : List I) (u : OlVec I)
    (s : List (OlVec I)) (B g : Int) (b : 0 ≤ B) (a : 0 < g)
    (h : ∀ x ∈ s, olNorm J x ≤ B) :
    let M := olErrors J (olOrigin I) s
    M*g ≤ 2*olHinge J u g s ∨
      M*(g*g) ≤ 4*olNorm J u * B := by
  let M := olErrors J (olOrigin I) s
  let C := olDot J u (olLearn J (olOrigin I) s)
  rcases olLedger J u s B g h with ⟨m,r,q⟩
  change 0 ≤ M at m
  change M*g ≤ C + olHinge J u g s at r
  change C*C ≤ olNorm J u * (M*B) at q
  by_cases d : M*g ≤ 2*olHinge J u g s
  · exact Or.inl d
  right
  change M*(g*g) ≤ 4*olNorm J u * B
  have k : M*g ≤ 2*C := by omega
  have z : 0 ≤ M*g := Int.mul_nonneg m (by omega)
  have v := Int.mul_le_mul k k z (by omega)
  by_cases y : M = 0
  · rw [y, Int.zero_mul]
    exact Int.mul_nonneg
      (Int.mul_nonneg (by decide) (olFields J u).1) b
  apply Int.le_of_mul_le_mul_left _ (show 0 < M by omega)
  calc
    M * (M*(g*g)) = M*g*(M*g) := by ac_rfl
    _ ≤ 2*C*(2*C) := v
    _ = 4*(C*C) := by grind only
    _ ≤ 4*(olNorm J u * (M*B)) :=
      Int.mul_le_mul_of_nonneg_left q (by decide)
    _ = M * (4*olNorm J u * B) := by ac_rfl

/-!
## Touching the margin budget

To test a constant, look for a run where updates cost the full allowed squared size and the final vector points along the reference direction. The tie convention matters for this test. Take two fields in the order false and true. Let the reference be (1,0) and use the two signed examples (1,1) and (1,−1) in that order.
-/

def olAxis : OlVec Bool := fun i => if i then 0 else 1

def olPair : List (OlVec Bool) :=
  [fun _ => 1, fun i => if i then -1 else 1]

/-!

**Exercise 30.4 · A sharp two-field run.** Verify that both examples have squared size two and reference score one, that U = 1 and that exactly two updates occur. Check equality in the margin budget with B = 2 and γ = 1.

**Solution.** Each squared size is the sum of two unit squares and each reference score reads only the first field. The first update is made at the origin. With weights (1,1) the next score is 1 − 1 = 0, also triggering an update. The count is two and both sides of the budget equal two.
-/

theorem olTouch :
    let J := [false,true]
    let M := olErrors J (olOrigin Bool) olPair
    (∀ x ∈ olPair, olNorm J x = 2 ∧ olDot J olAxis x = 1) ∧
    olNorm J olAxis = 1 ∧ M = 2 ∧
    M*(1*1) = olNorm J olAxis * 2 := by
  constructor
  · intro x h
    simp [olPair] at h
    rcases h with r | r <;> subst x <;> decide
  · decide

/-!
# 31. A rectifier with an exact specification

Imagine a sensor reporting signed counts relative to a reference level. A value of minus three and a value of plus three are equally far from the reference, yet a detector of excess load may want to respond to only one of them. Later, another module may need the sign back. What information should pass from the sensor to the detector if we want both operations available?

We study integer networks. This is a modeling choice about what the inputs, parameters and intermediate values mean. A count can be positive or negative and there is no fixed machine word size. In particular, saturation of a physical instrument is an extra operation to be modeled. Use this setting to distinguish questions about the architecture from questions about rounding. A claim about this network has to hold on the specified integer domain. Extending a statement to a continuum of possible inputs requires its own proof.

## A single active region

Write R(x) for the maximum of x and zero, the rectified linear unit or ReLU. Think of an affine measurement arriving at the unit as a signed score. The output can be passed to another affine measurement. A unit with incoming value zero is on the boundary of its active region. We use a weak inequality when choosing either formula at that boundary. There is no derivative convention in this definition.

We will measure scalar perturbations by the absolute value of a difference, stored in Lean as a natural number. This keeps bounds nonnegative even when coordinates are signed. For example a specification involving radius r should allow both an increase by r and a decrease by r. A rule concerning only upward movements would be weaker and could miss a threshold crossing in the other direction.
-/

def netRect (x : Int) : Int := max x 0

def netDist (x y : Int) : Nat := (x-y).natAbs

/-!

**Lemma 31.1 · A nearest nonnegative output.** The rectified value is nonnegative. For every nonnegative integer z it is at least as close to x as z is. Equality of the two distances forces z to be the rectified value.

**Proof.** For x nonnegative the output is x and only x gives zero distance. For x negative the distance to z is z−x, which is smallest at z zero and strictly larger for every positive z. Both cases give the claimed uniqueness.
-/

theorem netNearest (x z : Int) (h : 0 ≤ z) :
    0 ≤ netRect x ∧ netDist x (netRect x) ≤ netDist x z ∧
    (netDist x (netRect x) = netDist x z → z = netRect x) := by
  unfold netDist netRect
  omega

/-!

**Proposition 31.2 · A gate cannot enlarge a scalar discrepancy.** For any two integer inputs, their order is preserved weakly and the distance of the outputs is at most the distance of the inputs.

**Proof.** If both inputs are nonpositive their outputs coincide. If both are nonnegative neither changes. For inputs on opposite sides the nonpositive one moves up to zero without passing the nonnegative one. The distance decreases by the size of that movement. These cases include either input equal to zero.
-/

theorem netGateBound (x y : Int) :
    (x ≤ y → netRect x ≤ netRect y) ∧
    netDist (netRect x) (netRect y) ≤ netDist x y := by
  unfold netDist netRect
  omega

/-!
## Two channels and a capped response

A design for carrying signed information sends one channel the original measurement and another its negation. Both channels pass through rectifiers. A subsequent affine readout can attach opposite signs to the outputs or identical signs to the outputs. A related architecture for a capped response sends one copy of the measurement through an unshifted rectifier and subtracts the response to a shifted measurement. These are useful local designs because they specify exactly which affine operations are needed. When looking at a diagram, distinguish negation before the gate from negation of the output.

**Exercise 31.3 · A signed pair of channels.** Construct readouts from R(x) and R(−x) that recover x and its distance to zero. Prove both identities for all signed counts including the boundary.

**Solution.** Use the difference in the order displayed for the signed value and the sum for its distance, interpreting the natural distance as an integer. For x nonnegative the channels are x and zero. For x negative they are zero and −x. At zero both formulas agree with the requested outputs.
-/

theorem netTwoChannels (x : Int) :
    netRect x - netRect (-x) = x ∧
    netRect x + netRect (-x) = (netDist x 0 : Int) := by
  unfold netDist netRect
  omega

/-!

**Exercise 31.4 · Specify a cap.** Let c be a nonnegative integer. Use the difference R(x)−R(x−c) and prove it equals x clipped to the interval from zero to c. Include the case c zero.

**Solution.** For x below zero both gates close. For x between zero and c only the unshifted response can contribute. Above c the two active linear terms cancel the variable part and leave c. If c is zero the two responses agree everywhere, giving the zero cap.
-/

theorem netCap (x c : Int) (h : 0 ≤ c) :
    netRect x - netRect (x-c) = min (max x 0) c := by
  unfold netRect
  omega

/-!
## Reading the specifications

The nearest-point test compares the output with every feasible scalar replacement. The discrepancy test compares two inputs to the same unit. In a robustness argument we will use the second comparison inside larger networks where a global nearest-point interpretation is unavailable. In a representation argument the channel identities are the useful ones. A proof that an architecture can express a function still leaves open such questions as which training procedure would find the required weights and what error it would incur on new observations.
-/

/-!
# 32. A tent at every observed count

Suppose an engineer proposes to test a network on a calibration table. Each distinct integer input has its own target response, with signs allowed. Start by asking a representation question. Is agreement on the entire table evidence that the network has inferred a simple relation between neighboring counts? We will construct a family of networks that can fit an arbitrary such table and assign a prescribed default outside it.

**Figure 32 · Local responses.** Three translated tents of unit height. Each tent vanishes at the other two integer centers.

## Localize first

Given a center c, consider the function obtained by subtracting R(c−x) and R(x−c) from one and applying a final rectifier. Call it a tent. There are two hidden responses directed away from the center and a final gate deciding whether their combined size reaches one. Here the integer domain matters. When testing the argument on paper, consider what happens to a proposed proof that replaces the phrase positive integer by positive real.

For a finite list of centers and a function f giving the desired coefficient at a center, define a readout by summing f(c) times the tent at c over the list. Every occurrence contributes a separate summand. To interpret the readout as interpolation we will require the center list to be free of repetitions. On a list with repeated centers there is a different semantics to consider.
-/

def netTent (c x : Int) :=
  netRect (1-netRect (x-c)-netRect (c-x))

def netTable (f : Int → Int) : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => f c * netTent c x + netTable f cs x

/-!

**Lemma 32.1 · Exact localization.** The tent has value one at its center and zero at every other integer.

**Proof.** At the center both inner gates return zero. Away from the center one signed difference is a positive integer, hence at least one. Its gate supplies at least one and the other gate supplies zero. The outer gate therefore receives a nonpositive value.
-/

theorem netTentSpec (c x : Int) :
    netTent c x = if x = c then 1 else 0 := by
  unfold netTent netRect
  split <;> omega

/-!

**Theorem 32.2 · Arbitrary calibration on a finite set.** For every duplicate-free list of integer centers and every integer-valued target f, the tent readout at x equals f(x) when x is listed and equals zero otherwise.

**Proof.** Induct on the list. An empty list contributes zero. For a first center c equal to x, the head term gives f(x) by the tent specification and the tail contains no x by the absence of duplicates. Apply the induction hypothesis to see that its contribution vanishes. For c different from x the head contributes zero and the tail determines membership and the answer.
-/

theorem netCalibrate (f : Int → Int) (cs : List Int)
    (h : cs.Nodup) (x : Int) :
    netTable f cs x = if x ∈ cs then f x else 0 := by
  induction cs with
  | nil => simp [netTable]
  | cons c cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [netTable,netTentSpec,ih tail]
    by_cases e : x = c
    · subst x
      simp [fresh]
    · simp [e]

/-!
## What to do off the table

The response away from the centers is a design decision. Suppose b is a reference response available before any calibration. We may want every uncalibrated value to keep that reference and each calibrated point to replace it by the target response. This is an additive residual design. The reference could itself be another function of the input, and the displacements needed for calibration can then be measured against that function at the centers. The next problem tests the full pointwise specification for this more general construction.

**Exercise 32.3 · A reference that depends on the query.** For a duplicate-free list of centers and any integer functions f and b, add b(x) to the table readout with coefficients f(c)−b(c). Show that this agrees with f on the listed inputs and with b everywhere else.

**Solution.** Apply the calibration theorem to the displacement function. At a listed input the added reference cancels its negative in the displacement. Elsewhere the sum of displacements is zero and only the reference remains.
-/

theorem netBaseline (f b : Int → Int) (cs : List Int)
    (h : cs.Nodup) (x : Int) :
    b x + netTable (fun c => f c-b c) cs x =
      if x ∈ cs then f x else b x := by
  rw [netCalibrate _ cs h]
  split <;> omega

/-!

**Exercise 32.4 · Repeated measurements.** A preprocessing program appends a second copy of the first center. On the table consisting of just two copies of c, determine the response at every x and characterize when the center response still equals f(c).

**Solution.** Both terms have the same tent. At c their sum is twice the coefficient, and away from c both vanish. Twice an integer equals that integer exactly when it is zero. A list of repeated measurements thus needs an explicit aggregation policy to serve as the intended interpolation table.
-/

theorem netDuplicate (f : Int → Int) (c x : Int) :
    netTable f [c,c] x = (if x = c then 2*f c else 0) ∧
    (netTable f [c,c] c = f c ↔ f c = 0) := by
  simp only [netTable,netTentSpec]
  by_cases h : x = c
  · simp [h] <;> omega
  · simp [h] <;> omega

/-!
## A test of generalization claims

Separate a finite table from an assumption on how neighboring inputs are related. In this design the coefficients are supplied independently at the centers. The calibration identity has no statistical premise and makes no prediction about a population. When comparing an interpolation argument with an empirical accuracy estimate, record whether the evaluation inputs were also used to set the coefficients. In Chapter 34 we will replace the informal description by syntax for building the network from elementary operations.
-/

/-!
# 33. A binary pattern requiring a hidden response

An input arrives on two wires, each carrying a bit encoded by zero or one. The desired output is one exactly when the two bits disagree. A single affine classifier has three integer parameters u,v,b and declares the positive class when ux+vy+b is strictly positive. This convention assigns a zero score to the negative class. Does a change of scale or a different integer bias let a single classifier perform the task?

**Figure 33 · Opposite corners.** Equal bits receive one label and unequal bits receive the other. The two diagonals connect the equal-output pairs.

## A four-point obstruction

We can write the four required decisions as one logical statement about u,v,b. Each decision constrains a score before the last threshold. The advantage of working with all four scores together is that an affine function cannot assign them independently. The obstruction below holds for arbitrary signed parameters in the specified domain. We are proving a limit of the model class, without choosing any training objective.

To compare with a two-channel detector define the response at signed inputs x,y by adding R(x−y) and R(y−x). For the bit test we restrict both inputs to the displayed encoding. We also define a fold over a list of bits which feeds the current bit and the response on the remaining suffix into this detector. Its purpose is to examine how the representation result behaves when a small network is used repeatedly.
-/

def netDisagree (x y : Int) := netRect (x-y)+netRect (y-x)

def netBit (b : Bool) : Int := if b then 1 else 0

def netParity : List Bool → Int
  | [] => 0
  | b :: bs => netDisagree (netBit b) (netParity bs)

/-!

**Theorem 33.1 · Four inequalities cannot hold together.** There are no integer u,v,b such that both scores on equal bits are nonpositive and both scores on unequal bits are positive.

**Proof.** Adding the two scores for equal bits gives u+v+2b. The two unequal scores have the same sum. If both of the former were nonpositive and both of the latter positive, this number would be simultaneously nonpositive and positive.
-/

theorem netAffineXor (u v b : Int) :
    ¬ (b ≤ 0 ∧ u+v+b ≤ 0 ∧ 0 < u+b ∧ 0 < v+b) := by
  omega

/-!

**Exercise 33.2 · A hidden realization.** Prove that the two-channel detector on encoding the bits a and b gives the encoded Boolean exclusive or. Use the convention that the Boolean expression a different from b evaluates to true exactly for disagreement.

**Solution.** On equal bits both signed differences are zero. On input zero then one only the second gate is active at value one, and on input one then zero only the first is. These four possibilities exhaust the Boolean domain.
-/

theorem netXorGate (a b : Bool) :
    netDisagree (netBit a) (netBit b) = netBit (a != b) := by
  cases a <;> cases b <;> decide

/-!
## Close the recursion on actual bits

A proof for a pair of input bits is useful inside the fold only after we know what emerges from the tail. Computing parity by repeatedly applying a formula that happens to classify the two-bit examples would be hazardous if some of its scores were, for example, seven instead of one. Use an induction invariant that remembers the exact encoded output and hence the domain needed by the next gate.

The function counting ones below uses a natural number and the parity test asks whether its remainder modulo two equals one. The detector itself keeps signed counts. Writing the invariant across these two representations is useful when testing code that converts labels to integer predictions.
-/

def netOnes : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat+netOnes bs

/-!

**Proposition 33.3 · A reusable parity circuit.** For every finite bit list the rectified fold returns the encoding of the test that the number of true bits has remainder one modulo two.

**Proof.** The empty suffix has count zero and its encoded test is zero. Assume the suffix result has the asserted encoding. The gate identity now applies. A false head leaves the count and the bit unchanged. A true head adds one, interchanging the two possible remainders modulo two, and the gate flips the suffix bit. This gives the claimed encoding on the longer list.
-/

theorem netFoldParity (bs : List Bool) :
    netParity bs = netBit (decide (netOnes bs % 2 = 1)) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [netParity,ih,netXorGate,netOnes]
    cases b with
    | false => simp
    | true =>
      have h : netOnes bs % 2 = 0 ∨ netOnes bs % 2 = 1 := by
        omega
      rcases h with h | h
      · have e : (1+netOnes bs)%2 = 1 := by omega
        simp [h,e]
      · have e : (1+netOnes bs)%2 = 0 := by omega
        simp [h,e]

/-!

**Exercise 33.4 · The encoding matters.** If the two input levels are zero and a positive integer c, compute the response on both unequal pairs and on the pair of high levels. When will the unequal response have the desired numerical value one?

**Solution.** On unequal pairs the positive difference is c and the negative difference is rectified to zero. On the high pair both vanish. The unequal response is one exactly when c is one. Thus a threshold decision and the value supplied to a subsequent gate pose different questions.
-/

theorem netEncoding (c : Int) (h : 0 < c) :
    netDisagree 0 c = c ∧ netDisagree c 0 = c ∧
    netDisagree c c = 0 ∧ (netDisagree 0 c = 1 ↔ c = 1) := by
  unfold netDisagree netRect
  omega

/-!
# 34. A language for networks

To certify an architecture, it helps to separate its description from the function it computes. A designer may present a diagram with hidden responses and a final score. A verifier needs a finite description of the allowed nodes and how the children of a node supply its operands. Start with an expression tree for one scalar output. Multiple outputs can share an input assignment, as in Chapter 36.

For a comparison with work on representation by ReLU networks, read Arora, Basu, Mianjy and Mukherjee alongside the construction below. Keep track of three choices when comparing statements. On which domain must the realized function be correct? What restrictions are placed on the weights? Which measures of the size of a realization occur in the conclusion? Here our immediate objective is a compiler whose output has a specified meaning, with no optimality requirement on its size.

## The five constructors

An index type I names the coordinates, and an input x assigns an integer to every index. A leaf of the tree either reads a coordinate or supplies a fixed integer. An internal node adds two responses, multiplies a response by an integer constant, or rectifies a response. Multiplication of two computed responses is deliberately absent. For a finite feature vector one may choose I to be the indices of its entries. For a scalar input one may choose the type with just one element, called Unit in the code.

The evaluator consumes an expression and an input assignment. Building an expression that contains a subtraction requires an addition and a scaling by minus one. To replace one network's input coordinates by another collection of networks, use substitution. Give one replacement expression on the new index type J for each old coordinate in I. Traverse the tree, replacing input leaves while retaining constants and all internal operations. Reusing a coordinate in a tree can duplicate the replacement expression. The semantics here concerns values and makes no promise about how much memory a compiler would use.
-/

inductive netExpr (I : Type) where
  | read (i : I)
  | bias (b : Int)
  | plus (a b : netExpr I)
  | scale (w : Int) (a : netExpr I)
  | gate (a : netExpr I)

def netEval {I : Type} (x : I → Int) : netExpr I → Int
  | .read i => x i
  | .bias b => b
  | .plus a b => netEval x a + netEval x b
  | .scale w a => w * netEval x a
  | .gate a => netRect (netEval x a)

def netSub {I : Type} (a b : netExpr I) : netExpr I :=
  .plus a (.scale (-1) b)

def netReplace {I J : Type} (p : I → netExpr J) :
    netExpr I → netExpr J
  | .read i => p i
  | .bias b => .bias b
  | .plus a b => .plus (netReplace p a) (netReplace p b)
  | .scale w a => .scale w (netReplace p a)
  | .gate a => .gate (netReplace p a)

/-!

**Exercise 34.1 · Implement a difference.** For every assignment x and every pair of expressions a,b, prove that evaluating the subtraction constructor gives the first value minus the second.

**Solution.** Unfold the two constructors used to define subtraction. The scale contributes minus one times the second value, which is its additive inverse. Adding that inverse is the required difference.
-/

theorem netEvalSub {I : Type} (x : I → Int) (a b : netExpr I) :
    netEval x (netSub a b) = netEval x a - netEval x b := by
  simp [netSub,netEval,Int.sub_eq_add_neg]

/-!

**Theorem 34.2 · Substitution preserves evaluation.** Take any input x on J, a replacement p from I to expressions on J, and an expression a on I. Evaluating the replaced expression at x agrees with evaluating a on the assignment whose coordinate i is the value of p(i) at x.

**Proof.** Induct on the expression. At an input leaf the two prescriptions give the same value by the definition of the new assignment. At a constant leaf neither prescription changes the value. At addition, use the two induction equalities and add. At scaling and rectification use the induction equality on the child before applying the common operation. These are all the constructors.
-/

theorem netCompose {I J : Type} (x : J → Int)
    (p : I → netExpr J) (a : netExpr I) :
    netEval x (netReplace p a) =
      netEval (fun i => netEval x (p i)) a := by
  induction a <;> simp_all only [netReplace,netEval]

/-!
## Compile the calibration table

The expression language gives a more demanding formulation of Chapter 32. Rather than allowing an abstract tent as an extra primitive, construct it from the permitted nodes. Use a single input leaf for the count. Subtract a constant for the signed displacement in one direction and reverse the subtraction for the other. The table itself is a sum of these subtrees, with a constant coefficient assigned to each. The construction reads the target function only when selecting coefficients.

There is a useful distinction between verifying the compiler on arbitrary lists and interpreting its output as an interpolant. The first task must preserve whatever value the list semantics specifies, even in the presence of a repeated center. The second task asks for an additional hypothesis on the data to relate that value to the desired response.
-/

def netTentTree (c : Int) : netExpr Unit :=
  let x := netExpr.read ()
  let a := netExpr.gate (netSub x (.bias c))
  let b := netExpr.gate (netSub (.bias c) x)
  .gate (netSub (netSub (.bias 1) a) b)

def netFit (f : Int → Int) : List Int → netExpr Unit
  | [] => .bias 0
  | c :: cs => .plus (.scale (f c) (netTentTree c)) (netFit f cs)

/-!

**Lemma 34.3 · Correctness of the compiled list.** On every integer input and every list of centers, evaluating the expression produced by the compiler agrees exactly with the table function of Chapter 32.

**Proof.** Expand the three subtractions and the gates to obtain the tent formula at each center. The empty sum gives the constant zero. For a nonempty list the scaled tent at its head has the prescribed coefficient and the remaining expression gives the tail readout by induction. The argument never discards an occurrence.
-/

theorem netCompiledTable (f : Int → Int) (cs : List Int) (x : Int) :
    netEval (fun _ => x) (netFit f cs) = netTable f cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [netFit,netEval,netTable,netTentTree,netEvalSub,
      netTent,ih]

/-!

**Exercise 34.4 · An existence theorem for expression trees.** Given a duplicate-free list of centers and any integer function f, prove that a single expression on one input realizes f at those centers and returns zero elsewhere. The choice of expression must precede the choice of the query.

**Solution.** Supply the compiled list as the witness. For an arbitrary query apply compiler correctness, then the calibration theorem with the given absence of duplicates. The witness uses the centers and target coefficients but never depends on which query will be asked.
-/

theorem netRepresent (f : Int → Int) (cs : List Int)
    (h : cs.Nodup) :
    ∃ a : netExpr Unit, ∀ x : Int,
      netEval (fun _ => x) a = if x ∈ cs then f x else 0 := by
  refine ⟨netFit f cs,?_⟩
  intro x
  rw [netCompiledTable,netCalibrate f cs h]

/-!
# 35. Propagating a perturbation through the tree

Suppose the engineer knows that one input coordinate can change by at most seven counts while two others are exact. A single worst radius for the entire vector would hide this difference. We will assign a separate nonnegative budget to each input coordinate and propagate it through every constructor. The result is a certificate about two executions of the same network.

## What is being perturbed?

Fix an index type I. Write r(i) for a natural number attached to coordinate i. The relation between assignments x and y is the collection of inequalities |x(i)−y(i)| ≤ r(i) for every i. No distribution on the disturbances is involved. Parameters stored at scale and bias nodes remain fixed. If a bias is uncertain, a designer can model it as an input instead. The meaning of the budget then changes with the choice of input interface.

For an input leaf retain its budget, and for a constant return zero. At an addition add the child budgets. At a scale multiply by the absolute value of the weight. At a rectifier retain the incoming budget. This last rule is meant to apply even if one evaluation of the gate is positive and the other has output zero. The following local calculations isolate the cost of addition and scaling.
-/

def netNear {I : Type} (r : I → Nat) (x y : I → Int) :=
  ∀ i, netDist (x i) (y i) ≤ r i

def netRadius {I : Type} (r : I → Nat) : netExpr I → Nat
  | .read i => r i
  | .bias _ => 0
  | .plus a b => netRadius r a + netRadius r b
  | .scale w a => w.natAbs * netRadius r a
  | .gate a => netRadius r a

/-!

**Lemma 35.1 · The price of a sum.** For old child values u,v and new child values s,t, the discrepancy of the two sums is at most the sum of their individual discrepancies.

**Proof.** The change of the sum is the sum of u−s and v−t. Apply the triangle inequality for the absolute value on integers. No independence or agreement of signs is required.
-/

theorem netSumDist (u v s t : Int) :
    netDist (u+v) (s+t) ≤ netDist u s + netDist v t := by
  unfold netDist
  rw [show u+v-(s+t) = (u-s)+(v-t) by omega]
  exact Int.natAbs_add_le _ _

/-!

**Exercise 35.2 · Signed weights.** Prove an exact discrepancy formula for a single scale node with integer weight w. Does the formula require w to be positive?

**Solution.** Factor w from the difference of the outputs. The absolute value of a product is the product of absolute values. This holds for negative w and for zero, so no positivity assumption enters.
-/

theorem netScaleDist (w u s : Int) :
    netDist (w*u) (w*s) = w.natAbs * netDist u s := by
  unfold netDist
  rw [← Int.mul_sub,Int.natAbs_mul]

/-!
## A structural certificate

The propagation algorithm sees the expression and the bounds at its leaves. It does not evaluate the network at either assignment. For a given cost model this can make it attractive when many inputs must be screened against the same perturbation specification. A separate question is how much information is lost by ignoring actual intermediate values. A gate which stays closed over the whole admissible region suggests a possibility for improvement.

The central statement quantifies over trees of every finite size and over assignments with no global bound on their values. A program can therefore invoke it for a particular tree without expanding that tree in a proof for every deployed example. The proof has a different branch for every way a tree can be built.
-/

/-!

**Theorem 35.3 · Whole-expression robustness.** For every expression a and every pair x,y satisfying the coordinate budgets r, the discrepancy of the two evaluated outputs is bounded by the propagated radius of a.

**Proof.** Induct on a. At an input leaf use the budget for its coordinate. A constant cannot change. For a sum apply the discrepancy lemma and the two induction bounds. For a scale use the exact formula and monotonicity of multiplication by a natural number. For a gate use the nonexpansion in Proposition 31.2 and then the induction hypothesis. None of these branches requires prior knowledge of the gate pattern.
-/

theorem netRobust {I : Type} (r : I → Nat) (x y : I → Int)
    (h : netNear r x y) (a : netExpr I) :
    netDist (netEval x a) (netEval y a) ≤ netRadius r a := by
  induction a with
  | read i => exact h i
  | bias b => simp [netEval,netRadius,netDist]
  | plus a b ih jh =>
    rw [netEval,netEval,netRadius]
    exact Nat.le_trans (netSumDist _ _ _ _) (Nat.add_le_add ih jh)
  | scale w a ih =>
    rw [netEval,netEval,netScaleDist,netRadius]
    exact Nat.mul_le_mul_left _ ih
  | gate a ih =>
    rw [netEval,netEval,netRadius]
    exact Nat.le_trans (netGateBound _ _).2 ih

/-!
## Where a proof loses correlation

The radius rules treat the two children of an addition separately. A shared input can appear with opposite coefficients in those children. To diagnose the effect construct the same input leaf twice, subtract it from itself and compare the resulting output and certificate. This example concerns the sharpness of a valid certificate. It is useful when an automated verifier reports a radius far larger than any observed perturbation.

**Exercise 35.4 · A bound on a constant function.** On the one-coordinate tree that subtracts an input from itself, show that the value is identically zero while the radius computation returns twice the input radius, however large that radius is.

**Solution.** The evaluated subtraction is the difference of two copies of the same integer. In the radius computation the second copy is scaled by the absolute value of minus one. Both copies contribute the same radius with a positive sign. Their sum is twice that radius.
-/

theorem netLostCorrelation (u : Int) (r : Nat) :
    let a := netSub (.read ()) (.read ())
    netEval (fun _ => u) a = 0 ∧
    netRadius (fun _ => r) a = 2*r := by
  simp [netSub,netEval,netRadius]
  <;> omega

/-!
# 36. A certificate through arbitrary depth

Construct a layer by specifying one scalar expression for each output coordinate. Its inputs are the old coordinates, even when the outputs use the same names. This simultaneous update convention excludes reading a partly updated state. It accommodates skip connections by copying a saved coordinate into the next state. We will use a fixed index type I throughout a stack, and a finite list of layers in execution order.

## Two executions of the stack

The first execution sends an integer assignment through each layer. The second execution sends a natural radius assignment through exactly the same layer descriptions. The latter does not need the intermediate integer states. For clarity the code treats a layer as a function from indices to expressions, so any coordinate can choose its own tree. A uniform width is a convenience of this formulation. Unused entries can be specified by constants, with any required input copies expressed explicitly.

There are two useful ways to verify a compound model. We can check a complete list using one induction, or join smaller certified routines with a common specification of the state at their interface. The next two results justify the list semantics and the propagation bound used in those approaches.
-/

abbrev netLayer (I : Type) := I → netExpr I

def netStep {I : Type} (a : netLayer I) (x : I → Int) :=
  fun i => netEval x (a i)

def netPush {I : Type} (a : netLayer I) (r : I → Nat) :=
  fun i => netRadius r (a i)

def netRun {I : Type} : List (netLayer I) → (I → Int) → I → Int
  | [], x => x
  | a :: layers, x => netRun layers (netStep a x)

def netBound {I : Type} : List (netLayer I) → (I → Nat) → I → Nat
  | [], r => r
  | a :: layers, r => netBound layers (netPush a r)

/-!

**Lemma 36.1 · Join two stacks.** Running the concatenation of two lists of layers equals running the first and then running the second on its output. The same composition law holds for their propagated radii.

**Proof.** Induct on the first list while allowing both starting assignments to vary. For an empty list each equality is the identity law. For a nonempty list pass both starting assignments through the first layer and apply the two induction conclusions to the remaining first list. The second list has not changed.
-/

theorem netStacks {I : Type} (u v : List (netLayer I))
    (x : I → Int) (r : I → Nat) :
    netRun (u++v) x = netRun v (netRun u x) ∧
    netBound (u++v) r = netBound v (netBound u r) := by
  induction u generalizing x r with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    exact ih (netStep a x) (netPush a r)

/-!

**Theorem 36.2 · Depth does not change the specification.** For an arbitrary finite list of layers, starting assignments related by the input radii yield final assignments related by the propagated radii at every output coordinate.

**Proof.** The empty stack returns the given comparison. For the first layer, apply Theorem 35.3 at each output coordinate to obtain the required intermediate relation. Invoke the induction hypothesis on the remaining layers using this entire intermediate radius function. All coordinates in that function refer to the same pair of intermediate executions.
-/

theorem netDeep {I : Type} (layers : List (netLayer I))
    (r : I → Nat) (x y : I → Int) (h : netNear r x y) :
    netNear (netBound layers r) (netRun layers x)
      (netRun layers y) := by
  induction layers generalizing r x y with
  | nil => exact h
  | cons a layers ih =>
    apply ih (netPush a r) (netStep a x) (netStep a y)
    intro i
    exact netRobust r x y h (a i)

/-!
## Is multiplicative growth inevitable?

A sharpness test should ask for both an architecture and a pair of inputs. Merely exhibiting a large value of the radius routine would leave the possibility of cancellation, as in Chapter 35. Consider the one-coordinate layer which doubles its input. Use k repetitions. A separate test uses a rectifier placed ahead of that same stack on an input known to be nonpositive. The difference between the actual executions of these two designs will help motivate the interval calculation of Chapter 38.
-/

def netDouble : netLayer Unit := fun _ => .scale 2 (.read ())

def netAmp (k : Nat) := List.replicate k netDouble

/-!

**Exercise 36.3 · Exponential sensitivity can be attained.** For any number k of doubling layers show that the output at scalar u equals two raised to k times u, and that the corresponding output radius is two raised to k times the input radius r.

**Solution.** Start with the empty stack. Each additional first layer doubles both starting quantities, the second by the absolute value of the weight. Apply induction to those doubled quantities and combine the new factor with the preceding power.
-/

theorem netAmplify (k : Nat) (u : Int) (r : Nat) :
    netRun (netAmp k) (fun _ => u) () = (2 : Int)^k*u ∧
    netBound (netAmp k) (fun _ => r) () = 2^k*r := by
  induction k generalizing u r with
  | zero => simp [netAmp,netRun,netBound]
  | succ k ih =>
    unfold netAmp
    rw [List.replicate_succ,netRun,netBound]
    have g := ih (2*u) (2*r)
    rw [Int.pow_succ,Nat.pow_succ,Int.mul_assoc,Nat.mul_assoc]
    exact g

/-!

**Exercise 36.4 · Test a full perturbation.** Take input zero and a nonnegative input encoded by a natural r. Show that the output discrepancy equals the computed radius for every depth k, including when r is zero.

**Solution.** Apply the previous formulas to both starting points. One result is zero and the other is the integer cast of two raised to k times r. Taking the absolute difference removes any effect of the order and gives exactly the radius formula.
-/

theorem netTight (k r : Nat) :
    netDist (netRun (netAmp k) (fun _ => 0) ())
      (netRun (netAmp k) (fun _ => (r : Int)) ()) =
      netBound (netAmp k) (fun _ => r) () := by
  rw [(netAmplify k 0 r).1,(netAmplify k r r).1,
    (netAmplify k r r).2]
  unfold netDist
  rw [Int.mul_zero,Int.zero_sub,Int.natAbs_neg,Int.natAbs_mul]
  simp

/-!
# 37. Which margins certify a decision?

A model emits one signed score per class. A score is an internal quantity. The external decision rule asks which class has a strictly larger score than every competitor. It treats any tie at the top as a failure to establish a unique winner. This distinction matters even in applications with a deterministic tie breaker. We might require that replacing the tie breaker by any other one would leave the answer unchanged.

**Figure 37 · A margin test.** The leading score needs room for two possible movements. A bound on just one logit does not address the runner-up.

Consider a candidate output certificate with a separate radius b per score. Two competitors with the same nominal score may have very different radii. Which one should concern the designer? We will compare the bottom of the proposed winner's interval against the top of each competitor's interval. The endpoints are allowed perturbations, so we test strict separation.

## Two ways to quantify a margin

For a function s assigning integer scores, write Wins(s,c) for the strict pairwise comparisons favoring c. Write Margin(b,s,c) for the same comparisons after subtracting the radius at c and adding the radius at each competitor. The latter test describes a particular box in score space. A network and an input set will enter only after the box test has been justified.
-/

def netWins {C : Type} (s : C → Int) (c : C) :=
  ∀ j, j ≠ c → s j < s c

def netMargin {C : Type} (b : C → Nat) (s : C → Int) (c : C) :=
  ∀ j, j ≠ c → s j + (b j : Int) < s c - (b c : Int)

/-!

**Lemma 37.1 · A sufficient score test.** Given scores s and t within radii b of each other, Margin(b,s,c) implies Wins(t,c).

**Proof.** Fix any competitor j different from c. Its score in t is at most its upper endpoint. The score of c in t is at least its lower endpoint. By the strict margin the upper endpoint for j lies below the lower endpoint for c. Chaining these three comparisons gives the desired strict inequality.
-/

theorem netScoreTest {C : Type} (b : C → Nat)
    (s t : C → Int) (c : C) (h : netNear b s t)
    (m : netMargin b s c) : netWins t c := by
  intro j hj
  have u := h j
  have v := h c
  have w := m j hj
  unfold netDist at u v
  omega

/-!
## A contract at the last layer

Choose a stack of layers with its usual coordinate set C. Here the same index type serves for inputs and output scores. For example, an iterative classifier can take an initial vector of class scores and refine it by a fixed number of passes. The following certificate has a nominal input x and a symbolic vector r of allowed changes. Evaluation is required at x. The perturbed input y is quantified in the guarantee.

**Theorem 37.2 · Stable classification.** If the final score at x satisfies the margin for class c with the final radii propagated from r, then for every y within r of x the final score at y has strict winner c.

**Proof.** Use the depth theorem to put the two final scores in the relation required by the score test. The propagated radii used there agree exactly with the radii in the assumed margin. Apply the test.
-/

theorem netStable {C : Type} (layers : List (netLayer C))
    (r : C → Nat) (x : C → Int) (c : C)
    (m : netMargin (netBound layers r) (netRun layers x) c)
    (y : C → Int) (h : netNear r x y) :
    netWins (netRun layers y) c :=
  netScoreTest _ _ _ c (netDeep layers r x y h) m

/-!
## Where necessity ends

There are two possible converses. In the first, perturbations can choose every score independently. In the second, they must arise through evaluation of a common network. Explore the first by attacking all comparisons at once. For the second, arrange for two outputs to move in perfect agreement.

**Exercise 37.3 · An extremal vector.** Assume decidable equality of class indices. If c wins strictly for every score vector within b of s, prove Margin(b,s,c).

**Solution.** Choose a vector that takes the lower endpoint at c and the upper endpoint everywhere else. In both cases the displacement has absolute value equal to the prescribed radius. The hypothesis now supplies a strict comparison with each competitor, exactly the corresponding margin condition.
-/

theorem netBoxExact {C : Type} [DecidableEq C]
    (b : C → Nat) (s : C → Int) (c : C)
    (h : ∀ t, netNear b s t → netWins t c) :
    netMargin b s c := by
  let t := fun i => if i = c then s i - (b i : Int)
                    else s i + (b i : Int)
  have k : netNear b s t := by
    intro i
    unfold netDist t
    split <;> omega
  intro j hj
  simpa [t,hj] using h t k j hj

/-!
Take two outputs labeled false and true. Copy the input at false to the false score, then give true a one point advantage over that same signal. Use unit radii at the input. This layer deliberately ignores the other input coordinate.
-/

def netTwins : netLayer Bool
  | false => .read false
  | true => .plus (.read false) (.bias 1)

/-!

**Exercise 37.4 · A correlated score pair.** Show that true wins for every input to this layer and that the propagated unit input radii fail the margin test at every nominal input.

**Solution.** The only competitor is false and its score is one less for every choice of input. Both branches pass the unit radius on the shared reading through unchanged. The proposed strict comparison would put the shared reading plus one below the shared reading itself. This is impossible.
-/

theorem netShared (x : Bool → Int) :
    netWins (netStep netTwins x) true ∧
    ¬ netMargin (netPush netTwins (fun _ => 1))
      (netStep netTwins x) true := by
  constructor
  · intro j hj
    cases j
    · simp only [netStep,netTwins,netEval]
      omega
    · exact (hj rfl).elim
  · intro h
    have k := h false (by decide)
    simp only [netPush,netStep,netTwins,netEval,netRadius] at k
    omega

/-!
# 38. An interval evaluator that sees inactive units

Consider a detector for excess demand on a quiet day. Its incoming signal might be tightly concentrated far below threshold. The absolute weight calculation for its gate passes the entire radius forward. Could we make use of where the signal is located? We now carry a pair of endpoints at every node. This is an alternative semantics for the same network expressions, so there is no change to the machine producing the prediction.

Use a closed interval with integer endpoints. We permit any pair in the data structure. The proposition Encloses(a,v) requires that v is at least the first endpoint and at most the second. This convention puts the responsibility for meaningful input bounds on whoever supplies a witness of enclosure. A checker applying the theorem needs such a witness for the input under consideration.

## Signed weights

Multiplication by a constant has a single branch decision. Test the sign of the learned parameter w, a quantity the checker can inspect before seeing the input. In the negative branch, use the upper endpoint to form the new lower one.
-/

def netEncloses (a : Int × Int) (v : Int) :=
  a.1 ≤ v ∧ v ≤ a.2

def netStretch (w : Int) (a : Int × Int) :=
  if 0 ≤ w then (w*a.1,w*a.2) else (w*a.2,w*a.1)

/-!

**Lemma 38.1 · Transport of a bound.** If a encloses v, then the interval stretched by w encloses w times v, for every integer w.

**Proof.** In the nonnegative case multiply each input inequality by w on the left without changing its direction. In the other case w is nonpositive. Multiply the upper bound to get the new lower bound, then multiply the lower bound to get the new upper bound.
-/

theorem netStretchSafe (w : Int) (a : Int × Int) (v : Int)
    (h : netEncloses a v) :
    netEncloses (netStretch w a) (w*v) := by
  unfold netStretch
  split
  next hw =>
    exact ⟨Int.mul_le_mul_of_nonneg_left h.1 hw,
      Int.mul_le_mul_of_nonneg_left h.2 hw⟩
  next hw =>
    have k : w ≤ 0 := by omega
    exact ⟨Int.mul_le_mul_of_nonpos_left k h.2,
      Int.mul_le_mul_of_nonpos_left k h.1⟩

/-!
## An interpreter with two registers per result

A reading uses its supplied interval. A constant produces a single point. An addition combines the two lower endpoints and the two upper endpoints separately. A rectifier applies its usual scalar formula at both endpoints. In contrast to symbolic manipulation of input assignments, the registers need no record of how many times any particular sensor was read.
-/

def netHull {I : Type} (b : I → Int × Int) :
    netExpr I → Int × Int
  | .read i => b i
  | .bias z => (z,z)
  | .plus a c =>
    ((netHull b a).1 + (netHull b c).1,
      (netHull b a).2 + (netHull b c).2)
  | .scale w a => netStretch w (netHull b a)
  | .gate a =>
    (netRect (netHull b a).1, netRect (netHull b a).2)

/-!

**Theorem 38.2 · Sound interval evaluation.** Assume every input value x(i) lies in its interval b(i). For any expression a, the interval returned by the interpreter on b encloses the scalar evaluation of a at x.

**Proof.** Induct on the expression. At a reading use the assumption, at a constant reflexivity of both inequalities. For addition add the lower inequalities from the two induction hypotheses and then the upper inequalities. For scaling apply the transport lemma to the child. For the gate use monotonicity of the rectifier twice on the child's enclosure, once for each endpoint.
-/

theorem netIntervals {I : Type} (b : I → Int × Int)
    (x : I → Int) (h : ∀ i, netEncloses (b i) (x i))
    (a : netExpr I) : netEncloses (netHull b a) (netEval x a) := by
  induction a with
  | read i => exact h i
  | bias z => exact ⟨Int.le_refl z, Int.le_refl z⟩
  | plus a c p q =>
    exact ⟨Int.add_le_add p.1 q.1,Int.add_le_add p.2 q.2⟩
  | scale w a p => exact netStretchSafe w _ _ p
  | gate a p =>
    exact ⟨(netGateBound _ _).1 p.1,(netGateBound _ _).1 p.2⟩

/-!
## Diagnostics for a proposed certificate

Two small circuits test different limitations. The first asks if a checker can prove a gate to be inactive on the whole input set. The second asks if the checker can exploit two appearances of one variable. Record both the predicted interval and the scalar behavior in each case.

**Exercise 38.3 · Remove a unit.** Suppose the interval returned for a child encloses its actual evaluation and has nonpositive upper endpoint. Prove that the parent gate returns the interval with both endpoints zero and evaluates to zero.

**Solution.** The lower endpoint and the actual evaluation are each at most the upper endpoint. All three numbers are therefore nonpositive, and maximization with zero at each of them returns zero. This includes the boundary where the upper endpoint is exactly zero.
-/

theorem netDark {I : Type} (b : I → Int × Int) (x : I → Int)
    (a : netExpr I) (p : netEncloses (netHull b a) (netEval x a))
    (h : (netHull b a).2 ≤ 0) :
    netHull b (.gate a) = (0,0) ∧ netEval x (.gate a) = 0 := by
  unfold netEncloses at p
  simp only [netHull,netEval,netRect,Prod.mk.injEq]
  omega

/-!

**Exercise 38.4 · A repeated reading.** Subtract a single reading from itself. With input endpoints zero and one, compute the returned interval and the actual output at every integer x.

**Solution.** Scaling by minus one sends the endpoints to minus one and zero in increasing order. Their sums with zero and one give minus one and one. The actual subtraction cancels for every x, even if x lies outside the proposed input interval.
-/

theorem netWide (x : Int) :
    let a : netExpr Unit := netSub (.read ()) (.read ())
    netHull (fun _ => (0,1)) a = (-1,1) ∧
      netEval (fun _ => x) a = 0 := by
  dsimp only
  constructor
  · decide
  · rw [netEvalSub,Int.sub_self]

/-!
# 39. Pooling over a bag of tokens

Turn from the effect of changing the value of an input to the effect of changing its position. A laboratory receives a bag of observations from a batch of sensors. Each observation, or token, can include a sensor identifier and a reading. Within a batch no timestamp is trustworthy. A natural requirement for a batch score is that permuting the order of transmission must leave the score unchanged. Repeating an observation is a separate question. An observation may have been genuinely repeated or a packet may have been retransmitted.

Use a list as the transmitted object. Two lists represent the same bag when there is a permutation between them. Use the relation generated by reflexivity on the empty list, adding a common first token, exchanging two adjacent initial tokens and chaining permutations. Multiplicities are part of the input convention. A model that should ignore multiplicity needs its own specification.

## A shared feature map

Choose one natural valued feature f of a token. For instance, take a detector returning a nonnegative count of a phenomenon in an observation. The word shared means that the same function is applied at every position. Define Pool(f,xs) recursively as zero on the empty list and otherwise the first feature value plus the pool on the remaining tokens. All the sums in the rest of this part will use this operation. The type of tokens can itself be structured.
-/

def netPool {T : Type} (f : T → Nat) : List T → Nat
  | [] => 0
  | t :: ts => f t + netPool f ts

/-!

**Lemma 39.1 · Merging batches.** For every feature f the pool of the concatenation of lists xs and ys is the sum of their individual pools.

**Proof.** Induct on xs. With no first batch the left side is the pool on ys and the right side adds zero to it. For a first token t, remove its contribution, apply the induction hypothesis to the remaining concatenation and regroup the two terms belonging to xs.
-/

theorem netMerge {T : Type} (f : T → Nat) (xs ys : List T) :
    netPool f (xs ++ ys) = netPool f xs + netPool f ys := by
  induction xs with
  | nil => simp [netPool]
  | cons t ts ih => simp [netPool,ih,Nat.add_assoc]

/-!
With a merge rule available, the design question is how much freedom a collector has to rearrange the inputs. A permutation is a convenient witness because its constructors specify the local consistency checks required of a layer. We can see precisely where arithmetic enters those checks.

**Theorem 39.2 · Transmission order.** Let xs and ys be related by a permutation. Every shared feature has equal pools on xs and ys.

**Proof.** Induct on the permutation. The two empty pools coincide. Prefixing the same token adds the same feature to both sides of the induction equality. A swap changes the order of the two initial summands and preserves their sum with the tail by commutativity and associativity. A chain of permutations gives a chain of equalities by the induction hypotheses.
-/

theorem netOrder {T : Type} (f : T → Nat) {xs ys : List T}
    (p : xs.Perm ys) : netPool f xs = netPool f ys := by
  induction p with
  | nil => rfl
  | cons t _ ih => simp only [netPool,ih]
  | swap t u ts =>
    simp only [netPool]
    omega
  | trans _ _ ih jh => exact ih.trans jh

/-!
## Algebra at the readout

In a feature bank the practitioner may want to change the linear readout after observing the batch. Which operations on features can be delayed until after the pool? In the next two exercises keep the features completely arbitrary. In particular, a feature could already involve a nonlinear function of a token. A coefficient that depends on the current token would require a different statement.

**Exercise 39.3 · Joining channels.** For features f and g, show that pooling their pointwise sum on any list gives the sum of their separate pools on that list.

**Solution.** Both sides start at zero on the empty input. After prefixing t, the new contributions are f(t) and g(t). Replace the pool of the summed feature on the shorter list by the induction expression, then collect the terms involving f and those involving g separately.
-/

theorem netPoolAdd {T : Type} (f g : T → Nat) (xs : List T) :
    netPool (fun t => f t + g t) xs =
      netPool f xs + netPool g xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [netPool,ih]
    omega

/-!

**Exercise 39.4 · Moving a gain.** Fix a natural gain a for the entire batch. Show that pooling t ↦ a f(t) equals a times the pool of f.

**Solution.** On the empty list multiplication by a preserves zero. In the induction step the pool starts with a times the first feature and continues with a times the tail pool by induction. Distributivity of multiplication over addition combines these contributions. No division by the gain is needed, so zero gain is included.
-/

theorem netGain {T : Type} (a : Nat) (f : T → Nat)
    (xs : List T) :
    netPool (fun t => a * f t) xs = a * netPool f xs := by
  induction xs with
  | nil => simp [netPool]
  | cons t ts ih => simp only [netPool,ih,Nat.mul_add]

/-!
# 40. When is a pooled representation complete?

An invariant measurement can still discard the very phenomenon we want to predict. A batch of moderate readings and a batch containing an outlier could have the same total. To reason about expressiveness, ask a stronger question. Given a representation, can a downstream function of that representation realize every target that respects permutations?

**Figure 40 · An indicator representation.** Two different lists produce the same multiplicities. The histogram forgets the ordering of the four inputs.

Work first with exact token identity, including every field the model is allowed to use. Assume equality of tokens can be decided. For each possible token a, define a feature that returns one precisely on a and zero elsewhere. The pooled representation is the function sending a to the pool of its feature. Call it the histogram. Its domain is the token alphabet. There is no requirement here that the alphabet be small or even finite. For a large alphabet we should distinguish an abstract representation from an array that one intends to store.
-/

def netHist {T : Type} [DecidableEq T] (xs : List T) (a : T) :=
  netPool (fun t => if t = a then 1 else 0) xs

/-!
## Reading one histogram coordinate

There are two notions of multiplicity at hand. One is architectural, a pooled coordinate computed by a bank of indicators. The other is the usual count of occurrences in a list. Connecting these notions lets us use the count characterization of list permutations.

**Lemma 40.1 · Occurrence counts.** For each token a and list xs, the histogram coordinate at a equals the list count of a in xs.

**Proof.** Induct on the list. Both values are zero initially. At a new first token t, the histogram adds the indicator of t equal to a on the left and the list count adds the same indicator on the right. Equality of their tail values and commutativity of addition give equality after insertion.
-/

theorem netCount {T : Type} [DecidableEq T] (xs : List T)
    (a : T) : netHist xs a = xs.count a := by
  unfold netHist
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [netPool,ih,List.count_cons,beq_iff_eq]
    exact Nat.add_comm _ _

/-!

**Theorem 40.2 · A complete invariant.** Two lists are permutations of each other if and only if their histogram functions are equal.

**Proof.** Use the list permutation criterion from the standard library, which equates permutation with equality of all occurrence counts. From a permutation get equality of counts at an arbitrary coordinate and use the preceding lemma and function extensionality. Conversely, evaluate equality of histograms at each coordinate and use the lemma in reverse to supply the permutation criterion.
-/

theorem netComplete {T : Type} [DecidableEq T] (xs ys : List T) :
    xs.Perm ys ↔ netHist xs = netHist ys := by
  rw [List.perm_iff_count]
  constructor
  · intro h
    funext a
    rw [netCount,netCount,h a]
  · intro h a
    rw [← netCount,← netCount,h]

/-!
Read the Deep Sets paper by Zaheer and collaborators with the distinction between alphabet and batch in mind. Try writing down the actual domain and codomain of each pooled map before comparing representation results. In a model required to return exactly d numbers, with d chosen before seeing the alphabet, where would a dimension limit enter the histogram argument?

## A representation theorem and its cost

A feature designer can now pose a precise inverse problem. Suppose the target has already been specified as a function of lists. Find a map from pooled features to target values that works without access to the original list. The next construction uses classical choice. It makes no demand that the final map itself belong to a prescribed family of small networks. The distinction is essential for reading this as a representation theorem.

**Exercise 40.3 · Factor an invariant predictor.** Given any predictor F from lists to a type R with F(xs) equal to F(ys) whenever the lists are permutations, construct a function G on all histograms of type T → Nat such that G applied to the histogram of xs equals F(xs) for every xs.

**Solution.** For a function h that is realized by some list choose one such list and apply F. For every other h use F on the empty list. On the histogram of xs the first branch is available. Its representative has exactly that histogram and is therefore a permutation of xs by completeness. Invariance of F proves the required value independently of which representative was chosen.
-/

theorem netFactor {T R : Type} [DecidableEq T] (F : List T → R)
    (p : ∀ xs ys, xs.Perm ys → F xs = F ys) :
    ∃ G : (T → Nat) → R, ∀ xs, G (netHist xs) = F xs := by
  classical
  refine ⟨fun h =>
    if e : ∃ ts, netHist ts = h then F e.choose else F [], ?_⟩
  intro xs
  have e : ∃ ts, netHist ts = netHist xs := ⟨xs,rfl⟩
  dsimp only
  rw [dite_eq_left e]
  exact p _ _ ((netComplete _ _).mpr e.choose_spec)

/-!
The theorem invites experiments with smaller representations. A common first proposal for natural tokens is to use the number of tokens together with their total. Keep both coordinates when testing this proposal. A collision that changes length would only challenge one of them.

**Exercise 40.4 · A missing outlier.** Compare the two lists with entries zero and two, and one and one. Prove that their lengths and identity feature pools coincide but their histograms differ.

**Solution.** Evaluation gives length two and sum two on both. At token two, the first histogram has value one and the second has value zero. Equality of functions would imply equality of these two values.
-/

theorem netCollision :
    [0,2].length = [1,1].length ∧
    netPool id [0,2] = netPool id [1,1] ∧
    netHist [0,2] ≠ netHist [1,1] := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have p := congrFun h 2
  exact (by decide : netHist [0,2] 2 ≠ netHist [1,1] 2) p

/-!
# 41. Equivariance with token identities

Suppose every sensor in a batch should receive its own decision. The questions might be whether to inspect it again or which reading to send to a downstream module. A batch score cannot express the requested correspondence on its own. We want the decisions to travel with the sensors under reordering.

Let g take a distinguished token and the whole list as arguments. It returns one decision. Call g stable in its context when fixing the distinguished token and permuting the list leaves that decision unchanged. The fixed token need not be in the list. Think of it as a query, with the option of using an observed token as its own query. Define Lift(g,xs) by mapping t ↦ g(t,xs) over xs. This is the self interaction version. For a detailed audit we may pair each output with its original token before returning it.

## A layer and its audit trail

For a permutation of the input we will compare lists of pairs and also lists of outputs alone. Equality up to permutation of paired lists is our certificate of token correspondence. Use tokens with distinct identifiers when an application needs to distinguish two sensors reporting identical measurements.
-/

def netContext {T U : Type} (g : T → List T → U) :=
  ∀ t xs ys, xs.Perm ys → g t xs = g t ys

def netLift {T U : Type} (g : T → List T → U) (xs : List T) :=
  xs.map (fun t => g t xs)

def netTag {T U : Type} (g : T → List T → U) (xs : List T) :=
  xs.map (fun t => (t,g t xs))

/-!

**Lemma 41.1 · The output list.** For a function g stable in its context, lifting g on two permuted inputs gives two permuted lists of outputs.

**Proof.** By context stability the functions of the distinguished token obtained from the two lists are equal pointwise. Use extensionality to replace one function by the other. Mapping the same function along the given permutation now produces the required output permutation.
-/

theorem netLiftPerm {T U : Type} (g : T → List T → U)
    (h : netContext g) {xs ys : List T} (p : xs.Perm ys) :
    (netLift g xs).Perm (netLift g ys) := by
  have e : (fun t => g t xs) = (fun t => g t ys) :=
    funext (fun t => h t xs ys p)
  unfold netLift
  rw [e]
  exact p.map _

/-!
Permuting the outputs by themselves is a weak diagnostic. We might inadvertently send a high priority signal to a different sensor in the same batch. To test the actual correspondence, include the source token in the record, retaining any serial number that it carries.

**Theorem 41.2 · The same decisions at the same tokens.** For any context stable g, permuting the input list gives a permutation of the list of token and decision pairs.

**Proof.** For each fixed token the pair containing it and its context dependent decision is unchanged when the context is permuted, by stability of the second component. The paired rule is itself stable. Lift it with the previous lemma, obtaining the two lists in the statement.
-/

theorem netPaired {T U : Type} (g : T → List T → U)
    (h : netContext g) {xs ys : List T} (p : xs.Perm ys) :
    (netTag g xs).Perm (netTag g ys) := by
  apply netLiftPerm (fun t ts => (t,g t ts)) _ p
  intro t as bs q
  dsimp only
  rw [h t as bs q]

/-!
## Building blocks for a deeper model

One design uses a shared batch statistic together with a token specific local measurement. Another design lets each token choose which statistic to compute. The latter is useful for similarity queries. Write k(t,u) for a natural score that token t assigns to source u. Let r be an arbitrary rule using both the query and the resulting sum. There is no symmetry assumption on k in its two arguments.

**Exercise 41.3 · A query dependent pool.** Prove that t,xs ↦ r(t,Pool(k(t,·),xs)) is stable in its context for every such k and r.

**Solution.** At a fixed query the feature k(t,·) is shared across all source positions. Its pool agrees on permuted inputs by the transmission order theorem. Applying the fixed readout r(t,·) gives equal decisions.
-/

theorem netQueryPool {T U : Type} (k : T → T → Nat)
    (r : T → Nat → U) :
    netContext (fun t xs => r t (netPool (k t) xs)) := by
  intro t xs ys p
  dsimp only
  rw [netOrder (k t) p]

/-!
For two layers g and f, a distinguished token should enter the second layer carrying its first layer response. The other argument of the second layer is the complete list of first layer responses. This prescription also specifies what to do with a query supplied separately from the list.

**Exercise 41.4 · Composition with a moving query.** If g takes tokens of type T to responses of type U and f takes tokens of type U to responses of type V, both stable in context, prove stability of t,xs ↦ f(g(t,xs),Lift(g,xs)).

**Solution.** Stability of g gives equality of the two distinguished responses. Its lift takes the permuted input lists to permuted response lists. With the now common distinguished response as query, stability of f identifies the final results.
-/

theorem netCascade {T U V : Type} (g : T → List T → U)
    (f : U → List U → V) (h : netContext g) (k : netContext f) :
    netContext (fun t xs => f (g t xs) (netLift g xs)) := by
  intro t xs ys p
  dsimp only
  rw [h t xs ys p]
  exact k _ _ _ (netLiftPerm g h p)

/-!
# 42. Exact attention with an explicit mass

An inspection system retrieves measurements relevant to a query. A source token t has a nonnegative value v(t) and receives a nonnegative weight K(q,t) from query q. The designer wants a normalized average, but some queries may find no eligible sources. If an implementation reports zero for such a query, how will a downstream classifier tell absence of evidence from unanimous evidence for zero?

**Figure 42 · Two sums per query.** One sum uses weighted values and the other sums the weights. Storing both postpones normalization.

Our model returns two natural numbers. The numerator N pools weight times value. The mass M pools the weights alone. For M positive, the pair represents the rational N divided by M. For M zero it represents no normalized answer. No rounding or simplification of fractions enters the layer. To bound a represented value between natural endpoints l and u we ask for the two cross multiplied inequalities M l ≤ N and N ≤ M u and check positive mass separately.

## What counts as a match?

The query and source types can differ. The word kernel here refers to the weight function K. There is no requirement that it be a symmetric positive semidefinite kernel or an exponential of a score. This is a model of normalized attention over discrete weights. Treat an approximation of another attention law by such weights as an additional mathematical problem.
-/

def netAtt {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) :=
  (netPool (fun t => K q t * v t) xs, netPool (K q) xs)

/-!

**Lemma 42.1 · Positive mass.** For any feature w on a source list xs, its pool is positive if and only if some member of xs has positive w.

**Proof.** On the empty list both assertions are false. At a first token t the pool is a sum of naturals. It is positive exactly when the first term or the remaining sum is positive. By induction the second possibility is the existence of a witness in the tail. The two possibilities together are exactly existence of a witness in the enlarged list.
-/

theorem netSupport {T : Type} (w : T → Nat) (xs : List T) :
    0 < netPool w xs ↔ ∃ t ∈ xs, 0 < w t := by
  induction xs with
  | nil => simp [netPool]
  | cons t ts ih =>
    rw [netPool,Nat.add_pos_iff_pos_or_pos,ih]
    simp [List.mem_cons,or_and_right,exists_or]

/-!
## Bounds that ignore irrelevant tokens

For a masked query it can be wasteful to use the extrema of the entire database as the ends of a range bound. The theorem below permits arbitrary values at tokens masked out by a zero weight. We ask for the inequalities even when the mass vanishes. This makes the induction work without a special convention for the empty tail.

**Theorem 42.2 · A range certificate.** Fix a query q and list xs. Assume l ≤ v(t) ≤ u for each t in xs with positive weight at q. Then M l ≤ N ≤ M u for the returned pair (N,M).

**Proof.** The empty pair is zero in both coordinates and hence satisfies both inequalities. Separate a first token t and apply induction to the tail, restricting the given hypothesis to it. If the first weight is zero, the new token changes neither sum. Otherwise multiply the two bounds on v(t) by its weight. Add these inequalities to the corresponding tail inequalities. Distributivity identifies the resulting endpoints with the new mass times l and u.
-/

theorem netRange {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (l u : Nat)
    (h : ∀ t ∈ xs, 0 < K q t → l ≤ v t ∧ v t ≤ u) :
    (netAtt K v q xs).2 * l ≤ (netAtt K v q xs).1 ∧
    (netAtt K v q xs).1 ≤ (netAtt K v q xs).2 * u := by
  unfold netAtt
  induction xs with
  | nil => simp [netPool]
  | cons t ts ih =>
    have e := ih (fun s p => h s (List.mem_cons_of_mem t p))
    simp only [netPool,Nat.add_mul]
    by_cases hw : 0 < K q t
    · have a := h t (by simp) hw
      exact ⟨Nat.add_le_add (Nat.mul_le_mul_left _ a.1) e.1,
        Nat.add_le_add (Nat.mul_le_mul_left _ a.2) e.2⟩
    · have h0 : K q t = 0 := by omega
      simpa [h0] using e

/-!
## Two boundary contracts

For auditing it helps to specify the numerator even in the exceptional branch. A malformed pair with positive numerator and zero mass should not be confused with an empty retrieval. The second exercise tests a different property, exact reproduction when all relevant sensors agree, even with arbitrary multiplicities.

**Exercise 42.3 · An empty retrieval.** Prove that if the returned mass is zero then the numerator is zero.

**Solution.** A positive weight on a member would give positive mass by the support lemma. Thus every positive weight premise on a member is impossible. Apply the range certificate with both endpoints zero, discharging that premise by contradiction. Its upper inequality forces the natural numerator to be zero.
-/

theorem netNoMass {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (h : (netAtt K v q xs).2 = 0) :
    (netAtt K v q xs).1 = 0 := by
  change netPool (K q) xs = 0 at h
  have e := netRange K v q xs 0 0 (by
    intro t ht hw
    have a := (netSupport (K q) xs).mpr ⟨t,ht,hw⟩
    omega)
  simpa using e.2

/-!

**Exercise 42.4 · Agreement on the support.** Suppose every member of xs with positive weight has value c. Show N = M c without imposing any requirement on the remaining values.

**Solution.** Put both endpoints equal to c in the range certificate. The support condition supplies both weak inequalities there by equality. Antisymmetry gives the numerator formula, also in the case of an empty support.
-/

theorem netAgreement {Q T : Type} (K : Q → T → Nat)
    (v : T → Nat) (q : Q) (xs : List T) (c : Nat)
    (h : ∀ t ∈ xs, 0 < K q t → v t = c) :
    (netAtt K v q xs).1 = (netAtt K v q xs).2 * c := by
  have a := netRange K v q xs c c (by
    intro t ht hp
    rw [h t ht hp]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩)
  exact Nat.le_antisymm a.2 a.1

/-!
# 43. Reindexing, replication and attention

One filter groups reports by device before scoring them. A second system receives two copies of the complete batch because an acknowledgement failed. A third system inserts a second copy of just the first record. Which transformations should leave an attention model unchanged? The answer depends on whether the model exposes the mass and on whether the copies form a uniform replication.

Start with reindexing. We consider self attention, where the tokens of the list are used as queries into that same list. Keys and values are supplied by functions of the tokens. This excludes an implicit position counter changing as a side effect of the collector's reordering. If a timestamp is intentionally included inside a token, a permutation moves that timestamp with its token.

For context, compare the attention architecture in the paper by Vaswani and collaborators. When tracing a reordering through a concrete architecture, inspect how position information enters, how the eligible keys are selected and whether the query changes along with its token. The theorem here specifies its input as the list at the interface to a single weight rule and value rule.

## Auditing an entire self attention layer

In this setting each output is a pair containing a numerator and a mass. Our audit keeps the source query as well. Even a query that finds no positive mass has a record. The comparison is therefore stronger than testing the multiset of rational values for successful queries alone.

**Theorem 43.1 · Equivariance of self attention.** Fix any natural weight rule K on two tokens and value rule v. If two lists are permutations, their lists of pairs of query token and exact attention response are permutations.

**Proof.** At a fixed query t the numerator is a pool of the shared feature u ↦ K(t,u)v(u). Its value is unchanged by a permutation by the order theorem. The same reasoning applies to the mass with feature u ↦ K(t,u). This gives context stability of the whole pair. Use the paired equivariance theorem to transport the queries along with the responses.
-/

theorem netAttEquiv {T : Type} (K : T → T → Nat)
    (v : T → Nat) {xs ys : List T} (p : xs.Perm ys) :
    (netTag (netAtt K v) xs).Perm (netTag (netAtt K v) ys) := by
  apply netPaired _ _ p
  intro t as bs h
  unfold netAtt
  rw [netOrder (fun u => K t u * v u) h,netOrder (K t) h]

/-!
## Which equality of retrievals?

Duplicating reports is a change to the bag itself. Define copies recursively by adding the entire batch at each step, starting with an empty list. For the next results fix a query independently of this repetition. In particular, it is possible to query a database with zero copies.

Use two equality tests. Ordinary equality of pairs compares both totals. Agreement as normalized values will mean positivity of both masses together with the cross product identity. We use the latter test only to compare successful retrievals. It is deliberately false when either retrieval has no match.
-/

def netCopies {T : Type} (xs : List T) : Nat → List T
  | 0 => []
  | k+1 => xs ++ netCopies xs k

def netSame (a b : Nat × Nat) :=
  0 < a.2 ∧ 0 < b.2 ∧ a.1 * b.2 = b.1 * a.2

/-!

**Lemma 43.2 · Replicated totals.** For any query and any natural k, attention on k copies of xs returns the pair obtained by multiplying each of the two original totals by k.

**Proof.** At zero copies the two features are pooled over an empty list and both totals are zero. The next copy contributes its own numerator and mass by the merge rule applied to each feature. By induction the other summands are k times the original totals. Commutativity of addition and the successor multiplication rule give the formula at k plus one.
-/

theorem netTotals {Q T : Type} (K : Q → T → Nat) (v : T → Nat)
    (q : Q) (xs : List T) (k : Nat) :
    netAtt K v q (netCopies xs k) =
      (k * (netAtt K v q xs).1,k * (netAtt K v q xs).2) := by
  unfold netAtt
  induction k with
  | zero => simp [netCopies,netPool]
  | succ k ih =>
    simp only [Prod.mk.injEq] at ih
    simp only [netCopies,netMerge,ih.1,ih.2,Nat.succ_mul]
    rw [Nat.add_comm _ (k * _), Nat.add_comm _ (k * _)]

/-!
For a normalized layer, a reliability estimate using the mass and an estimate using the represented fraction are different readouts. Keep both coordinates until the intended readout is known. In the exercise, the response being compared is the value for a fixed query. No equality of the number of returned records in the two self attention lists is required.

**Exercise 43.3 · Value under uniform replication.** Given positive original mass and a positive number of copies, prove that the original and replicated responses agree as normalized values.

**Solution.** Substitute the formulas for the totals. The new mass is the product of two positive numbers. The cross products are N times kM and kN times M. Commutativity and associativity identify them without constructing a quotient.
-/

theorem netUniform {Q T : Type} (K : Q → T → Nat)
    (v : T → Nat) (q : Q) (xs : List T) (k : Nat)
    (h : 0 < (netAtt K v q xs).2) (p : 0 < k) :
    netSame (netAtt K v q xs) (netAtt K v q (netCopies xs k)) := by
  rw [netTotals]
  refine ⟨h,Nat.mul_pos p h,?_⟩
  dsimp only
  ac_rfl

/-!
## When evidence is selectively repeated

The replication calculation used a common multiplier for every observation. Test the boundary of that argument with a database of just two values, assigning equal weight to all entries. The data type of queries can now be the one element type because there is no query dependence in the rule.
-/

def netUniformRead (xs : List Nat) :=
  netAtt (fun (_ : Unit) (_ : Nat) => 1) id () xs

/-!

**Exercise 43.4 · Duplicate only the high reading.** Compute the exact equal weight responses on the lists with entries zero and six, and zero, six and six. Show that their normalized values disagree.

**Solution.** The first pair is six over two and the second twelve over three. Their cross products are eighteen and twenty four. The masses are positive but the cross product equality fails.
-/

theorem netSelective :
    netUniformRead [0,6] = (6,2) ∧
    netUniformRead [0,6,6] = (12,3) ∧
    ¬ netSame (netUniformRead [0,6]) (netUniformRead [0,6,6]) := by
  refine ⟨rfl,rfl,?_⟩
  unfold netSame
  decide

/-!
# 44. Factoring a kernel through a feature bank

The attention rule as written accepts a query and then inspects the database. In a retrieval service many queries may arrive after one batch. Could an earlier pass over the tokens leave enough information to answer them all? For this purpose we specify how the pair score is made. A factorization of K supplies a concrete candidate for the information to retain.

Let fs be a list of feature indices. Write φ(q,i) for the query feature and ψ(t,i) for the source feature. Both take natural values. Define the score K(q,t) as the sum over fs of φ(q,i)ψ(t,i). Indices may repeat, with each appearance counted. This definition specifies an exact kernel model. Its adequacy as a proxy for a different trained model is outside the identity we are going to prove.

## Interchanging the two axes

Visualize the computation as a rectangle with one axis indexed by source occurrences and one by feature occurrences. In each cell place a contribution to one of the two totals. A loop over sources can use feature sums within each source. A loop over features can use source sums within each feature. To justify the exchange include an empty axis in the analysis.

**Exercise 44.1 · Empty contributions.** Prove that the pool of the constant zero feature on any list is zero.

**Solution.** The empty pool is zero by definition. Prefixing an item adds zero to the tail pool, which is zero by induction.
-/

theorem netZero {T : Type} (xs : List T) :
    netPool (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simp only [netPool,ih,Nat.zero_add]

/-!

**Lemma 44.2 · Finite interchange.** Given a natural entry f(t,i) for each token and index, summing first over fs and then over xs gives the same result as summing first over xs and then over fs.

**Proof.** Induct on the source list. At the empty list, summing by features gives a pool of zeros, covered by the exercise. At a new first token split its contribution from the pool within each feature. The rule for pooling a pointwise sum separates the entire first row from the remaining rectangle. Use the induction hypothesis for that rectangle. The resulting expression is the first row plus the tail sum in source order.
-/

theorem netExchange {T I : Type} (f : T → I → Nat)
    (xs : List T) (fs : List I) :
    netPool (fun t => netPool (f t) fs) xs =
    netPool (fun i => netPool (fun t => f t i) xs) fs := by
  induction xs with
  | nil => exact (netZero fs).symm
  | cons t ts ih =>
    simp only [netPool,ih]
    exact (netPoolAdd (f t)
      (fun i => netPool (fun s => f s i) ts) fs).symm

/-!
A source value occurs on the right of its weight. Before exchanging the order of summation for the numerator we need to distribute that right factor across the feature sum belonging to the same source.

**Exercise 44.3 · Right multiplication.** For every natural a, pool of f times a equals the pool with each individual f(t) multiplied by a on the right.

**Solution.** On the empty list use the zero product rule. On a nonempty list distribute multiplication over the initial term and the remaining pool and then apply the induction hypothesis to that pool.
-/

theorem netRight {T : Type} (f : T → Nat) (xs : List T)
    (a : Nat) :
    netPool f xs * a = netPool (fun t => f t * a) xs := by
  induction xs with
  | nil => exact Nat.zero_mul a
  | cons t ts ih => simp only [netPool,Nat.add_mul,ih]

/-!
## The stored moments

The state at i holds the sum of ψ(t,i)v(t) and the sum of ψ(t,i) over the database. The readout weights each state by φ(q,i) and sums along fs, separately for the two components. Our mathematical state is a function on indices. Only its values at requested indices are used in the definition of the readout. This distinction matters for an infinite ambient index type.
-/

def netKernel {Q T I : Type} (φ : Q → I → Nat)
    (ψ : T → I → Nat) (fs : List I) (q : Q) (t : T) :=
  netPool (fun i => φ q i * ψ t i) fs

def netStats {T I : Type} (ψ : T → I → Nat) (v : T → Nat)
    (xs : List T) (i : I) :=
  (netPool (fun t => ψ t i * v t) xs,
   netPool (fun t => ψ t i) xs)

def netRead {Q I : Type} (φ : Q → I → Nat) (fs : List I)
    (q : Q) (S : I → Nat × Nat) :=
  (netPool (fun i => φ q i * (S i).1) fs,
   netPool (fun i => φ q i * (S i).2) fs)

/-!

**Theorem 44.4 · Exact linear attention.** For every query, feature list, source list, pair of feature maps and value map, attention using the factored kernel equals the readout from the stored moments in both coordinates.

**Proof.** Expand the numerator. For each source t distribute v(t) over the kernel sum by right multiplication. Regroup each product as φ(q,i) times ψ(t,i)v(t). Exchange the sums and move the gain φ(q,i) outside each inner source sum. This is the numerator readout. In the mass computation the inner entry is just φ(q,i)ψ(t,i). Exchange sums and move the same gain outside, giving the mass readout. No positivity requirement is needed for either equality.
-/

theorem netLinear {Q T I : Type} (φ : Q → I → Nat)
    (ψ : T → I → Nat) (v : T → Nat) (fs : List I) (q : Q)
    (xs : List T) :
    netAtt (netKernel φ ψ fs) v q xs =
      netRead φ fs q (netStats ψ v xs) := by
  unfold netAtt netKernel netRead netStats
  simp only [Prod.mk.injEq,netRight,Nat.mul_assoc]
  constructor
  · rw [netExchange (fun t i => φ q i * (ψ t i * v t))]
    simp only [netGain]
  · rw [netExchange (fun t i => φ q i * ψ t i)]
    simp only [netGain]

/-!
# 45. Causal attention from streaming moments

The same laboratory now trusts the arrival order. A decision must be emitted when each report arrives. It may use the current report and all previous ones. It must remain valid even if a later report would have changed the answer to a query against the full batch. This is the inclusive causal convention. In another application the query could ask for a prediction before incorporating its own measurement. The point at which we update the state is part of the problem statement.

**Figure 45 · A running state.** Fold each new token into the stored moments before evaluating its query. Later tokens cannot affect this output.

We will implement a procedure that emits responses in order from a running state. A second description of the desired response is available at much higher conceptual cost. For the arrival t following a list xs, construct the whole prefix consisting of xs followed by t and run a fresh attention query at t on this prefix. Our goal is a theorem for every split of every input into a prefix, a distinguished arrival and an arbitrary future. We want agreement of the two exact totals, even where the mass is zero.

A useful companion to this chapter is the paper by Katharopoulos, Vyas, Pappas and Fleuret on linear attention. While reading, identify the quantities that must be available before a new query arrives and those that depend on the query. For our integer model, a further implementation question concerns the bit width of each stored quantity. What hypotheses on the stream would justify allocating a fixed number of bits per coordinate?

## The state transition

Use the factored kernel and moment state from the previous chapter. Each arrival t increments the first total at i by ψ(t,i)v(t) and the second by ψ(t,i). The starting state for a fresh stream is the moment state of the empty list. An interrupted stream can also have a history h already represented by its moments. We will allow that history in the intermediate statement.
-/

def netUpdate {T I : Type} (ψ : T → I → Nat) (v : T → Nat)
    (S : I → Nat × Nat) (t : T) (i : I) :=
  ((S i).1 + ψ t i * v t, (S i).2 + ψ t i)

/-!

**Exercise 45.1 · One arrival.** Updating the moment state of any list h with t gives exactly the moment state of h followed by the single token t, as functions on the entire index type.

**Solution.** Fix an arbitrary index. By the merge rule each moment of the extended list is the old moment plus the contribution on the singleton. Evaluating the two singleton pools gives precisely the two stated increments. Apply function extensionality over the index.
-/

theorem netArrival {T I : Type} (ψ : T → I → Nat)
    (v : T → Nat) (h : List T) (t : T) :
    netUpdate ψ v (netStats ψ v h) t =
      netStats ψ v (h ++ [t]) := by
  funext i
  simp [netUpdate,netStats,netMerge,netPool]

/-!
## A list semantics for streaming

The recursive definition below consumes one token at a time. It first updates the state, then prepends a readout at the arriving token to the responses for the remaining list with this updated state. The returned list is a mathematical record of the emissions. Treat the definition as a specification of values. For an implementation, the choices between a materialized table and a suspended function, and between retaining the output record and forwarding one item at a time, need a separate resource analysis.

The next exercise establishes that output indices can be interpreted as arrival indices. Its quantification over every starting state is useful because the state changes in the recursive call. Ask what goes wrong in a proof that insists on starting every induction hypothesis at the zero state.
-/

def netEmit {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) :
    (I → Nat × Nat) → List T → List (Nat × Nat)
  | _, [] => []
  | S, t :: ts =>
    let R := netUpdate ψ v S t
    netRead φ fs t R :: netEmit φ ψ v fs R ts

/-!

**Exercise 45.2 · No missing reports.** Prove that for all starting states and input lists the number of emitted pairs equals the length of the input list.

**Solution.** Use induction on the input list with the state generalized. An empty list yields no responses. A first arrival gives exactly one pair and the tail produces as many pairs as it has tokens by the induction hypothesis at the updated state. Taking successors gives the result.
-/

theorem netCard {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (S : I → Nat × Nat)
    (xs : List T) :
    (netEmit φ ψ v fs S xs).length = xs.length := by
  induction xs generalizing S with
  | nil => rfl
  | cons t ts ih => simp only [netEmit,List.length_cons,ih]

/-!
## Stopping and resuming

A production test for the algorithm could process two consecutive files either in one run or in two runs with a saved state. We need a mathematical reference for that saved state. A history h before either file lets us move the boundary across one element during the proof. In each concatenation, the earlier observations occupy the list on the left.

**Lemma 45.3 · Splitting a run.** Start at the moments of h. The emissions on xs followed by ys equal the emissions on xs from that same start, followed by the emissions on ys from the moments of h followed by xs.

**Proof.** Induct on xs, leaving h arbitrary. When xs is empty the saved state is the original one and the first run emits the empty list. Otherwise remove the first arrival t from xs. Both processes use the same updated state to emit the first answer. By the one arrival rule the updated state is that of the history h followed by t. Apply the induction hypothesis to this history and the remaining part of xs. Associativity of concatenation identifies the resulting history before ys with h followed by the original xs.
-/

theorem netSplit {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (h xs ys : List T) :
    netEmit φ ψ v fs (netStats ψ v h) (xs ++ ys) =
      netEmit φ ψ v fs (netStats ψ v h) xs ++
      netEmit φ ψ v fs (netStats ψ v (h ++ xs)) ys := by
  induction xs generalizing h with
  | nil => simp [netEmit]
  | cons t ts ih =>
    simp only [List.cons_append,netEmit,netArrival]
    rw [ih (h ++ [t])]
    simp only [List.append_assoc,List.singleton_append]

/-!
## Observing one output

Use zero based indexing with an optional result to account explicitly for a possible attempt to read beyond the list. The formula compares the actual emitted entry to an ordinary database query. The left side mentions future tokens. The right side is specified entirely from the earlier tokens and the arrival itself. The quantifier over the future is what makes this a test of causality.

**Theorem 45.4 · Prefix correctness.** For all token feature maps φ and ψ, value maps v, index lists fs, earlier lists xs, current tokens t and later lists ys, start at the empty moment state and emit on xs followed by t and then ys. Looking up the entry at the length of xs succeeds with exactly the attention pair at query t on xs followed by t under the factored kernel.

**Proof.** Split the run just before t. The first segment emits exactly the length of xs by the counting exercise. The requested index therefore addresses the first response of the second segment, which exists because that segment begins with t. Its starting state is the moment state of xs. The first update yields the moments of xs followed by t. Apply the exact linear attention identity to convert the readout of these moments to the direct query on this prefix.
-/

theorem netCausal {T I : Type} (φ ψ : T → I → Nat)
    (v : T → Nat) (fs : List I) (xs : List T) (t : T)
    (ys : List T) :
    (netEmit φ ψ v fs (netStats ψ v [])
      (xs ++ t :: ys))[xs.length]? =
      some (netAtt (netKernel φ ψ fs) v t (xs ++ [t])) := by
  rw [netSplit,List.getElem?_append_right (by
    rw [netCard]
    exact Nat.le_refl _)]
  rw [netCard,Nat.sub_self,List.nil_append]
  simp only [netEmit,List.getElem?_cons_zero,netArrival,netLinear]

/-!
# 46. An experiment with a hidden index

A researcher has five labeled objects and a fixed score of how strange each object looks. A colleague will hide one label. Before anything is hidden, can the researcher tell how often a proposed rule would miss the hidden label? A useful strategy is to run the rule five times and mark the failures. The difficult part is deciding what probability to assign to the marks.

Suppose two objects are visually identical. Drawing uniformly from distinct feature values gives a different experiment from drawing uniformly from positions. We retain the positions. A list of indices xs describes the available tickets. A weight w assigns a natural number to a ticket and p is a Boolean test. The mass of p adds the weights on all occurrences passing the test. Write total for the mass of the always true test.

For positive total our probability convention reads a statement about the chance of an event as a ratio of these two integers. All comparisons below use the integer numerators. This also makes it possible to specify exactly what happens to an empty group without computing a conditional probability on it.
-/

def cpMass {α : Type} (xs : List α) (w : α → Nat)
    (p : α → Bool) : Nat :=
  match xs with
  | [] => 0
  | i :: t => (if p i then w i else 0) + cpMass t w p

def cpTotal {α : Type} (xs : List α) (w : α → Nat) :=
  cpMass xs w (fun _ => true)

/-!

**Lemma 46.1 · Two ledgers.** On any list the mass of a test plus the mass of its negation equals the total.

**Proof.** Both ledgers start at zero on an empty list. When a ticket is added at the front, exactly one ledger receives its weight. Apply the induction equality to the remaining entries. No positivity assumption on the ticket is used.
-/

theorem cpPartition {α : Type} (xs : List α) (w : α → Nat)
    (p : α → Bool) :
    cpMass xs w p + cpMass xs w (fun i => !(p i)) =
      cpTotal xs w := by
  unfold cpTotal
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : p i <;> simp only [cpMass,h,Bool.not_true,
      Bool.not_false,ite_true,Bool.false_eq_true,ite_false] <;>
      omega

/-!

**Lemma 46.2 · Inclusion on the observed support.** Suppose that each occurrence passing p also passes q. Its mass under p contributes to an event of at least as much mass under q.

**Proof.** Induct on the list, restricting the hypothesis to the tail. At the head, a false value of p gives a contribution of zero. A true value forces q to be true and both contributions equal the weight. Add the head and tail inequalities.
-/

theorem cpMono {α : Type} (xs : List α) (w : α → Nat)
    (p q : α → Bool)
    (h : ∀ i ∈ xs, p i = true → q i = true) :
    cpMass xs w p ≤ cpMass xs w q := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    simp only [List.mem_cons] at h
    apply Nat.add_le_add _ (ih fun j hj => h j (.inr hj))
    by_cases hp : p i = true
    · simp [hp,h i (.inl rfl) hp]
    · simp [hp]

/-!
## How to represent an impossible event

Sometimes an upper bound is established by finding an extremal ticket among all the failures. Before beginning that search one should specify what to do if there is no such ticket. The following small exercise provides that branch of the proof. The converse would need a condition on the weights.

**Exercise 46.3 · No marks.** Prove that a test which is false on every listed index has mass zero.

**Solution.** Strip off the first ticket. Its contribution is zero by the hypothesis at the head. The same hypothesis applies to every member of the tail by list inclusion. Continue down to the empty list.
-/

theorem cpNone {α : Type} (xs : List α) (w : α → Nat)
    (p : α → Bool) (h : ∀ i ∈ xs, p i = false) :
    cpMass xs w p = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mem_cons] at h
    simp [cpMass,h i (.inl rfl),ih (fun j hj => h j (.inr hj))]

/-!

**Exercise 46.4 · A marked ticket of zero mass.** Take indices 0, 1, 1, 2 and let the weight of an index be its own value. Compute the total, the mass at index one and the mass at index zero. Check that zero actually occurs.

**Solution.** The four weights are zero, one, one and two. Both copies of one contribute. The ticket numbered zero is present and passes the equality test for zero, yet contributes nothing. Its presence would matter for a rule that inspected which score levels occurred.
-/

theorem cpTicket :
    let xs : List Nat := [0,1,1,2]
    cpTotal xs id = 4 ∧ cpMass xs id (· == 1) = 2 ∧
    cpMass xs id (· == 0) = 0 ∧ 0 ∈ xs := by
  decide

/-!
# 47. The weakest rejected score

Give each ticket a nonconformity score s. A larger number means that the proposed label looks stranger. For a candidate i count the mass of all tickets j with s j at least s i. Call that upper mass the rank of i. An unusually large score should give a small rank. In particular the rank of a candidate always includes all copies of a tie at its own score.

Suppose we want to reject candidates of rank at most b. Bounding the mass of each singleton rejection is inadequate. There could be many such candidates. The geometry we need is just a single ordering of the scores. Find a rejected ticket of least score. Every other rejection is in its upper tail, so that one rank can pay for the entire rejected set.
-/

def cpRank {α : Type} (xs : List α) (w s : α → Nat)
    (i : α) :=
  cpMass xs w (fun j => decide (s i ≤ s j))

def cpBad {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) (i : α) :=
  decide (cpRank xs w s i ≤ b)

/-!

**Proposition 47.1 · Reverse the order.** For arbitrary queries i and j, if s i is at most s j then the rank of j is at most the rank of i.

**Proof.** A ticket whose score reaches s j also reaches s i by transitivity. Apply the inclusion lemma to those two tests. Queries in this result need not belong to the list.
-/

theorem cpReverse {α : Type} (xs : List α) (w s : α → Nat)
    (i j : α) (h : s i ≤ s j) :
    cpRank xs w s j ≤ cpRank xs w s i := by
  apply cpMono
  intro k _ hk
  simp only [decide_eq_true_eq] at hk ⊢
  exact Nat.le_trans h hk

/-!
## An extremum with no sorting

The next result takes a general predicate. This makes the construction useful for selecting a witness after a second filter or after changing how loss is measured. The output contains both membership and a comparison against every qualifying occurrence. It does not require a way to compare two indices directly.

**Lemma 47.2 · The pivot.** On a finite list, either the test p fails everywhere or there is a member passing p whose score is at most the score of every member passing p.

**Proof.** On the empty list use the first alternative. For a new head and an empty qualifying tail, take the head exactly when it qualifies. If the tail has a witness, retain it unless the head qualifies with a smaller or equal score. Transitivity compares the new winner with all qualifying tail entries. The tie rule chooses the head.
-/

theorem cpPivot {α : Type} (xs : List α) (s : α → Nat)
    (p : α → Bool) :
    (∀ i ∈ xs, p i = false) ∨
    ∃ i ∈ xs, p i = true ∧
      ∀ j ∈ xs, p j = true → s i ≤ s j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.mem_cons]
    rcases ih with hn | ⟨i,hi,hp,hm⟩
    · cases ha : p a with
      | false =>
        left
        rintro j (rfl|hj)
        · exact ha
        · exact hn j hj
      | true =>
        right
        refine ⟨a,.inl rfl,ha,?_⟩
        rintro j (rfl|hj) hjp
        · exact Nat.le_refl _
        · simp [hn j hj] at hjp
    · right
      by_cases h : p a = true ∧ s a ≤ s i
      · refine ⟨a,.inl rfl,h.1,?_⟩
        rintro j (rfl|hj) hjp
        · exact Nat.le_refl _
        · exact Nat.le_trans h.2 (hm j hj hjp)
      · refine ⟨i,.inr hi,hp,?_⟩
        rintro j (rfl|hj) hjp
        · exact Nat.le_of_not_ge (fun e => h ⟨hjp,e⟩)
        · exact hm j hj hjp

/-!

**Exercise 47.3 · Equal scores.** Show that two queries with equal score have equal rank even if they have different weights.

**Solution.** The comparison in the first result is available in both directions. Antisymmetry gives equality. Another way to carry out the same argument in the code is to replace the score of the first query throughout its test.
-/

theorem cpTied {α : Type} (xs : List α) (w s : α → Nat)
    (i j : α) (h : s i = s j) :
    cpRank xs w s i = cpRank xs w s j := by
  exact Nat.le_antisymm (cpReverse xs w s j i (by omega))
    (cpReverse xs w s i j (by omega))

/-!

**Exercise 47.4 · The price of strictness.** With three equal scores of seven and unit weights, compare the inclusive rank at seven with the count strictly above seven. Compute how much mass would be rejected by requiring the strict count to be zero.

**Solution.** All three tickets meet the inclusive threshold. None has score above seven. The strict count is therefore zero for every ticket, so a zero budget with that convention rejects all three. The order of tied tickets has no bearing on this failure.
-/

theorem cpAllTied :
    let xs : List Nat := [7,7,7]
    let w := fun _ : Nat => 1
    let r := fun i => cpMass xs w (fun j => decide (i < j))
    cpRank xs w id 7 = 3 ∧ r 7 = 0 ∧
    cpMass xs w (fun i => r i == 0) = 3 := by
  decide

/-!
# 48. A finite conformal guarantee

A prediction procedure now faces two kinds of variability. The list of scores itself may change between experiments. Within a fixed list the identity of the hidden ticket is unknown. We first fix the entire list. The hypothesis about randomness is simply that each occurrence is selected with probability proportional to its weight. No independence of the scores appears in the deterministic statement below.

**Figure 48 · A tied upper tail.** Five unit tickets occupy three score levels. At budget three only the score nine is rejected. The tied block enters at budget four.

## Count once using the pivot

Take a list with weights w, scores s and an error budget b. Reject i when its inclusive rank is at most b. Define error mass as the total weight of the rejections. The name error is appropriate when the scores belong to the true labels and rejection means that the procedure left the true label out. We will make that link explicit when we construct prediction sets.
-/

def cpErr {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) :=
  cpMass xs w (cpBad xs w s b)

/-!

**Theorem 48.1 · Weighted upper ranks.** For every finite list, natural weights, natural scores and natural budget b, the error mass is at most b.

**Proof.** Apply the pivot lemma to the rejection test. If no ticket passes, the mass is zero. Otherwise take the least scoring rejected ticket i. Inclusion puts every rejection in the upper tail of i. Its rank bounds the entire error mass from above, and the test at i bounds that rank by b.
-/

theorem cpBound {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) : cpErr xs w s b ≤ b := by
  rcases cpPivot xs s (cpBad xs w s b) with h | ⟨i,_,hi,hm⟩
  · unfold cpErr
    rw [cpNone xs w _ h]
    exact Nat.zero_le _
  · have e : cpErr xs w s b ≤ cpRank xs w s i := by
      apply cpMono
      intro j hj hp
      exact decide_eq_true (hm j hj hp)
    exact Nat.le_trans e (of_decide_eq_true hi)

/-!
A stronger description of what the proof found will be useful later. If an occurrence reaches the pivot score, its rank is no greater than the rank at the pivot. In particular a realized rejection set can be described by one closed upper tail. This is a statement about the actual support. Whether unlisted queries also obey that description is a separate question.

**Proposition 48.2 · The realized tail.** Given a rejected query i with score at most that of every rejected occurrence, any listed j is rejected if and only if its score is at least that of i.

**Proof.** The forward direction is the minimality hypothesis. In the reverse direction use the order reversal of ranks followed by the budget inequality at i.
-/

theorem cpTail {α : Type} (xs : List α) (w s : α → Nat)
    (b : Nat) (i : α) (hi : cpBad xs w s b i = true)
    (hm : ∀ j ∈ xs, cpBad xs w s b j = true → s i ≤ s j)
    (j : α) (hj : j ∈ xs) :
    cpBad xs w s b j = true ↔ s i ≤ s j := by
  refine ⟨hm j hj,fun h => ?_⟩
  exact decide_eq_true
    (Nat.le_trans (cpReverse xs w s i j h) (of_decide_eq_true hi))

/-!
## Sharpness and slack

A researcher observing few errors may wonder if the guaranteed budget could be reduced uniformly. A good first test is to build a population containing exactly one extreme observation and to let its weight vary. Its rank can be adjusted without introducing a single additional observation.

**Exercise 48.3 · Every budget can be attained.** Put weights b and one on two Boolean indices, giving the first index score one and the second score zero. Prove that the error mass at budget b is exactly b for every natural b.

**Solution.** The high ticket counts only itself and has rank b. The low ticket counts both and has rank b+1. The first passes the rejection test and the second fails. This reasoning also applies when the first ticket has weight zero.
-/

theorem cpSharp (b : Nat) :
    cpErr [true,false] (fun a => if a then b else 1)
      (fun a => if a then 1 else 0) b = b := by
  simp [cpErr,cpMass,cpBad,cpRank]

/-!

**Exercise 48.4 · An unattained intermediate budget.** With scores 1, 4, 4, 4, 9 and unit weights find the error masses at budgets one, three and four.

**Solution.** The largest score has rank one, the three middle entries all have rank four and the bottom has rank five. Budgets one and three admit only the first rejection. At four all three middle entries join it. A report of the chosen nominal level should therefore be accompanied by the attainable masses.
-/

theorem cpJump :
    let e := cpErr [1,4,4,4,9] (fun _ => 1) id
    e 1 = 1 ∧ e 3 = 1 ∧ e 4 = 4 := by
  decide

/-!
# 49. Choosing the level before the experiment

An error allowance of one tenth has an awkward interpretation on seven tickets. Rounding to one would permit one error among seven. Rounding down to zero may make the procedure reluctant to rule out even an absurd candidate. It is useful to keep the rounding as a separate operation whose direction is forced by the desired guarantee.

For a numerator a and a positive denominator d set the budget to the quotient of a times total by d, using natural division. The usual statistical interpretation takes a no larger than d. The arithmetic bounds do not need that last restriction. We retain d on the left of each inequality to show exactly where the units enter.
-/

def cpBudget {α : Type} (xs : List α) (w : α → Nat)
    (a d : Nat) :=
  a * cpTotal xs w / d

def cpMiss {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) :=
  cpBad xs w s (cpBudget xs w a d)

/-!

**Theorem 49.1 · Cross-multiplied error guarantee.** The mass of the misses times d is at most a times the total, with d placed on the left of the product.

**Proof.** Bound the error mass by the integer budget and multiply by d. The product of the divisor with the quotient is bounded by the dividend. The formal inequality even holds for d equal to zero, although it then provides no probability comparison.
-/

theorem cpLevel {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) :
    d * cpMass xs w (cpMiss xs w s a d) ≤ a * cpTotal xs w := by
  apply Nat.le_trans
    (Nat.mul_le_mul_left d (cpBound xs w s (cpBudget xs w a d)))
  exact Nat.mul_div_le _ _

/-!

**Corollary 49.2 · The coverage ledger.** Add a times total to d times the mass of the retained tickets. The result is at least d times total.

**Proof.** Partition the total between misses and retentions. Distribute the multiplication by d over this sum. The miss term is at most a times total by the preceding theorem. Leave the retention term unchanged.
-/

theorem cpKeep {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) :
    d * cpTotal xs w ≤ a * cpTotal xs w +
      d * cpMass xs w (fun i => !(cpMiss xs w s a d i)) := by
  have h := cpLevel xs w s a d
  have e := congrArg (fun n => d*n)
    (cpPartition xs w (cpMiss xs w s a d))
  simp only [Nat.mul_add] at e
  omega

/-!
## Two ways to implement the comparison

A deployment system may have fast multiplication and slow division. The next equivalence gives a formulation that never forms the quotient. Its precondition deserves attention if a denominator is read from a request. The implementation here has arbitrary precision. A bounded machine representation would also require a bound on each product.

**Exercise 49.3 · Eliminate division.** For positive d prove that a ticket is missed exactly when d times its rank is at most a times the total.

**Solution.** Interpret the Boolean comparison as a natural inequality. Use the division characterization with positive divisor and place the multiplier on the desired side by commutativity.
-/

theorem cpScale {α : Type} (xs : List α) (w s : α → Nat)
    (a d : Nat) (hd : 0 < d) (i : α) :
    cpMiss xs w s a d i = true ↔
      d * cpRank xs w s i ≤ a * cpTotal xs w := by
  rw [cpMiss,cpBad,decide_eq_true_eq,cpBudget]
  rw [Nat.le_div_iff_mul_le hd,Nat.mul_comm (cpRank xs w s i)]

/-!

**Exercise 49.4 · The first available rejection.** Use seven distinct scores from zero through six, each with unit weight. At level one tenth check the chosen budget and the actual miss mass. Then show that using budget one would violate the requested cross-product bound.

**Solution.** Seven divided by ten gives zero. Every listed rank includes its own unit, so the first test rejects no ticket. Budget one rejects the unique highest ticket. Its mass multiplied by ten exceeds seven.
-/

theorem cpSeven :
    let xs := [0,1,2,3,4,5,6]
    let w := fun _ : Nat => 1
    cpBudget xs w 1 10 = 0 ∧ cpErr xs w id 0 = 0 ∧
    cpTotal xs w < 10 * cpErr xs w id 1 := by
  decide

/-!
# 50. Mixing finite experiments

Consider an evaluation with two stages. A data collection mechanism first supplies a batch, a trained predictor and possibly some side information. Given this state the identity of the hidden item is drawn from a known weighted list. A different state may use a different predictor, a different score scale and a different list length. Pooling scores across states would require some justification. Pooling success and error counts is more direct.

We encode the outer experiment as a list of batches, each carrying a multiplicity. A batch contributes its multiplicity times the total weight of the tickets inside it. Thus a batch with more tickets has greater influence when multiplicities are equal. If a particular distribution over batches is intended, it must be represented by these products. A state that contains no mass contributes nothing.
-/

structure CpBatch where
  tickets : List Nat
  weight : Nat → Nat
  score : Nat → Nat
  copies : Nat

def cpMix (f : CpBatch → Nat) : List CpBatch → Nat
  | [] => 0
  | b :: bs => b.copies * f b + cpMix f bs

def cpSize (b : CpBatch) := cpTotal b.tickets b.weight

def cpLoss (a d : Nat) (b : CpBatch) :=
  cpMass b.tickets b.weight
    (cpMiss b.tickets b.weight b.score a d)

/-!

**Lemma 50.1 · Pooling inequalities.** Let f and g be two natural counts per batch. If d times f is at most a times g on each listed batch, the same comparison holds for their pooled counts.

**Proof.** Induct over the outer list. Multiply the head comparison by the head multiplicity. Commute the level multipliers past the multiplicity and add the comparison for the tail. Empty lists give equality at zero.
-/

theorem cpPool (bs : List CpBatch) (f g : CpBatch → Nat)
    (a d : Nat) (h : ∀ b ∈ bs, d*f b ≤ a*g b) :
    d*cpMix f bs ≤ a*cpMix g bs := by
  induction bs with
  | nil => simp [cpMix]
  | cons b bs ih =>
    simp only [List.mem_cons] at h
    have k := Nat.mul_le_mul_left b.copies (h b (.inl rfl))
    rw [Nat.mul_left_comm, Nat.mul_left_comm b.copies a] at k
    simp only [cpMix,Nat.mul_add]
    exact Nat.add_le_add k (ih fun u hu => h u (.inr hu))

/-!

**Theorem 50.2 · Conditional rank tests aggregate.** At a common level a over d, the pooled mass of the batch-specific rank errors times d is bounded by a times the pooled ticket mass.

**Proof.** Use the pooling lemma with the error and total of each batch. The required local inequality follows by the level guarantee applied with the ticket list, weighting and score of that batch. The comparison has the same a and d in every state.
-/

theorem cpMixture (bs : List CpBatch) (a d : Nat) :
    d*cpMix (cpLoss a d) bs ≤ a*cpMix cpSize bs := by
  apply cpPool
  intro b _
  exact cpLevel b.tickets b.weight b.score a d

/-!
## What can be conditioned on?

For a fixed predictor and an unordered list of scored examples, uniform choice of a hidden position is the basic finite symmetry experiment. Conditioning instead on exactly which examples were used for calibration can leave a very different law for the remaining position. The next examples are small enough to inspect directly. In the second, the calibration value reveals the hidden item.
-/

def cpTiny (n : Nat) : CpBatch :=
  ⟨List.range n,fun _ => 1,id,1⟩

/-!

**Exercise 50.3 · A batch of two and a batch of three.** Pool these two unit batches with multiplicity one. At level one half, compute the combined mass and error.

**Solution.** The batches contribute two and three tickets. Each has one largest score and each budget is one, so there are two rejected tickets among five. The second batch contributes three fifths of the mass.
-/

theorem cpTwoBatches :
    let bs := [cpTiny 2,cpTiny 3]
    cpMix cpSize bs = 5 ∧ cpMix (cpLoss 1 2) bs = 2 := by
  decide

/-!

**Exercise 50.4 · Reveal the complement.** On scores zero and one, use a uniform hidden index and level one half. Check the pooled error mass and both possible decisions. When the observed calibration score is zero the hidden score is one.

**Solution.** The upper ranks are two and one. The smaller score is retained while the larger is missed. Thus exactly one of the two assignments fails. The assignment leaving zero visible is precisely the failing assignment.
-/

theorem cpReveal :
    let b := cpTiny 2
    let miss := cpMiss b.tickets b.weight b.score 1 2
    cpLoss 1 2 b = 1 ∧ cpSize b = 2 ∧
    miss 0 = false ∧ miss 1 = true := by
  decide

/-!
# 51. Turning a list inside out

The rank theorem was stated in terms of the complete list. At prediction time one sees only the calibration observations and a query. How can a theorem which counts the hidden point be operational? The comparison of a candidate score with itself is known in advance. Its own weight can therefore be inserted without guessing its score. Comparisons with other tickets still use the candidate label.

We model a held-out occurrence i by a list cal satisfying the permutation relation between xs and i followed by cal. This records the deletion of exactly one occurrence. In particular cal can still contain another copy of i. The relation also permits an arbitrary reordering of the remaining data. A separate permutation proof will justify ignoring this order for score tables fixed throughout the calculation.
-/

def cpQuery {α : Type} (cal : List α) (w s : α → Nat)
    (u t : Nat) :=
  u + cpMass cal w (fun j => decide (t ≤ s j))

/-!

**Lemma 51.1 · Reordering the ledger.** Permuting a list leaves the mass of every fixed test unchanged under any fixed weighting.

**Proof.** Induct on the evidence for the permutation. The empty case is reflexive. Attaching a common head adds the same contribution to equal totals. Swapping the first two elements exchanges the first two summands, leaving their sum with the tail unchanged. Compose equalities for the transitive case.
-/

theorem cpPerm {α : Type} (xs ys : List α)
    (h : xs.Perm ys) (w : α → Nat) (p : α → Bool) :
    cpMass xs w p = cpMass ys w p := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [cpMass,ih]
  | swap a b xs => simp only [cpMass,Nat.add_left_comm]
  | trans _ _ ih ik => exact ih.trans ik

/-!

**Theorem 51.2 · Recover the full rank and total.** Given a deletion as above, the query at weight w i and score s i equals the full rank at i. Its weight plus the calibration total equals the full total.

**Proof.** Move i to the front using the permutation lemma. At the head the rank test compares s i to itself, so it contributes w i. The rest of the rank is exactly the calibration sum. Repeat with the constant true test to recover the total.
-/

theorem cpRecover {α : Type} (xs cal : List α)
    (w s : α → Nat) (i : α) (h : xs.Perm (i :: cal)) :
    cpQuery cal w s (w i) (s i) = cpRank xs w s i ∧
    w i + cpTotal cal w = cpTotal xs w := by
  unfold cpQuery cpRank cpTotal
  constructor
  · rw [cpPerm xs _ h w]
    simp [cpMass]
  · rw [cpPerm xs _ h w (fun _ => true)]
    simp [cpMass]

/-!
## A deletion and a filter

In a database the distinction between a position and a value can be hidden by an operation called remove. Filtering out all entries equal to i implements a different protocol if i occurs twice. Before reading the example, write down how that operation would change the reference population against which a duplicate competes.

**Exercise 51.3 · A repeated maximum.** On a list with scores 2, 2, 0, hold out a single two. Compare its complete rank, the query on calibration scores 0, 2 and the query after all twos have been removed. Use unit weights.

**Solution.** The correct count is two, one from the calibration duplicate and one from the query. Removing all twos retains just the query contribution and gives one. At budget one the two computations would fall on opposite sides of the comparison.
-/

theorem cpDuplicate :
    let w := fun _ : Nat => 1
    cpRank [2,2,0] w id 2 = 2 ∧
    cpQuery [0,2] w id 1 2 = 2 ∧
    cpQuery [0] w id 1 2 = 1 := by
  decide

/-!

**Exercise 51.4 · An unavoidable contribution.** Show that no choice of candidate score can cause the query mass to fall below its own weight u. Give the result for an arbitrary calibration list.

**Solution.** The query expression adds a natural tail mass to u. Dropping that mass gives the lower bound. This observation is useful when large query weights make exclusion difficult even at extreme scores.
-/

theorem cpFloor {α : Type} (cal : List α) (w s : α → Nat)
    (u t : Nat) : u ≤ cpQuery cal w s u t := by
  exact Nat.le_add_right _ _

/-!
# 52. A prediction set with an actual interface

A classifier may expose a scoring function of the form S(i,y), where i denotes the available features and y is a proposed label. The evaluator additionally has a table of true labels Y. At deployment S can be run on every candidate. The unknown entry Y(i) must never be used to select the set. It is legitimate to use the labels of calibration entries.

**Figure 52 · Hold out one label.** The candidate and calibration scores determine a query mass. The true label is used later to check coverage.

In the next definition the labeled calibration set is passed through its score table s. The remaining arguments are the query weight u, a function from candidate labels to scores, the level numerator and denominator, and the proposed label itself. Membership returns true for an included label. The use of a negative test keeps the boundary consistent with the upper rank convention.
-/

def cpOffer {α β : Type} (cal : List α) (w s : α → Nat)
    (u : Nat) (candidate : β → Nat) (a d : Nat) (y : β) :=
  !(decide (cpQuery cal w s u (candidate y) ≤
    a * (u + cpTotal cal w) / d))

/-!

**Lemma 52.1 · Interface agreement.** Suppose cal is obtained by deleting i from xs. If the candidate score at y equals s i, the decision to omit y is exactly the full-list miss test at i with weight w i and level a over d.

**Proof.** Cancel the two negations and substitute the candidate score. The preceding recovery identities replace the query and the total by their complete-list values. The comparison is now precisely the definition of a miss.
-/

theorem cpAgree {α β : Type} (xs cal : List α)
    (w s : α → Nat) (i : α) (h : xs.Perm (i :: cal))
    (c : β → Nat) (y : β) (e : c y = s i) (a d : Nat) :
    (!(cpOffer cal w s (w i) c a d y)) = cpMiss xs w s a d i := by
  obtain ⟨hr,ht⟩ := cpRecover xs cal w s i h
  unfold cpOffer
  rw [Bool.not_not,e,hr,ht]
  rfl

/-!

**Theorem 52.2 · Coverage of the true label.** For every listed i suppose that cal i deletes exactly one occurrence of i, up to permutation. Let s i be S(i,Y(i)). The weighted mass of indices for which the offered set omits the true label, multiplied by d, is at most a times the total mass.

**Proof.** On each listed index the candidate score at its true label agrees with the recorded score by definition. By interface agreement, every omission passes the complete-list miss test. Apply inclusion, multiply by d and use the cross-multiplied rank guarantee. This proves coverage for the interface itself.
-/

theorem cpCoverage {α β : Type} (xs : List α) (w : α → Nat)
    (S : α → β → Nat) (Y : α → β) (cal : α → List α)
    (h : ∀ i ∈ xs, xs.Perm (i :: cal i)) (a d : Nat) :
    let s := fun i => S i (Y i)
    d * cpMass xs w (fun i =>
      !(cpOffer (cal i) w s (w i) (S i) a d (Y i))) ≤
      a * cpTotal xs w := by
  intro s
  refine Nat.le_trans (Nat.mul_le_mul_left d ?_)
    (cpLevel xs w s a d)
  apply cpMono
  intro i hi e
  rw [cpAgree xs (cal i) w s i (h i hi) (S i) (Y i) rfl] at e
  exact e

/-!
## What the interface cannot enforce

An implementation might construct S using the very label it later claims to predict. The signature separates the roles but it cannot certify the provenance of an externally supplied function. For an actual evaluation, freeze the score table using a predictor trained on separate data. Preserve the calibration and query identifiers in the experiment record. When reusing the same model, also record any choice that depended on the calibration labels.

**Exercise 52.3 · A binary set.** Use calibration scores 0, 1, 2 and unit weights. Give the false label score one and the true Boolean label score three. At level one quarter determine membership of both.

**Solution.** There are four units after including the query. The budget is one. Score one has query mass three from its own unit and two calibration units. Score three has only its own unit. The false Boolean is retained and the true Boolean is excluded. The two names here identify candidate values, without revealing the ground truth.
-/

theorem cpBit :
    let p := cpOffer [0,1,2] (fun _ => 1) id 1
      (fun y : Bool => if y then 3 else 1) 1 4
    p false = true ∧ p true = false := by
  decide

/-!

**Exercise 52.4 · Large query weight.** Prove that if u exceeds the integer budget computed with u included in the total, then every label is retained, whatever the scoring rule.

**Solution.** The lower bound on query mass holds separately at every candidate score. Combine it with the strict budget hypothesis. The comparison for rejection must then be false for each label, so its negation is true.
-/

theorem cpFull {α β : Type} (cal : List α) (w s : α → Nat)
    (u : Nat) (c : β → Nat) (a d : Nat)
    (h : a * (u + cpTotal cal w) / d < u) (y : β) :
    cpOffer cal w s u c a d y = true := by
  have e := Nat.lt_of_lt_of_le h (cpFloor cal w s u (c y))
  simp [cpOffer,Nat.not_le_of_lt e]

/-!
# 53. Which group received the guarantee?

Suppose an evaluation includes nine routine observations and one observation from a new device. A total of one error sounds compatible with a ten percent allowance. A person using the new device might ask a different question. How many of the errors could fall on observations from my device?

**Figure 53 · A global rate can hide a group.** Nine tickets from one device are retained. The only ticket from the new device is missed.

An event g selects the tickets of interest. Give the remaining tickets zero weight. We use a masked weight function rather than a filtered list, so every index remains available to the scoring code. This representation lets us ask a precise question about the original decisions and a different question about decisions recomputed on the group.
-/

def cpMask {α : Type} (w : α → Nat) (g : α → Bool)
    (i : α) :=
  if g i then w i else 0

/-!

**Lemma 53.1 · Test within a group.** Under the masked weights, the mass of any test p equals the original mass of the conjunction of g and p.

**Proof.** Induct on the list. At the head, the masked contribution is the original weight precisely when both tests succeed. Check the four pairs of Boolean values. Add the common contribution to the induction equality on the tail.
-/

theorem cpIntersect {α : Type} (xs : List α)
    (w : α → Nat) (g p : α → Bool) :
    cpMass xs (cpMask w g) p =
      cpMass xs w (fun i => g i && p i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [cpMass,ih]
    by_cases hg : g i = true <;> simp [cpMask,hg]

/-!

**Theorem 53.2 · Conditional ledger.** Recompute both rank and budget using weights masked by g. The original mass of tickets in g rejected by this new procedure times d is at most a times the original mass of g.

**Proof.** Apply the level theorem with the masked weights. Use the intersection identity on the error count. In the total, intersection with the constant true test leaves exactly g. This also covers an empty group, where the comparison is numerical only.
-/

theorem cpGroup {α : Type} (xs : List α) (w s : α → Nat)
    (g : α → Bool) (a d : Nat) :
    let p := cpMiss xs (cpMask w g) s a d
    d*cpMass xs w (fun i => g i && p i) ≤ a*cpMass xs w g := by
  have h := cpLevel xs (cpMask w g) s a d
  unfold cpTotal at h
  rw [cpIntersect,cpIntersect] at h
  simpa using h

/-!
## Inspect the questions on the same device

Take indices zero through nine, unit weights and scores equal to indices. The new device has index nine. The test below checks both the numerator and the denominator of the group report. In a small group, printing only the aggregate can obscure that the result rests on a single observation.
-/

def cpDevice (i : Nat) := i == 9

/-!

**Exercise 53.3 · Concentrated errors.** At level one tenth calculate the total error mass, the mass of the new device and the error mass on that device using the original global rule.

**Solution.** Each of the three counts is one. The largest score occurs once and its rank is the only rank at most one. The new device therefore absorbs the entire global error allowance.
-/

theorem cpConcentrated :
    let xs := List.range 10
    let w := fun _ : Nat => 1
    let p := cpMiss xs w id 1 10
    cpMass xs w p = 1 ∧ cpMass xs w cpDevice = 1 ∧
    cpMass xs w (fun i => cpDevice i && p i) = 1 := by
  decide

/-!

**Exercise 53.4 · Recalibrate on the device.** For the same inputs compute the new group budget, the rank of ticket nine and its new decision.

**Solution.** The masked total is one, so the budget rounds to zero. The device has rank one. It is now retained. With so little reference mass there is no room to spend a full unit on exclusion.
-/

theorem cpRecalibrate :
    let xs := List.range 10
    let w := cpMask (fun _ => 1) cpDevice
    cpBudget xs w 1 10 = 0 ∧ cpRank xs w id 9 = 1 ∧
    cpMiss xs w id 1 10 9 = false := by
  decide

/-!
# 54. One rule for many populations

A single group can be handled by masking weights. A service used by several groups needs a rule for a query whose group is observed at prediction time. Assign each ticket an identifier G i. For each group label k there is a specialist procedure that recomputes the ranks and the budget using only tickets of that label. The deployed rule routes i to specialist G i.

This differs from allowing each query to choose an arbitrary reference group. The proof must establish that on the group whose errors are being counted, all of the deployed decisions agree with the same specialist. Only then can the bound for that specialist be used.
-/

def cpAt {α : Type} (G : α → Nat) (k : Nat) (i : α) :=
  G i == k

def cpRoute {α : Type} (xs : List α) (w s G : α → Nat)
    (a d : Nat) (i : α) :=
  cpMiss xs (cpMask w (cpAt G (G i))) s a d i

/-!

**Lemma 54.1 · Agreement on a fiber.** If i passes the group test for k, the routed test at i agrees with specialist k.

**Proof.** Reflect the Boolean equality into the natural equality G i = k. Expand the routing definition and substitute k in the mask. Every input to the two calls now coincides.
-/

theorem cpFiber {α : Type} (xs : List α) (w s G : α → Nat)
    (a d k : Nat) (i : α) (h : cpAt G k i = true) :
    cpRoute xs w s G a d i =
      cpMiss xs (cpMask w (cpAt G k)) s a d i := by
  have e : G i = k := by simpa [cpAt] using h
  unfold cpRoute
  rw [e]

/-!

**Theorem 54.2 · Groupwise validity of the routed rule.** For every group label k, the mass of errors of the single routed procedure inside group k times d is at most a times the mass of that group.

**Proof.** Use inclusion to replace the intersection of the group and routed error tests by the intersection of the group and specialist error tests. A passing ticket supplies the group equality required by the agreement lemma. The specialist bound finishes the proof.
-/

theorem cpRouted {α : Type} (xs : List α) (w s G : α → Nat)
    (a d k : Nat) :
    d*cpMass xs w
      (fun i => cpAt G k i && cpRoute xs w s G a d i) ≤
    a*cpMass xs w (cpAt G k) := by
  refine Nat.le_trans (Nat.mul_le_mul_left d ?_)
    (cpGroup xs w s (cpAt G k) a d)
  apply cpMono
  intro i _ hi
  simp only [Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1,(cpFiber xs w s G a d k i hi.1).symm.trans hi.2⟩

/-!
## Granularity changes the procedure

Compare a partition by parity with the partition into single tickets. Use six distinct scores. The first design has two opportunities to make exclusions, one in each group. In the second, the budget is recalculated even more often. The exercise asks for the actual count rather than an upper estimate. Small groups can support reliable but uninformative procedures.

**Exercise 54.3 · Two specialist decisions.** With unit weights and indices zero through five as scores, use the remainder modulo two as group label. At level one third determine the error mass and the decisions on indices four and five.

**Solution.** Each specialist sees three tickets and may reject one. Four is the largest even score and five the largest odd score. These two pass the test and account for both errors.
-/

theorem cpParity :
    let xs := List.range 6
    let w := fun _ : Nat => 1
    let p := cpRoute xs w id (fun i => i%2) 1 3
    cpMass xs w p = 2 ∧ p 4 = true ∧ p 5 = true := by
  decide

/-!

**Exercise 54.4 · Six specialists.** With the same list, weights, scores and level, use the index itself as the group label. Compute the error mass of the routed rule.

**Solution.** In every specialist population the single positive weight is one. The corresponding budget is zero. Each ticket is retained by its own specialist. The resulting error mass is zero.
-/

theorem cpSingletons :
    let xs := List.range 6
    let w := fun _ : Nat => 1
    cpMass xs w (cpRoute xs w id id 1 3) = 0 := by
  decide

/-!
# 55. Transporting an error guarantee

Suppose the evaluation tickets have weights w while tomorrow’s population has weights v. Even if the support is unchanged, a bad ticket could receive more mass than expected. There are two distinct experiments. One recomputes the procedure with v, requiring access to the new weights. The other freezes the old rule and asks what can be said about its errors in the new population.

We study the second experiment. Assign each ticket an allowance e and fix a natural multiplier k. Require v i to be at most k times w i plus e i on every listed ticket. This is a deterministic certificate. A statistical analysis of how the certificate was obtained is a separate requirement if v is unknown. The same allowances will apply to many different questions about the same list.
-/

def cpExcess {α : Type} (v w : α → Nat) (k : Nat) (i : α) :=
  v i - k*w i

/-!

**Lemma 55.1 · Domination with exceptions.** If v i is at most k times w i plus e i on the list, the v mass of any fixed event is bounded by k times its w mass plus the e mass of that event.

**Proof.** Induct on the ticket list. When the head fails the event it changes no ledger. When it passes add the assumed inequality for the head to the tail estimate and distribute the multiplier. Restrict the pointwise hypothesis to the tail for the induction step.
-/

theorem cpDominate {α : Type} (xs : List α) (v w e : α → Nat)
    (k : Nat) (h : ∀ i ∈ xs, v i ≤ k*w i + e i)
    (p : α → Bool) :
    cpMass xs v p ≤ k*cpMass xs w p + cpMass xs e p := by
  induction xs with
  | nil => simp [cpMass]
  | cons i xs ih =>
    simp only [List.mem_cons] at h
    have u := ih (fun j hj => h j (.inr hj))
    have t := h i (.inl rfl)
    cases hp : p i <;> simp [cpMass,hp,Nat.mul_add] <;> omega

/-!
The positive part of v i minus k times w i is a useful choice of exception weight. Here natural subtraction at zero is deliberate. A surplus of source tickets on one index cannot offset a shortage at another before we know which tickets fail.

**Theorem 55.2 · Frozen rank rule.** Compute rejections under w at budget b and count them under v. The resulting mass is at most kb plus the total positive excess of v over kw.

**Proof.** Natural subtraction supplies the pointwise domination hypothesis with the positive excess. Use it on the original rejection test. Apply the upper rank theorem to the original error mass and include the exception event in the full list. Add the two resulting inequalities.
-/

theorem cpTransfer {α : Type} (xs : List α) (v w s : α → Nat)
    (k b : Nat) :
    cpMass xs v (cpBad xs w s b) ≤
      k*b + cpTotal xs (cpExcess v w k) := by
  have h : ∀ i ∈ xs, v i ≤ k*w i + cpExcess v w k i := by
    intro i _
    unfold cpExcess
    omega
  apply Nat.le_trans (cpDominate xs v w _ k h _)
  exact Nat.add_le_add (Nat.mul_le_mul_left k (cpBound xs w s b))
    (cpMono xs _ _ _ fun _ _ _ => rfl)

/-!
## An interpretable measure of shift

Choosing k trades a larger baseline term against a smaller exception ledger. The theorem permits an integer search after inspecting both weight tables. Its conclusion controls raw target mass. To report a target proportion divide that mass bound by the target total when positive. If source and target counts use different units, first select a common scale or account for their totals in the comparison.

**Exercise 55.3 · A smallest allowance.** For arbitrary natural weights at one index show that its positive excess is at most an allowance t exactly when t suffices for the pointwise comparison.

**Solution.** The statement is the residual property of truncated subtraction. If v is already at most kw, both inequalities hold. Otherwise subtract the same baseline from the right comparison. The proof checks both regimes without a positive denominator.
-/

theorem cpMinimal (v w k t : Nat) :
    v-k*w ≤ t ↔ v ≤ k*w+t := by
  omega

/-!

**Exercise 55.4 · A new point of support.** On indices zero and one give source weights three and zero, target weights two and one, and scores zero and one. At budget zero compute the source error, the frozen target error and the total excess at multiplier one.

**Solution.** The high ticket has source rank zero, so the test rejects it at zero budget. Its source weight vanishes and its target weight is one. The total excess is one because only this new ticket has gained weight. The bound is attained.
-/

theorem cpNovel :
    let xs := [0,1]
    let w := fun i : Nat => if i == 0 then 3 else 0
    let v := fun i : Nat => if i == 0 then 2 else 1
    cpErr xs w id 0 = 0 ∧ cpMass xs v (cpBad xs w id 0) = 1 ∧
    cpTotal xs (cpExcess v w 1) = 1 := by
  decide

/-!
# 56. The best event-independent correction

The excess ledger in Chapter 55 may look pessimistic. It charges for all tickets whose target weight is unusually large, including tickets that never cause an error. To test its sharpness we must distinguish two optimization problems. One allows any event to be charged to the ledger. The other requires the event to be a rejection by a particular scoring rule.

**Figure 56 · A sharp transport bound.** A weight excess over the source allocation identifies an event. That event witnesses the exact cost of a uniform correction.

Consider the first problem. Fix source and target weights and an natural multiplier k. Find the smallest natural number C such that every event has target mass at most k times its source mass plus C. This question has no predictor among its inputs. A useful adversary can see the weight tables and then choose an event.
-/

def cpGain {α : Type} (v w : α → Nat) (k : Nat) (i : α) :=
  decide (k*w i < v i)

/-!

**Lemma 56.1 · A witness event.** The target mass of the gain event equals k times its source mass plus the entire excess ledger.

**Proof.** Split according to the comparison at the head. When v exceeds kw, the difference contributes exactly the excess and the event counts both weights. Otherwise both event contributions are zero and natural subtraction gives zero excess. Distribute k and use the tail identity.
-/

theorem cpWitness {α : Type} (xs : List α) (v w : α → Nat)
    (k : Nat) :
    cpMass xs v (cpGain v w k) =
    k*cpMass xs w (cpGain v w k) + cpTotal xs (cpExcess v w k) := by
  unfold cpTotal
  induction xs with
  | nil => simp [cpMass]
  | cons i xs ih =>
    simp only [cpMass,ih,Nat.mul_add]
    by_cases h : k*w i < v i
    · simp [cpGain,h,cpExcess]
      omega
    · simp [cpGain,h,cpExcess]
      omega

/-!

**Theorem 56.2 · Exact uniform correction.** For every event p, target mass is at most k times source mass plus C if and only if the total positive excess is at most C. The universal quantifier over p belongs to the left side.

**Proof.** Necessity follows by choosing the gain event. Substitute the witness identity and cancel the common term. For sufficiency apply domination with positive excess to the proposed event, then enlarge the restricted excess to the full excess and apply the bound by C.
-/

theorem cpUniform {α : Type} (xs : List α) (v w : α → Nat)
    (k C : Nat) :
    (∀ p, cpMass xs v p ≤ k*cpMass xs w p + C) ↔
    cpTotal xs (cpExcess v w k) ≤ C := by
  constructor
  · intro h
    have e := h (cpGain v w k)
    rw [cpWitness] at e
    omega
  · intro h p
    have r : ∀ i ∈ xs, v i ≤ k*w i + cpExcess v w k i := by
      intro i _
      unfold cpExcess
      omega
    apply Nat.le_trans (cpDominate xs v w _ k r p)
    apply Nat.add_le_add (Nat.le_refl _)
    exact Nat.le_trans (cpMono xs _ p _ (fun _ _ _ => rfl)) h

/-!
## Is the witness an admissible error?

To study the second question we must restrict the event family. A fixed ordering of distinct scores only gives access to its terminal segments. With ties, even some positions at the top of the list cannot be separated. A gain event need not have this form. The next example keeps the same pair of weight tables and changes only the score direction.
-/

def cpLeft (i : Nat) := if i == 0 then 3 else 1
def cpRight (i : Nat) := if i == 0 then 1 else 3

/-!

**Exercise 56.3 · Mass moves to the low score.** On zero and one use source weights one and three and target weights three and one. With scores equal to the indices compute the uniform correction for multiplier one and the frozen error at budget one.

**Solution.** Index zero gains two units, giving correction two. But even the highest score has source rank three. The frozen test rejects nothing and has target error zero.
-/

theorem cpAgainst :
    cpTotal [0,1] (cpExcess cpLeft cpRight 1) = 2 ∧
    cpMass [0,1] cpLeft (cpBad [0,1] cpRight id 1) = 0 := by
  decide

/-!

**Exercise 56.4 · Align the ranking with the gain.** Reverse the scores by taking the target weight itself as score. Check the source and target masses of errors using the same budget one.

**Solution.** Index zero is now the sole highest score. Its source rank is one. Its target weight is three, exactly the budget plus the correction. The example shows why there is a distinction between choosing scores and validating already fixed scores.
-/

theorem cpWithGain :
    let p := cpBad [0,1] cpRight cpLeft 1
    cpMass [0,1] cpRight p = 1 ∧ cpMass [0,1] cpLeft p = 3 := by
  decide

/-!
# 57. When the score can be selected

Two research teams supply different scores for the same data. Both have satisfied the rank guarantee at budget b. An evaluator chooses between them separately for each ticket. The reason for selection could be an available diagnostic or an accidental leak of the true label. Which bound remains valid without knowing the reason?

The safest starting point is to include every selected error in the union of possible errors. This does not require the two procedures to be independent. It does require the reference list and the counting weights to be shared. A method which switches populations needs a separate comparison of measures.
-/

def cpEither {α : Type} (p q : α → Bool) (i : α) :=
  p i || q i

/-!

**Lemma 57.1 · Union accounting.** For two tests, the mass of their union plus the mass of their intersection equals the sum of the two individual masses.

**Proof.** On a ticket with two marks, both sides count its weight twice. With one mark the union contributes once, and with no marks nothing contributes. Verify the four Boolean cases at the head and add the induction identity for the tail.
-/

theorem cpUnion {α : Type} (xs : List α) (w : α → Nat)
    (p q : α → Bool) :
    cpMass xs w (cpEither p q) +
    cpMass xs w (fun i => p i && q i) =
    cpMass xs w p + cpMass xs w q := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases hp : p i <;> cases hq : q i <;>
      simp only [cpMass,cpEither] at ih ⊢ <;>
      simp [hp,hq] <;> omega

/-!

**Theorem 57.2 · A two-score selection guarantee.** Let p and q be rank tests with scores s and t and budgets b and c. Suppose every listed error of a rule r is a p error or a q error. Then its error mass plus the overlap of the two tests is at most b+c.

**Proof.** The assumed implication puts r inside the union. Add the same intersection to both sides and use union accounting. Each individual error mass is bounded by its own rank budget. Summing these inequalities gives the result.
-/

theorem cpSelect {α : Type} (xs : List α) (w s t : α → Nat)
    (b c : Nat) (r : α → Bool)
    (h : ∀ i ∈ xs, r i = true →
      cpEither (cpBad xs w s b) (cpBad xs w t c) i = true) :
    cpMass xs w r + cpMass xs w (fun i =>
      cpBad xs w s b i && cpBad xs w t c i) ≤ b+c := by
  apply Nat.le_trans (Nat.add_le_add
    (cpMono xs w _ _ h) (Nat.le_refl _))
  rw [cpUnion]
  exact Nat.add_le_add (cpBound xs w s b) (cpBound xs w t c)

/-!
## The two set operations

If one reports an intersection of two prediction sets, the true label is omitted when either set omits it. If one reports a union, the true label is omitted only when both sets omit it. The next pair of exercises concerns the same scores and the same budgets. The change is entirely in what is returned to the user.

**Exercise 57.3 · A sharp selection penalty.** Take a uniform population of four tickets with scores 0, 1, 2, 3. Give the second score table in reverse order. At budget one for each test, compute both error masses, their union and their intersection.

**Solution.** The first test rejects ticket three while the second rejects ticket zero. Each has mass one. Taking all possible rejections gives two, and insisting on both gives zero. Selection can use up the entire sum of the two budgets.
-/

theorem cpTwoOrders :
    let xs := List.range 4
    let w := fun _ : Nat => 1
    let p := cpBad xs w id 1
    let q := cpBad xs w (fun i => 3-i) 1
    cpMass xs w p = 1 ∧ cpMass xs w q = 1 ∧
    cpMass xs w (cpEither p q) = 2 ∧
    cpMass xs w (fun i => p i && q i) = 0 := by
  decide

/-!

**Exercise 57.4 · An alternative to spending two budgets.** For arbitrary scores s and t, prove that the mass of simultaneous rank rejections is at most the smaller budget.

**Solution.** Include the simultaneous event in each separate rejection event. Use each rank guarantee and combine the two upper bounds by the minimum property. An operational reason to hesitate before adopting this rule is that the returned prediction sets may be large.
-/

theorem cpBoth {α : Type} (xs : List α) (w s t : α → Nat)
    (b c : Nat) :
    cpMass xs w (fun i =>
      cpBad xs w s b i && cpBad xs w t c i) ≤ min b c := by
  rw [Nat.le_min]
  constructor
  · apply Nat.le_trans _ (cpBound xs w s b)
    apply cpMono
    intro i _ h
    simp only [Bool.and_eq_true] at h
    exact h.1
  · apply Nat.le_trans _ (cpBound xs w t c)
    apply cpMono
    intro i _ h
    simp only [Bool.and_eq_true] at h
    exact h.2

/-!
# 58. From error flags to graded losses

A multi-label predictor may return a subset of a vocabulary. Leaving out all relevant labels hurts more than missing just one of ten. Converting the loss to a single failure flag throws away that difference. Suppose the predictor has a tuning parameter t and larger t produces more inclusive predictions. A loss counting missed relevant labels is a natural candidate for a nonincreasing response to t.

Let L(i,t) be a natural loss. Give each ticket its own selected parameter T(i). The resulting loss table has one entry per ticket, taken from a different column of the original loss matrix in each row. By contrast, an evaluation at a fixed parameter t reads a single column. We need to compare the cost of the selected entries with a full column cost.
-/

def cpRisk {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (t : Nat) :=
  cpTotal xs (fun i => w i * L i t)

def cpDiag {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T : α → Nat) :=
  cpTotal xs (fun i => w i * L i (T i))

def CpFalls {α : Type} (xs : List α) (L : α → Nat → Nat) :=
  ∀ i ∈ xs, ∀ a b, a ≤ b → L i b ≤ L i a

/-!

**Lemma 58.1 · Compare two columns of counts.** If the natural count f i is at most g i at every listed index, the total of f is at most that of g.

**Proof.** For an empty list compare zeros. Otherwise add the pointwise inequality at the first index to the comparison on the tail. The constant true test contributes the full count at each step.
-/

theorem cpTotalMono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ i ∈ xs, f i ≤ g i) :
    cpTotal xs f ≤ cpTotal xs g := by
  unfold cpTotal
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    simp only [List.mem_cons] at h
    simp only [cpMass,ite_true]
    exact Nat.add_le_add (h i (.inl rfl))
      (ih fun j hj => h j (.inr hj))

/-!

**Proposition 58.2 · The least inclusive column.** Suppose losses are nonincreasing on each listed row. If t is no greater than every selected parameter, the weighted cost of the selected entries is at most the cost of column t.

**Proof.** On row i the selected entry is no greater than the entry in column t by the assumed direction of monotonicity. Multiply by the nonnegative weight of that row and use total comparison. The parameter t need not itself be selected.
-/

theorem cpColumn {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T : α → Nat) (t : Nat)
    (h : CpFalls xs L) (u : ∀ i ∈ xs, t ≤ T i) :
    cpDiag xs w L T ≤ cpRisk xs w L t := by
  apply cpTotalMono
  intro i hi
  exact Nat.mul_le_mul_left _ (h i hi _ _ (u i hi))

/-!
## Two loss matrices

In a report of conformal risk control one should be able to say what the rows and columns mean. Here is a simple model. Ticket i requires i distinct label slots. Each unit of the tuning parameter fills one more slot until all are filled. The loss counts the remaining empty slots. A second example deliberately breaks the nesting of these decisions.

**Exercise 58.3 · Unfilled slots.** Prove that the loss on natural indices defined by truncated subtraction of t from i satisfies the row condition on every list.

**Solution.** At a fixed index, a larger number of slots filled cannot increase the number remaining. Truncated subtraction covers the cases in which one or both proposed parameter values have passed the requirement.
-/

theorem cpSlots (xs : List Nat) :
    CpFalls xs (fun i t => i-t) := by
  intro i _ a b hab
  exact Nat.sub_le_sub_left hab i

/-!

**Exercise 58.4 · A diagonal failure.** Consider tickets zero and one of unit weight. Let the loss be one for equality of ticket and parameter and zero otherwise. Select the parameter equal to each ticket. Compute the two column costs at zero and one and the selected cost. Show that the row condition fails.

**Solution.** Each of those columns contains one unit and one zero. The selection collects both units. On row one the loss rises from zero to one as the parameter changes from zero to one, violating the required direction.
-/

theorem cpCross :
    let xs := [0,1]
    let w := fun _ : Nat => 1
    let L := fun i t : Nat => if i == t then 1 else 0
    cpRisk xs w L 0 = 1 ∧ cpRisk xs w L 1 = 1 ∧
    cpDiag xs w L id = 2 ∧ ¬CpFalls xs L := by
  dsimp only
  refine ⟨by decide,by decide,by decide,?_⟩
  intro h
  have bad := h 1 (by decide) 0 1 (by decide)
  simp at bad

/-!
# 59. Risk control by reserving a missing loss

The matrix in Chapter 58 was fully visible to an analyst. At prediction time one row is hidden. The analyst who chooses T i can evaluate every other row at that parameter but may have no way to evaluate row i. Suppose B i is a known upper bound on the missing loss for this choice. We reserve w i times B i as a charge, even if a smaller charge might have sufficed.

This gives the following implementable feasibility test. Add the reserved charge to the calibration risk at the proposed value and compare with a fixed budget b. Permit a different parameter for every held-out ticket. The test can be restrictive for a heavy ticket. The theorem will require feasibility explicitly, so that a failed search cannot be mistaken for a successful guarantee.
-/

def cpReserve {α : Type} (cal : List α) (w : α → Nat)
    (L : α → Nat → Nat) (i : α) (B t : Nat) :=
  w i * B + cpRisk cal w L t

/-!

**Lemma 59.1 · A full column is affordable.** Suppose cal deletes i up to permutation. If L(i,t) is at most B, then the full risk at t is no greater than the reserve expression.

**Proof.** Use permutation invariance on the complete weighted loss column to place the held-out occurrence first. Its actual contribution is bounded by the proposed reserve through multiplication by w i. Leave all contributions on the calibration list unchanged.
-/

theorem cpPaid {α : Type} (xs cal : List α) (w : α → Nat)
    (L : α → Nat → Nat) (i : α) (B t : Nat)
    (h : xs.Perm (i :: cal)) (e : L i t ≤ B) :
    cpRisk xs w L t ≤ cpReserve cal w L i B t := by
  unfold cpReserve cpRisk cpTotal
  rw [cpPerm xs _ h (fun j => w j * L j t)]
  simp only [cpMass,ite_true]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ e) (Nat.le_refl _)

/-!
## One column for the whole diagonal

Choosing a different parameter per row would normally allow selection to collect every large entry, as in the diagonal failure. The row assumption replaces this combinatorial problem by the search for a single pivot. We seek the smallest parameter actually selected. Its full column is affordable by the reserve test for the ticket selecting it.

**Theorem 59.2 · Finite conformal risk control.** Suppose each calibration list deletes the specified ticket up to permutation, all listed loss rows are nonincreasing, the selected loss at each listed ticket is bounded by its reserve level B i and every corresponding reserve expression is at most b. Then the weighted total of the selected losses is at most b.

**Proof.** Apply the pivot lemma to the selected parameters and the constantly true event. The first branch forces the list to be empty, giving total zero. Otherwise let i attain the minimum selected parameter. Column comparison bounds the diagonal by the full cost at T i. The held-out comparison puts that cost below the feasible reserve for i. Chain the two bounds with feasibility.
-/

theorem cpControl {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T B : α → Nat)
    (cal : α → List α) (b : Nat) (h : CpFalls xs L)
    (del : ∀ i ∈ xs, xs.Perm (i :: cal i))
    (cap : ∀ i ∈ xs, L i (T i) ≤ B i)
    (pay : ∀ i ∈ xs, cpReserve (cal i) w L i (B i) (T i) ≤ b) :
    cpDiag xs w L T ≤ b := by
  rcases cpPivot xs T (fun _ => true) with e | ⟨i,hi,_,hm⟩
  · cases xs with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have ff := e a (by simp)
      contradiction
  · have c := cpColumn xs w L T (T i) h (fun j hj => hm j hj rfl)
    have k := cpPaid xs _ w L i (B i) (T i)
      (del i hi) (cap i hi)
    exact Nat.le_trans c (Nat.le_trans k (pay i hi))

/-!

**Exercise 59.3 · Detect infeasibility.** If the charge for the held-out ticket already exceeds b, prove that no parameter can satisfy the test on this calibration list.

**Solution.** The rest of the reserve expression is a natural number. Adding it to a charge strictly above budget preserves the strict comparison. The conclusion quantifies over every proposed parameter.
-/

theorem cpInfeasible {α : Type} (cal : List α) (w : α → Nat)
    (L : α → Nat → Nat) (i : α) (B b : Nat) (h : b < w i*B) :
    ∀ t, b < cpReserve cal w L i B t := by
  intro t
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-!

**Exercise 59.4 · An equality case with graded loss.** Give two unit-weight tickets constant losses two and three respectively, with exact reserves. Take parameters seven and nine. Compute the two reserve expressions and the selected cost.

**Solution.** Omitting the first ticket leaves loss three in calibration and a charge of two. Omitting the second leaves two and charges three. The selected entries sum to five. The test at budget five is therefore exact on both assignments.
-/

theorem cpFive :
    let w := fun _ : Nat => 1
    let L := fun i (_ : Nat) => i+2
    cpReserve [1] w L 0 2 7 = 5 ∧
    cpReserve [0] w L 1 3 9 = 5 ∧
    cpDiag [0,1] w L (fun i => 7+2*i) = 5 := by
  decide

/-!
# 60. A search that reports failure

The risk theorem starts with a choice of feasible parameters. An algorithm has to find them. Some interfaces return the largest grid value when no feasible value is found. That fallback is dangerous. A caller reading a single integer cannot tell a valid maximum from a failed search. We make the failure branch part of the type.

**Figure 60 · The return type matters.** A successful setting carries a cost check. An exhausted search returns no setting and can be handled separately.

Fix a table of natural costs c, a budget b and a list of allowed settings. Scan the list from the beginning. Return the first affordable setting as a present value. Return none if the list is exhausted. The grid can be a custom order chosen for speed, interpretability or conformity to a previous release. We make no claim about minimizing its numerical value.
-/

def cpFind (c : Nat → Nat) (b : Nat) : List Nat → Option Nat
  | [] => none
  | t :: ts => if c t ≤ b then some t else cpFind c b ts

/-!

**Proposition 60.1 · A returned setting is certified.** If the search returns t then t occurs on the grid and c t is at most b.

**Proof.** An empty list cannot return t. At a nonempty list, test the cost of the head. On success the returned element must equal the head by injectivity of the option constructor. On failure use the conclusion for the tail and lift membership to the extended list.
-/

theorem cpFound (c : Nat → Nat) (b : Nat) (ts : List Nat)
    (t : Nat) (h : cpFind c b ts = some t) :
    t ∈ ts ∧ c t ≤ b := by
  induction ts with
  | nil => simp [cpFind] at h
  | cons a ts ih =>
    by_cases ha : c a ≤ b
    · simp [cpFind,ha] at h
      subst t
      exact ⟨by simp,ha⟩
    · rw [cpFind,ite_eq_right ha] at h
      obtain ⟨ht,hc⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ ht,hc⟩

/-!

**Proposition 60.2 · Exhaustion is exact.** The search returns none if and only if every listed setting costs strictly more than the budget.

**Proof.** For the empty list the universal condition has no instances. At a cons cell an affordable head makes both sides false. Otherwise remove the head from the universal condition using its strict cost bound and apply the induction equivalence.
-/

theorem cpExhaust (c : Nat → Nat) (b : Nat) (ts : List Nat) :
    cpFind c b ts = none ↔ ∀ t ∈ ts, b < c t := by
  induction ts with
  | nil => simp [cpFind]
  | cons t ts ih =>
    by_cases h : c t ≤ b
    · simp [cpFind,h,Nat.not_lt_of_ge h]
    · simp [cpFind,h,ih,Nat.lt_of_not_ge h]

/-!
## Designing the call site

Use the reserve expression as the cost function supplied to the search. The grid is allowed to depend on information available in the calibration state. A useful proof obligation for a downstream caller is local. From a successful search at a single hidden index and a sound cap at the reported setting, establish affordability of that setting on the complete list.

**Exercise 60.3 · Reserve search.** Suppose cal deletes i up to permutation, the search with the reserve cost returns t, and the actual loss at i and t is at most B. Show that t is on the grid and the full risk at t is at most b.

**Solution.** Extract membership and the reserve bound from search success. Use the cap and the deletion relation to pay the full column with the reserve. Compose inequalities. The caller now has a certificate that can be used in the pivot argument.
-/

theorem cpSearchRisk {α : Type} (xs cal : List α)
    (w : α → Nat) (L : α → Nat → Nat) (i : α)
    (B b t : Nat) (ts : List Nat) (del : xs.Perm (i :: cal))
    (ok : cpFind (cpReserve cal w L i B) b ts = some t)
    (cap : L i t ≤ B) : t ∈ ts ∧ cpRisk xs w L t ≤ b := by
  have e := cpFound _ _ _ _ ok
  exact ⟨e.1,Nat.le_trans (cpPaid xs cal w L i B t del cap) e.2⟩

/-!

**Exercise 60.4 · The same maximum can hide failure.** Use an empty calibration list, a unit query weight, loss constantly three, a reserve of three and grid 0, 1, 2. Compute the search at budgets two and three. Compare the first result after replacing failure by two with the actual risk at two.

**Solution.** All settings cost three. The first search exhausts the list, so replacing failure by two returns two. The full risk at that value is three, exceeding the first budget. The second search accepts zero immediately. Even constant loss is enough to expose an unsound default.
-/

theorem cpDefault :
    let w := fun _ : Nat => 1
    let L := fun _ _ : Nat => 3
    let c := cpReserve [] w L 0 3
    let r := cpFind c 2 [0,1,2]
    r = none ∧ r.getD 2 = 2 ∧ cpRisk [0] w L 2 = 3 ∧
    cpFind c 3 [0,1,2] = some 0 := by
  decide

/-!
# 61. An allowance for broken nesting

An implementation with a larger retrieval budget may rerank its candidates and discard an item returned earlier. Imagine an image tagger that enforces a diversity constraint after expanding its shortlist. The larger shortlist could lead to fewer correct tags. A bound derived from nesting then needs a justification that goes beyond the name of the parameter.

For each row i specify a nonnegative defect D i. For any ordered pair of settings a at most b require L(i,b) at most L(i,a) plus D i. This measures the largest allowed upward excursion across a pair. A bound on a single adjacent increase is not the assumption here. Define the defect charge as the sum of weight times defect on the full list.
-/

def CpAlmost {α : Type} (xs : List α)
    (L : α → Nat → Nat) (D : α → Nat) :=
  ∀ i ∈ xs, ∀ a b, a ≤ b → L i b ≤ L i a + D i

def cpCharge {α : Type} (xs : List α) (w D : α → Nat) :=
  cpTotal xs (fun i => w i * D i)

/-!

**Lemma 61.1 · Pay the excursion.** Under the pairwise defect condition, if t is no greater than every listed selected setting, the weighted cost of the selection is at most the risk at t plus the full defect charge.

**Proof.** Induct on the list. The comparison at the head gives an upper bound by the entry at t plus the defect. Multiply by the head weight and distribute. The tail keeps both assumptions. Add its comparison and collect the ordinary and defect costs separately.
-/

theorem cpDefect {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T D : α → Nat) (t : Nat)
    (h : CpAlmost xs L D) (hm : ∀ i ∈ xs, t ≤ T i) :
    cpDiag xs w L T ≤ cpRisk xs w L t + cpCharge xs w D := by
  unfold cpDiag cpRisk cpCharge cpTotal
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    unfold CpAlmost at h
    simp only [List.mem_cons] at h hm
    have e := Nat.mul_le_mul_left (w i)
      (h i (.inl rfl) t (T i) (hm i (.inl rfl)))
    rw [Nat.mul_add] at e
    have u := ih (fun j hj => h j (.inr hj))
      (fun j hj => hm j (.inr hj))
    simp only [cpMass,ite_true]
    omega

/-!
## Put search and deployment in the same theorem

We can now combine the operational search with risk control. The check for each calibration list is rerun on its own finite grid. Its setting may depend on the held-out features through the grid, weight or loss cap. The conditions apply to each listed index with its supplied deletion list. If some searches return none, ignoring those indices changes the experiment.

**Theorem 61.2 · Risk of the computed settings.** Assume the defect condition, correct deletion lists and successful reserve searches at a common budget b on the individual grids. Assume also that each selected loss is bounded by its stated cap. Then the diagonal cost of the search outputs is at most b plus the defect charge.

**Proof.** In an empty experiment the cost vanishes. Otherwise choose an index of least returned parameter. The previous lemma bounds the diagonal by the full column there plus the charge. Apply the reserve search result to that index, using its deletion, successful return and cap. Replace the full column by the budget.
-/

theorem cpComputed {α : Type} (xs : List α) (w : α → Nat)
    (L : α → Nat → Nat) (T B D : α → Nat)
    (cal : α → List α) (grid : α → List Nat) (b : Nat)
    (h : CpAlmost xs L D)
    (del : ∀ i ∈ xs, xs.Perm (i :: cal i))
    (cap : ∀ i ∈ xs, L i (T i) ≤ B i)
    (ok : ∀ i ∈ xs, cpFind (cpReserve (cal i) w L i (B i))
      b (grid i) = some (T i)) :
    cpDiag xs w L T ≤ b + cpCharge xs w D := by
  rcases cpPivot xs T (fun _ => true) with e | ⟨i,hi,_,hm⟩
  · cases xs with
    | nil => exact Nat.zero_le _
    | cons a t =>
      have ff := e a (by simp)
      contradiction
  · have c := cpDefect xs w L T D (T i) h (fun j hj => hm j hj rfl)
    have r := cpSearchRisk xs _ w L i (B i) b (T i) (grid i)
      (del i hi) (ok i hi) (cap i hi)
    exact Nat.le_trans c (Nat.add_le_add r.2 (Nat.le_refl _))

/-!

**Exercise 61.3 · Zero charge.** Show that the row condition with zero defect at every index is equivalent to nonincreasing losses on all listed rows.

**Solution.** Expand the two predicates. Addition of zero on the right of the earlier loss leaves it unchanged. The quantifiers match in the same order.
-/

theorem cpExact {α : Type} (xs : List α) (L : α → Nat → Nat) :
    CpAlmost xs L (fun _ => 0) ↔ CpFalls xs L := by
  rfl

/-!

**Exercise 61.4 · An adjacent estimate is insufficient.** On a single row take loss equal to the parameter. Show that each step from t to its successor adds at most one but defect one does not suffice for all ordered pairs.

**Solution.** Successor adds exactly one for every natural t. Compare zero with two to refute the pairwise condition. An empirical report that checks neighboring thresholds alone can therefore miss the assumption required by the theorem.
-/

theorem cpAdjacent :
    let L := fun (_ : Nat) (t : Nat) => t
    (∀ t, L 0 (t+1) ≤ L 0 t + 1) ∧
    ¬CpAlmost [0] L (fun _ => 1) := by
  dsimp only
  refine ⟨fun t => Nat.le_refl _,?_⟩
  intro h
  have e := h 0 (by simp) 0 2 (by decide)
  exact absurd e (by decide)

/-!
# 62. Feedback when the world changes

So far we put a law on which ticket is hidden. Now time matters. Yesterday’s labels have been revealed and tomorrow’s distribution may be entirely different. What can be maintained along a realized sequence of misses without a probability model?

Take an integer state z, a positive scale d and a target numerator a between zero and d. In the middle region the state can guide a prediction set by any rule. When z is nonpositive return every label. When z reaches d or more return the empty set. We assume the actual label belongs to the label space. The first extreme therefore forces a hit and the other a miss. These extreme actions make sense for evaluating the mathematics of feedback. In a system that cannot return an empty set, the upper part of this argument would need a different feasibility condition.

## A binary feedback device

Write e for the Boolean miss flag. The update adds a after a hit and adds a−d after a miss. The record of an admissible step contains only two implications at the extremes. No distributional promise is present. This freedom includes strategies that react to every decision made previously.
-/

def cpBitLoss (e : Bool) : Int := if e then 1 else 0

def cpStep (a d z : Int) (e : Bool) :=
  z + a - d * cpBitLoss e

def CpLegal (d z : Int) (e : Bool) :=
  (z ≤ 0 → e = false) ∧ (d ≤ z → e = true)

def CpBand (a d z : Int) := a-d ≤ z ∧ z ≤ a+d

/-!

**Lemma 62.1 · One-step trapping.** Suppose zero is at most a and a is at most d. Starting inside the closed band from a−d to a+d, every legal update remains in the band.

**Proof.** On a hit the old state must be strictly below d. Adding nonnegative a keeps the lower boundary and the old upper restriction pays for the increase. On a miss the old state must be positive. Adding a−d preserves the lower bound and cannot raise the upper bound. The proof uses only the legal implications, so d may even be zero in the conditional statement.
-/

theorem cpTrap (a d z : Int) (e : Bool) (ha : 0 ≤ a)
    (hd : a ≤ d) (hz : CpBand a d z) (ok : CpLegal d z e) :
    CpBand a d (cpStep a d z e) := by
  unfold CpBand at hz ⊢
  cases e <;> simp [CpLegal,cpStep,cpBitLoss] at ok ⊢ <;> omega

/-!
Define a run by the supplied flags. Define legality recursively at the state actually reached rather than at the original state. This makes a trace into an object one can check after deployment. We will use legality only for bounding the state. The accounting identity in the next chapter works for arbitrary flags.
-/

def cpRun (a d : Int) : Int → List Bool → Int
  | z, [] => z
  | z, e :: es => cpRun a d (cpStep a d z e) es

def CpTrace (a d : Int) : Int → List Bool → Prop
  | _, [] => True
  | z, e :: es =>
    CpLegal d z e ∧ CpTrace a d (cpStep a d z e) es

/-!

**Theorem 62.2 · Arbitrary legal histories.** Under the same target and starting band assumptions, the state after every finite legal history belongs to the band.

**Proof.** Induct on the history with a variable initial state. An empty history leaves that state unchanged. At a head flag use trapping and pass the new state, its band membership and the tail legality to the induction hypothesis.
-/

theorem cpStays (a d z : Int) (es : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d)
    (hz : CpBand a d z) (h : CpTrace a d z es) :
    CpBand a d (cpRun a d z es) := by
  induction es generalizing z with
  | nil => exact hz
  | cons e es ih =>
    rw [CpTrace] at h
    exact ih _ (cpTrap a d z e ha hd hz h.1) h.2

/-!

**Exercise 62.3 · A forced correction.** At a = 1, d = 3, start at one and use flags miss, hit, hit. Verify step legality and the final state.

**Solution.** The first miss moves the state to minus one. A hit there is forced, moving the state to zero. Another hit is forced and restores one. Evaluate the recursive predicate along precisely that path.
-/

theorem cpCycle :
    CpTrace 1 3 1 [true,false,false] ∧
    cpRun 1 3 1 [true,false,false] = 1 := by
  simp [CpTrace,CpLegal,cpStep,cpBitLoss,cpRun]

/-!

**Exercise 62.4 · Why constrain the extremes?** Start at one with the same parameters. Check that two successive misses are illegal and that the unconstrained update would leave the band after them.

**Solution.** After the first miss the state is minus one. A second miss there violates the low-state rule and would give minus three. The lower endpoint of the band is minus two.
-/

theorem cpBreach :
    ¬CpTrace 1 3 1 [true,true] ∧
      ¬CpBand 1 3 (cpRun 1 3 1 [true,true]) := by
  simp [CpTrace,CpLegal,cpStep,cpBitLoss,cpRun,CpBand]

/-!
# 63. Accounting on every time window

What can the feedback device promise to someone who starts reading the log halfway through the run? The target was chosen before the beginning, but the actual state at the start of a window may already have drifted. We will derive a bound independent of how the window was located. It applies to the discrepancy in counts. At short windows that count bound may be too large to say much about a proportion.

Use integer arithmetic for the count of misses and the horizon. Define the discrepancy by multiplying the number of misses by d and subtracting a times the number of rounds. A positive value means excess failures. If one is asking about a frequency, both the number of rounds and the scale should be positive.
-/

def cpCount : List Bool → Int
  | [] => 0
  | e :: es => cpBitLoss e + cpCount es

def cpGap (a d : Int) (es : List Bool) :=
  d * cpCount es - a * Int.ofNat es.length

/-!

**Lemma 63.1 · Exact balance.** For every integer start and any finite list of flags, the final state plus the discrepancy equals the starting state.

**Proof.** Expand the discrepancy for a head and a tail. Its head contribution is d times the bit minus a. The update adds its negative to the state. Apply the induction equality at that updated state and cancel the head terms. No legal-action condition is needed.
-/

theorem cpBalance (a d z : Int) (es : List Bool) :
    cpRun a d z es + cpGap a d es = z := by
  unfold cpGap
  induction es generalizing z with
  | nil => simp [cpRun,cpCount]
  | cons e es ih =>
    have h := ih (cpStep a d z e)
    unfold cpStep at h
    have c : Int.ofNat (es.length+1) = Int.ofNat es.length + 1 :=
      rfl
    simp only [cpRun,cpCount,List.length_cons,c,
      Int.mul_add,Int.mul_one,cpStep]
    omega

/-!

**Theorem 63.2 · The initial window.** With initial state a, target satisfying zero at most a at most d, and a legal history, the discrepancy is between minus d and d inclusive.

**Proof.** The initial state lies at the center of the band. The final state lies in the band by trapping. Subtract that state from the center and use exact balance. The two endpoints give the two inequalities.
-/

theorem cpInitial (a d : Int) (es : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d) (ok : CpTrace a d a es) :
    -d ≤ cpGap a d es ∧ cpGap a d es ≤ d := by
  have m := cpBalance a d a es
  have h := cpStays a d a es ha hd (by unfold CpBand; omega) ok
  unfold CpBand at h
  omega

/-!
## Cutting the log

To inspect a suffix it helps to prove a property of the legal-trace predicate itself. A suffix starts in the state reached by running the prefix. Its legality cannot in general be checked by starting over at a. This distinction matters for adaptive audits where a recent error triggers a retrospective look at a short window.

**Exercise 63.3 · Restrict a trace.** Given legality on a prefix concatenated with a window, show that the prefix is legal and that the window is legal starting at the state reached by that prefix.

**Solution.** Induct on the prefix. At an empty prefix keep the full hypothesis for the window. At a head, separate its legality and use the induction property with the updated state. Reattach the first condition to obtain legality of the original prefix.
-/

theorem cpCut (a d z : Int) (us vs : List Bool)
    (h : CpTrace a d z (us ++ vs)) :
    CpTrace a d z us ∧ CpTrace a d (cpRun a d z us) vs := by
  induction us generalizing z with
  | nil => exact ⟨True.intro,h⟩
  | cons e us ih =>
    rw [List.cons_append,CpTrace] at h
    obtain ⟨p,q⟩ := ih _ h.2
    rw [CpTrace]
    exact ⟨⟨h.1,p⟩,q⟩

/-!

**Exercise 63.4 · A later window.** Starting at a with zero at most a at most d, suppose a prefix and a subsequent window together form a legal history. Prove that the discrepancy on the window alone lies between −2d and 2d.

**Solution.** Apply the cut lemma. The prefix ends inside the band, and running the window from that state also ends inside the band. The difference of any two such states lies within the width of the band in both directions. The balance identity on the window gives the result.
-/

theorem cpWindow (a d : Int) (us vs : List Bool)
    (ha : 0 ≤ a) (hd : a ≤ d) (h : CpTrace a d a (us ++ vs)) :
    -(2*d) ≤ cpGap a d vs ∧ cpGap a d vs ≤ 2*d := by
  obtain ⟨p,q⟩ := cpCut a d a us vs h
  have u := cpStays a d a us ha hd (by unfold CpBand; omega) p
  have v := cpStays a d _ vs ha hd u q
  have m := cpBalance a d (cpRun a d a us) vs
  unfold CpBand at u v
  omega

/-!
# 64. A controller that enforces its own assumptions

An implication about legal traces is useful only if we can construct such a trace. Suppose a scoring system supplies an integer rank for each possible label at a round. Use the following inclusion test. When the state is nonpositive include every label. At or above d exclude every label. Otherwise exclude a proposed label precisely when its rank is at most the state. We use an integer threshold and allow the ranks to be on a discrete scale.

**Figure 64 · Forced corrections.** For the constant rank three, the state rises twice and falls after a forced miss. The next three rounds repeat the same pattern.

After the label is revealed, look up its rank. The remainder of the computation needs only these true-label ranks in temporal order. No knowledge of the next rank is needed to choose the present threshold. The type below is a replay interface. Supplying recorded ranks for an audit is different from using the true label to produce ranks during prediction.
-/

def cpFlag (d z r : Int) : Bool :=
  decide (0 < z ∧ (d ≤ z ∨ r ≤ z))

def cpReplay (a d : Int) : Int → List Int → List Bool
  | _, [] => []
  | z, r :: rs =>
    let e := cpFlag d z r
    e :: cpReplay a d (cpStep a d z e) rs

/-!

**Lemma 64.1 · Extreme ranks cannot break legality.** For positive scale, every state and every supplied rank, the computed miss flag satisfies both extreme-state conditions.

**Proof.** At a nonpositive state the positive-state test fails. At a state at least the positive scale, positivity holds and the first disjunct is already true. No comparison between the rank and the scale is needed.
-/

theorem cpFlagLegal (d z r : Int) (hd : 0 < d) :
    CpLegal d z (cpFlag d z r) := by
  unfold CpLegal cpFlag
  constructor
  · intro h
    simp [Int.not_lt_of_ge h]
  · intro h
    simp [h,Int.lt_of_lt_of_le hd h]

/-!

**Theorem 64.2 · Certified replay.** For positive d and arbitrary a, state and rank list, the replay produces a legal history with the same length as the rank list.

**Proof.** Use induction on the rank list, generalizing the state. The empty case is immediate. A head rank produces a legal flag by the lemma. Run the induction hypothesis at the updated state to obtain legality and length preservation for the tail. Attach the flag and increase each length by one.
-/

theorem cpReplayOk (a d z : Int) (rs : List Int) (hd : 0 < d) :
    CpTrace a d z (cpReplay a d z rs) ∧
    (cpReplay a d z rs).length = rs.length := by
  induction rs generalizing z with
  | nil => exact ⟨True.intro,rfl⟩
  | cons r rs ih =>
    obtain ⟨h,e⟩ := ih (cpStep a d z (cpFlag d z r))
    simp only [cpReplay,CpTrace,List.length_cons]
    exact ⟨⟨cpFlagLegal d z r hd,h⟩,congrArg Nat.succ e⟩

/-!
## A claim that does not mention legality

A user of the next guarantee supplies ranks and a target. The conclusion counts failures of the executed policy. There is no longer a hypothesis about a successful separate check of every step. This is a useful endpoint for a formal development because an omitted update in the replay would affect the very expression being bounded.

**Exercise 64.3 · A feedback guarantee for arbitrary inputs.** Let d be positive and zero at most a at most d. Start at a. Show that d times the replay miss count minus a times the number of input ranks lies between −d and d.

**Solution.** Apply the initial-window guarantee to the sequence of computed flags, using replay legality. Expand the discrepancy and use the length equality to express the bound in terms of the original input list.
-/

theorem cpFeedback (a d : Int) (rs : List Int)
    (hd : 0 < d) (ha : 0 ≤ a) (h : a ≤ d) :
    let z := d * cpCount (cpReplay a d a rs) -
      a * Int.ofNat rs.length
    (-d ≤ z ∧ z ≤ d) := by
  obtain ⟨e,l⟩ := cpReplayOk a d a rs hd
  have k := cpInitial a d _ ha h e
  unfold cpGap at k
  rw [l] at k
  exact k

/-!

**Exercise 64.4 · Constant evidence, different actions.** With a = 1, d = 3 and six true-label ranks all equal to three, compute the flags and the final state starting at one.

**Solution.** Two hits raise the state to three. The next flag is a forced miss and reduces the state to one. The three-round pattern then repeats. Even a favorable stream can trigger empty prediction sets because the controller targets the frequency from both sides.
-/

theorem cpConstant :
    let es := cpReplay 1 3 1 [3,3,3,3,3,3]
    es = [false,false,true,false,false,true] ∧
    cpRun 1 3 1 es = 1 := by
  decide

/-!
# 65. A sharp defect experiment

Can we eliminate the defect charge once every selected parameter is obtained by the same search algorithm? To investigate, build a two-row experiment that forces different returns from an identical grid. Each row should be cheap at the parameter selected by the opposite row. Yet the held-out row should be expensive at its own selection. This is a small design problem with competing requirements.

**Figure 65 · Selecting the diagonal.** The two selected entries are boxed. Each column costs one with unit weights, but the selected cost is two.

Take two Boolean indices. Give the false row loss one at parameter zero and zero at all positive parameters. Give the true row the opposite values. Their common cap is one. During a trial delete the query row and scan settings zero and one, in that order. Begin with unit weights and budget one. Keep separate ledgers for the full column cost and the actual selected cost. Confusing these ledgers would hide the phenomenon we want to study.
-/

def cpLab (i : Bool) (t : Nat) : Nat :=
  if i then (if t = 0 then 0 else 1)
  else (if t = 0 then 1 else 0)

def cpLabD (i : Bool) : Nat := if i then 1 else 0
def cpLabT (i : Bool) : Nat := if i then 1 else 0

def cpLabSearch (k : Nat) (i : Bool) :=
  cpFind (cpReserve [!i] (fun _ => k) cpLab i 1) k [0,1]

/-!

**Lemma 65.1 · One broken row.** The loss table on the two indices satisfies the pairwise defect condition with zero defect on false and one on true. It fails the nonincreasing row condition.

**Proof.** On false, an increase in the parameter can turn off the loss but cannot turn it back on. On true, one unit is enough for every excursion since the loss is binary. For failure of monotonicity compare zero with one on the true row. The first statement covers all natural parameters, including those absent from the grid.
-/

theorem cpLabDefect :
    CpAlmost [false,true] cpLab cpLabD ∧
    ¬CpFalls [false,true] cpLab := by
  constructor
  · intro i _ a b hab
    cases i <;> simp [cpLab,cpLabD] <;>
      split <;> split <;> omega
  · intro h
    have e := h true (by simp) 0 1 (by decide)
    exact absurd e (by decide)

/-!
## Scale the experiment

Now give both tickets weight k and use the same k as budget. A search that spends k on the cap has nothing left for observed loss. A positive k ensures that observing one unit of loss on the other row breaks feasibility. This is the reason to keep the positivity hypothesis in the next theorem.

**Theorem 65.2 · The complete charge is spent.** For any positive k, both reserve searches return the prescribed settings, zero for false and one for true. The selected cost is twice k and the defect charge is k, so the cost equals the budget plus the charge.

**Proof.** With false held out, the observed true row costs zero at zero. The first trial succeeds. With true held out, the false row costs one at zero and zero at one. The two reserve costs are 2k and k, forcing the second setting. Each deleted row incurs loss one on its return. Their total charge for excursions comes entirely from the true row.
-/

theorem cpLabSharp (k : Nat) (hk : 0 < k) :
    let xs := [false,true]
    let w := fun _ : Bool => k
    (∀ i, cpLabSearch k i = some (cpLabT i)) ∧
    cpDiag xs w cpLab cpLabT = 2*k ∧
    cpCharge xs w cpLabD = k ∧
    cpDiag xs w cpLab cpLabT = k + cpCharge xs w cpLabD := by
  have e : ¬ k+k ≤ k := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    cases i <;> simp [cpLabSearch,cpFind,cpReserve,cpRisk,
      cpTotal,cpMass,cpLab,cpLabT,e]
  · simp [cpDiag,cpTotal,cpMass,cpLab,cpLabT,Nat.two_mul]
  · simp [cpCharge,cpTotal,cpMass,cpLabD]
  · simp [cpDiag,cpCharge,cpTotal,cpMass,cpLab,cpLabD,cpLabT]

/-!

**Exercise 65.3 · Inspect the unseen charges.** For all natural k show that the full column cost at every natural setting is k. Also verify that the cap one bounds the actual loss on both rows for every setting.

**Solution.** Split at setting zero. At zero only the false row contributes, and at any positive setting only the true row contributes. In either case that contribution is k. All entries are zero or one. These checks rule out a column overrun or an understated cap as the explanation of the diagonal failure.
-/

theorem cpLabColumns (k t : Nat) :
    cpRisk [false,true] (fun _ => k) cpLab t = k ∧
    ∀ i, cpLab i t ≤ 1 := by
  constructor
  · by_cases h : t = 0 <;> simp [cpRisk,cpTotal,cpMass,cpLab,h]
  · intro i
    cases i <;> by_cases h : t = 0 <;> simp [cpLab,h]

/-!
## A reproducible audit

Run reproduce.py from the Experiment directory with Python 3.10 or newer. The saved results.json includes the trials for both deletions with several weights, a direct census of rank tests on small tables and a replay of feedback. The program enumerates the two column costs independently of the search. Its trace records failed trials as well as the returned parameters.

For a research seminar, modify the admissible grids and the rule for breaking ties in the search. Ask whether an error allowance smaller than the full sum of row defects can be justified when the columns share additional structure. A proposed improvement should state a restriction that rules out the family in this chapter. The enumeration is an experiment. The formal result quantifies over every positive integer scale.

**Exercise 65.4 · Remove positivity.** At scale zero compute the two returned settings. Check that the prescribed choice for true now differs from its actual return.

**Solution.** The reserve and calibration contributions both vanish at the first trial for either deletion. Both searches therefore return zero. The table of prescribed settings still assigns one to true. A coincidence of aggregate zero costs would be an inadequate test of this boundary case.
-/

theorem cpLabZero :
    cpLabSearch 0 false = some 0 ∧ cpLabSearch 0 true = some 0 ∧
    cpLabSearch 0 true ≠ some (cpLabT true) := by
  decide

/-!
# 66. Reading guide and subject index

A productive way to read a learning theorem is to make a small drawing with one box for each choice. Write above each box who controls it. Draw an arrow from one choice to another when the first is visible to the agent making the second. A change of arrows can make a valid result inapplicable even when the variables, loss and algorithm have the same names.

The papers here extend the questions studied in this volume. Each entry proposes a comparison to make while reading. The external papers are research context. Their full results have distinct assumptions and are outside the formal claims of this book.

## Statistical learning and the cost of choice

For Chapters 1–7, compare the finite catalogue analysis with [Vapnik and Chervonenkis on uniform convergence](https://doi.org/10.1137/1116025). Identify the objects over which a supremum is taken and the random objects that determine the empirical counts. In the proof of Chapter 7, look for a place where identical predictions can be counted more than once. What would have to be controlled to make the price depend on prediction patterns?

For Chapters 8–11 compare [Blumer, Ehrenfeucht, Haussler and Warmuth on short descriptions](https://www.sciencedirect.com/science/article/pii/0020019087901141) with the finite message experiment. Write down exactly how the decoder obtains its side information. If an archive was chosen after inspecting validation labels, a record of its size alone need not describe the information available to the decoder.

For Chapters 12–15 start with the squared centered sum and identify the terms involving two different draws. Make a second derivation with two identical draws. Then locate the exact dependency on the product experiment in the first derivation. Use the final binary estimate to separate the catalogue size, number of draws, tolerance and exceptional fraction.

## Adaptive learning

Read [Littlestone on learning from mistakes](https://ai.stanford.edu/~pabbeel/depth_qual/littlestone1988.pdf) with Chapters 16–22. A labeled branch of a mistake tree is an instruction for producing the next observation after a prediction has been seen. Compare a witness for one complete branch with a single witness that would have to work on every branch. List the order of the corresponding existential and universal quantifiers.

For Chapters 23–24 compare [Littlestone and Warmuth on weighted majority](https://www.sciencedirect.com/science/article/pii/S0890540184710091). Inspect the effect of a correct vote on absolute weight and on the ratio of two weights. Check how an integer implementation handles a long sequence of disagreeing labels.

For Chapters 25–30 read [Zinkevich on online convex programming](https://www.cs.cmu.edu/~maz/publications/techconvex.pdf) and [Mohri and Rostamizadeh on perceptron mistake bounds](https://arxiv.org/abs/1305.0208). In the first comparison locate the comparator in the squared-distance potential. In the second locate it in the progress estimate. Check the treatment of ties at score zero and decide which rounds are charged in an exception term.

## Expressive power, symmetry and attention

For Chapters 31–38 use [Arora and collaborators on rectifier networks](https://arxiv.org/abs/1611.01491) as a starting point. The integer localization result of Chapter 32 is an exact table representation on a discrete domain. To compare it with a result on a continuous domain, first state what must happen between sample locations. Compare a worst-case variation bound with a certificate computed for one interval.

For Chapters 39–41 read [Deep Sets](https://arxiv.org/abs/1703.06114) by Zaheer and collaborators. What is the type of the feature used to record a complete histogram? When the alphabet is infinite, a representation by a function on the alphabet and an embedding in a fixed number of coordinates have different storage requirements. Trace this issue through the factorization in Chapter 40.

For Chapters 42–45 compare [Attention Is All You Need](https://arxiv.org/abs/1706.03762) by Vaswani and collaborators with the [linear attention construction of Katharopoulos and collaborators](https://arxiv.org/abs/2006.16236). Identify the point at which the kernel is chosen. Separate the identity for a factored kernel from the modeling decision to use that kernel. Look for the mass in each implementation, including the point at which a division would be made.

## Conformal prediction under changing laws

For Chapters 46–52 begin with [Tibshirani, Barber, Candès and Ramdas on covariate shift](https://arxiv.org/abs/1904.06019). The formal finite experiment gives the law of the hidden ticket directly. In an application with separate training and test distributions one has to derive an appropriate conditional law. Identify the likelihood ratio and record which quantities have to be known for the query before its label is revealed.

For Chapters 53–57 read [Barber, Candès, Ramdas and Tibshirani on prediction beyond exchangeability](https://arxiv.org/abs/2202.13415). Distinguish a correction for an event under two fixed measures from a bound comparing two data-generating mechanisms. Which parts of the procedure could change if two observations were swapped?

Two recent preprints suggest complementary seminar problems. [Pournaderi on training-conditional coverage under covariate shift](https://arxiv.org/abs/2609.33456) asks how coverage behaves conditional on the calibration data. [Zhou, Zhang, Tao and Yang on assessing conditional coverage](https://arxiv.org/abs/2603.27189) studies evaluation and selection. Compare the conditioning information in the two questions. A useful first step is to repeat the two-ticket experiment in Chapter 50 and specify precisely which information remains random in each report.

For Chapters 58–61 and 65 read [Conformal Risk Control](https://arxiv.org/abs/2208.02814) by Angelopoulos, Bates, Fisch, Lei and Schuster. Translate the reserve into the units used in the paper. Distinguish the control of an expected loss from control of a probability of exceeding a proposed loss. To study sensitivity to a failure of monotonicity, begin with the two opposed rows in Chapter 65 and try to replace the uniform row defect by a quantity evaluated only on a reachable parameter range.

For Chapters 62–64 read [Gibbs and Candès on adaptive conformal inference](https://arxiv.org/abs/2106.00170). In the finite feedback argument, separate the exact accounting equation, the extreme actions and the conclusion about a window. Identify the point where an application that forbids empty prediction sets would need a new argument. A model of service quality might penalize the size of each returned set along with its coverage.

## Three routes through the code

For a first proof audit begin with cpPivot and cpBound. Read the induction hypothesis aloud. Mark the places where a witness must be a member of the list. Then read cpAgree and cpCoverage to see how a test on a complete table becomes a procedure using calibration examples and a query label.

For an audit of numerical assumptions use the binary rate in Chapter 15, the weighted advice bound in Chapter 24 and the integer attention computations in Chapter 42. Make a list of sign conditions, cleared denominators and bounded quantities. Check where a natural difference is deliberately truncated. A port to machine integers would require a separate analysis of intermediate sizes.

For a research extension follow cpPaid, cpControl, cpFound, cpDefect and cpComputed. The search is finite, the cost uses the actual deleted list and the defect hypothesis quantifies over every ordered pair of parameter values. Restrict the permitted pair comparisons to a proposed family of grids and ask which step of the pivot argument needs the full hypothesis.

## Subject index by chapter

**A–C.** Adaptive opponent, 17 and 21. Archive, 11. Attention, 42–45. Bayes decision, 2–3. Calibration, 4, 32 and 51–54. Causal state, 45. Cauchy–Schwarz inequality, 28. Centering, 12–14. Compression, 11. Conditional guarantees, 50 and 53–54. Conformal prediction, 46–65. Counterexamples, 11, 17, 33, 47, 50, 53, 57–58 and 65.

**D–H.** Defect, 61 and 65. Deletion, 51–52 and 59. Distribution shift, 55–56. Empirical minimization, 5–6 and 15. Equivariance, 41–43. Error budget, 7, 20, 48–49 and 59. Expert advice, 18–24. Feedback, 62–64. Forecasts, 4. Groupwise validity, 53–54. Hidden index, 46 and 50–52. Histograms, 39–40.

**I–P.** Inclusion, 46 and 48. Interpolation, 32. Interval bounds, 38. Invariance, 39–40. Kernel factorization, 44. Label sets, 52 and 57. Margin, 29–30 and 37. Mass, 1, 42 and 46. Mistake tree, 21–22. Monotone loss, 58–61. Network expressions, 34–36. Online linear loss, 25–26. Perceptron, 29–30. Permutation, 39–43 and 51. Pivot, 47–48, 59 and 61.

**Q–Z.** Rank, 47–52. Rectifier, 31–38. Regret, 25–26. Reserve, 59–61. Robustness, 35–38 and 55–56. Sample space, 8–10. Search, 60 and 65. Second moment, 12–15. Selection, 5–7, 10 and 57. Streaming, 45 and 62–64. Ties, 2, 19, 37 and 47–49. Uniform deviation, 6–7 and 14–15. Validation, 11. Version space, 18–20. Weighted majority, 23–24. Window discrepancy, 63.
-/

end X13
