import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace CausalInference

/-!
# Causal Inference

**Interventions, identification and robust decisions**

Two groups differ. Can a decision maker recover what would happen if everyone changed treatment? Work from the cells that were observed to the range of compatible worlds. Then compare actions that remain defensible across those worlds.

## A route through the proofs

The catalogue preparation is P7. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. A comparison and its missing cells

## Two quantities behind one difference

Suppose that a training program reports an examination pass rate of three fifths among entrants. Among eligible nonparticipants, two fifths passed the same examination. The program director wants to know whether universal enrollment would improve the pass rate relative to keeping everyone out. The observed gap is a fifth. Which additional quantities would settle the director's question?

Fix the eligible population before recruitment. Write $`A=1` for enrollment and $`A=0` for nonparticipation. For each person specify two potential responses $`Y(1)` and $`Y(0)` under well-defined versions of the two regimes. This description rules out spillovers if the response depends only on one's own enrollment. Consistency means that the recorded response equals $`Y(A)`. These requirements concern the design of the question. Neither can be checked by arithmetic on the two reported rates.

In one baseline stratum let $`e` be the fraction enrolled. The factual means are $`a`, the mean of $`Y(1)` among entrants, and $`b`, the mean of $`Y(0)` among nonparticipants. The missing means are $`u`, the mean of $`Y(1)` among nonparticipants, and $`v`, the mean of $`Y(0)` among entrants. Think of a two-by-two table with rows indexed by actual enrollment and columns indexed by intervention. We see its diagonal. The model completed by $`u,v` gives the following average treatment effect.

$$`D(e,a,b,u,v)=e(a-v)+(1-e)(u-b).`
-/

noncomputable def effect (e a b u v : ℝ) : ℝ :=
  e * (a - v) + (1 - e) * (u - b)

/-!
The definition averages individual contrasts within the two rows and then mixes rows in their original proportions. At a zero-mass row, symbols for that row can be assigned arbitrary values. For an average contrast across interventions, a missing intervention for the positive-mass row still matters. No joint distribution of the two outcomes is required to define this mean contrast.

## A balance equation

The selection identity expresses the error of the factual contrast in terms of two discrepancies.

$$`D-(a-b)=(1-e)(u-a)-e(v-b).`

To prove it, subtract $`a-b` from the weighted row contrasts. The coefficient of $`a` becomes $`e-1`, and the coefficient of $`b` becomes $`e`. Pair these terms with the missing means. The two weights have a memorable interpretation. A missing response can change the answer in proportion to the share of people whose response it represents.
-/

theorem selection_identity (e a b u v : ℝ) :
    effect e a b u v - (a - b) =
      (1 - e) * (u - a) - e * (v - b) := by
  unfold effect
  ring

/-!
Under mean exchangeability, the mean of each potential response is the same in the two enrollment groups. Here that assumption reads $`u=a` and $`v=b`. Both discrepancies vanish, giving identification by the factual contrast. This condition concerns each potential response separately. The proof never assumes independence between the two potential responses.
-/

theorem mean_identification (e a b u v : ℝ) (hu : u = a) (hv : v = b) :
    effect e a b u v = a - b := by
  rw [hu, hv]
  unfold effect
  ring

/-!
Conversely, when can the factual contrast be correct? The selection identity shows that equality is equivalent to balance of the two weighted discrepancies. Move the second discrepancy to the other side of zero. This is a weaker restriction than requiring both discrepancies to vanish.
-/

theorem cancellation_iff (e a b u v : ℝ) :
    effect e a b u v = a - b ↔
      (1 - e) * (u - a) = e * (v - b) := by
  rw [← sub_eq_zero, selection_identity, sub_eq_zero]

/-!
## Solved problem on cancellation

Take $`e=1/2`, $`a=3/5`, $`b=2/5`. Can both missing means differ from the corresponding factual means, yet the factual gap remain correct? Increase both by one fifth, giving $`u=4/5` and $`v=3/5`. Each weighted discrepancy equals one tenth. They cancel, and the effect remains a fifth. An accurate answer on one contrast cannot establish the exchangeability condition used to derive it.
-/

theorem cancellation_witness :
    effect (1/2) (3/5) (2/5) (4/5) (3/5) = 3/5 - 2/5 ∧
      (4/5 : ℝ) ≠ 3/5 ∧ (3/5 : ℝ) ≠ 2/5 := by
  norm_num [effect]

/-!
Now hold the entire observed binary table fixed. Fill the missing entries first with $`(0,1)` and then with $`(1,0)`. The first pair gives row contrasts $`-2/5` and $`-2/5`. The second gives $`3/5` and $`3/5`. Opposite policy recommendations fit the same observed table. This proves failure of point identification in the unrestricted completion model.
-/

theorem indistinguishable_examples :
    effect (1/2) (3/5) (2/5) 0 1 = -2/5 ∧
      effect (1/2) (3/5) (2/5) 1 0 = 3/5 := by
  norm_num [effect]

/-!
# 2. Standardization and a reversal of sign

## Whose population supplies the weights?

A director comparing two campuses may have entrants disproportionately drawn from the campus where the examination is harder. Write $`X` for a finite baseline partition fixed before enrollment, and $`w_i` for the target share in stratum $`i`. The operator below is defined even for signed weights. Whenever it represents a population mean we require nonnegative weights summing to one.

$$`M_w(f)=\sum_{i\in X}w_i f_i.`
-/

noncomputable def avg {X : Type*} [Fintype X] (w f : X → ℝ) : ℝ :=
  ∑ i, w i * f i

/-!
Three elementary facts will carry the identification and uncertainty arguments. First, the mean of a contrast is the contrast of means. Distribute each $`w_i` over subtraction and separate the sums. The weights must be the same on both sides.
-/

theorem avg_diff {X : Type*} [Fintype X] (w f g : X → ℝ) :
    avg w (fun i => f i - g i) = avg w f - avg w g := by
  simp only [avg, mul_sub, sum_sub_distrib]

/-!
Second, under nonnegative weights a pointwise upper bound survives averaging. Multiply the bound at each index by the corresponding weight, which preserves order, and sum the inequalities. Normalization plays no role here.
-/

theorem avg_order {X : Type*} [Fintype X] (w f g : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) :
    avg w f ≤ avg w g := by
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

/-!
Third, a constant survives averaging if the weights sum to one. Factor the constant out of the sum and replace the remaining weight sum by one. Without this premise a total can be mistaken for a mean.
-/

theorem avg_constant {X : Type*} [Fintype X] (w : X → ℝ) (c : ℝ)
    (hw : ∑ i, w i = 1) : avg w (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul, hw, one_mul]

/-!
## Deriving a completion table from individual records

The adjustment argument starts with four cell means. Can these means really stand in for the average of individual effects? Index the eligible people in a stratum by a finite set. Let $`h_i` be their population shares and $`A_i` their recorded enrollment indicators. For any response vector $`Y`, let $`T_a(Y)` denote the sum of $`h_iY_i` over the people with recorded action $`a`. These are contributions to a population total. No division by the mass of a group has occurred.
-/

noncomputable def armTotal {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (arm : Bool) (Y : I → ℝ) : ℝ :=
  ∑ i, h i * (if A i = arm then Y i else 0)

/-!
Every person appears in exactly one arm. Distribute the sum over the two arms and check the two values of the Boolean indicator. Consequently $`T_1(Y)+T_0(Y)=M_h(Y)` for every response vector, including an unobserved potential response.
-/

theorem partition_records {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (Y : I → ℝ) :
    armTotal h A true Y + armTotal h A false Y = avg h Y := by
  unfold armTotal avg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases A i <;> simp

/-!
Applying the partition to the constant one proves that if the enrolled share is $`e` then the other share is $`1-e`. The conclusion needs normalization of $`h`. The partition alone did not.
-/

theorem complement_share {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (hs : ∑ i, h i = 1) :
    armTotal h A false (fun _ => 1) = 1 - armTotal h A true (fun _ => 1) := by
  have hp := partition_records h A (fun _ => 1)
  rw [avg_constant h 1 hs] at hp
  linarith

/-!
Write the two potential responses as $`Y_1,Y_0`. A table represents these responses when its four entries multiplied by their row masses give the corresponding arm totals. This formulation remains meaningful even on an empty row. Subtract the partition for $`Y_0` from that for $`Y_1` and substitute the four totals. The result is exactly the original completion functional.
-/

theorem individual_effect {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (Y₁ Y₀ : I → ℝ) (e a b u v : ℝ)
    (ha : armTotal h A true Y₁ = e*a)
    (hb : armTotal h A false Y₀ = (1-e)*b)
    (hu : armTotal h A false Y₁ = (1-e)*u)
    (hv : armTotal h A true Y₀ = e*v) :
    avg h (fun i => Y₁ i - Y₀ i) = effect e a b u v := by
  rw [avg_diff, ← partition_records h A Y₁, ← partition_records h A Y₀,
    ha, hb, hu, hv]
  unfold effect
  ring

/-!
Consistency equates the recorded response $`Y_i` with the potential response corresponding to $`A_i`. It follows that the observed total in each arm equals the matching potential-response total. At an enrolled record the control contribution vanishes and the treated contribution is factual. At a nonparticipant record their roles interchange.
-/

theorem factual_totals {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (Y Y₁ Y₀ : I → ℝ)
    (hc : ∀ i, Y i = if A i then Y₁ i else Y₀ i) :
    armTotal h A true Y = armTotal h A true Y₁ ∧
    armTotal h A false Y = armTotal h A false Y₀ := by
  constructor <;> unfold armTotal <;> apply sum_congr rfl <;>
    intro i _ <;> cases hi : A i <;> simp [hc, hi]

/-!
## The adjustment formula

Let every symbol of the completion table depend on $`i`. The target effect is $`M_w(D)`. Assume mean exchangeability in every stratum carrying positive target mass. For each such stratum, the previous chapter replaces $`D_i` by $`a_i-b_i`. In the remaining strata multiplication by zero makes both sides vanish. Summing and using linearity proves

$$`M_w(D)=M_w(a)-M_w(b).`
-/

theorem standardized {X : Type*} [Fintype X] (w e a b u v : X → ℝ)
    (hu : ∀ i, w i ≠ 0 → u i = a i)
    (hv : ∀ i, w i ≠ 0 → v i = b i) :
    avg w (fun i => effect (e i) (a i) (b i) (u i) (v i)) =
      avg w a - avg w b := by
  rw [← avg_diff]
  unfold avg
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases h : w i = 0
  · simp [h]
  · rw [mean_identification _ _ _ _ _ (hu i h) (hv i h)]

/-!
The formal hypothesis uses nonzero weight, so it also supports some algebraic uses with signed weights. For empirical identification of the right side one must be able to observe both factual means wherever the target places mass. If the target is a different population, sharing the conditional response functions is an extra scientific assumption.

## Diagnosing imbalance

Consider two strata with shares $`p,1-p`, enrollment rates $`e,f`, and treated response means $`a,b`. Here $`b` denotes the second stratum's treated response. The difference between the enrolled response total per eligible person and the enrollment fraction times the standardized treated mean is

$$`pe a+(1-p)fb-[pe+(1-p)f][pa+(1-p)b].`

Expand the product. The mixed terms carry the factor $`p(1-p)`, and the two remaining terms carry the same factor after cancellation. The resulting expression is $`p(1-p)(e-f)(a-b)`. Thus the direction of selection depends on the relative ordering of enrollment rates and responses. To turn this discrepancy of totals into one of means, an analyst must account for the enrolled fraction.
-/

theorem confounding_factorization (p e f a b : ℝ) :
    p * e * a + (1-p) * f * b -
      (p * e + (1-p) * f) * (p * a + (1-p) * b) =
    p * (1-p) * (e-f) * (a-b) := by
  ring

/-!
## Solved problem on a reversal

Two campuses have equal populations. Their treated and control pass rates are $`(0.9,0.8)` and $`(0.3,0.2)`. Each within-campus gain is positive. The shares of the first campus among entrants and nonparticipants are $`0.1` and $`0.9` respectively. Determine the signs of the pooled and standardized comparisons.

The entrant mixture weights the first treated rate by one tenth and the second by nine tenths. For controls the shares swap. The pooled rates are $`0.36` and $`0.74`, so the pooled contrast is negative. Averaging the two within-campus gaps with the common population weights gives $`0.1`. The calculation isolates the reversal. Its interpretation as a causal gain still requires the conditions of the adjustment formula.
-/

theorem reversal :
    (9/10 : ℝ) > 8/10 ∧ (3/10 : ℝ) > 2/10 ∧
    (1/10 : ℝ) * (9/10) + (9/10) * (3/10) <
      (9/10) * (8/10) + (1/10) * (2/10) ∧
    (1/2 : ℝ) * (9/10 - 8/10) + (1/2) * (3/10 - 2/10) = 1/10 := by
  norm_num

/-!
For a numerical check, the two pooled values are $`9/25` and $`37/50`. Their difference is $`-19/50`. The following calculation checks all three numbers with exact fractions, independently of the sign comparison.
-/

theorem reversal_totals :
    let a : ℝ := 1/10 * (9/10) + 9/10 * (3/10)
    let b : ℝ := 9/10 * (8/10) + 1/10 * (2/10)
    a = 9/25 ∧ b = 37/50 ∧ a-b = -19/50 := by
  norm_num

/-!
# 3. Sharp bounds by constructive completion

## Why a pair of inequalities is insufficient

When mean exchangeability is doubtful, a useful estimand can be a set. Fix $`e,a,b` and allow each missing mean to range independently over $`[0,1]`. The identified set in this mean model consists of every effect realized by some allowed pair. There are two obligations. A proposed interval must contain every realization, and every point in it must have a witness. The second obligation is called sharpness.

Use outcomes scaled to the unit interval. Define the lower candidate by filling every missing treated mean with zero and every missing untreated mean with one.

$$`L=D(e,a,b,0,1).`
-/

noncomputable def floorATE (e a b : ℝ) : ℝ := effect e a b 0 1

/-!
Assume $`0\le e\le1`. Subtracting $`L` from a completed effect leaves $`(1-e)u+e(1-v)`, a sum of nonnegative terms. Subtracting the completed effect from $`L+1` leaves $`(1-e)(1-u)+ev`, again nonnegative. This gives an outer interval of width one. The bound uses only constraints on the missing entries. Restrictions on the factual entries are relevant to interpretation but unnecessary for these inequalities.
-/

theorem box_bounds (e a b u v : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    floorATE e a b ≤ effect e a b u v ∧
    effect e a b u v ≤ floorATE e a b + 1 := by
  unfold floorATE effect
  constructor
  · linarith [mul_nonneg he (sub_nonneg.mpr hv'),
      mul_nonneg (sub_nonneg.mpr he') hu]
  · linarith [mul_nonneg he hv,
      mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hu')]

/-!
## Walking the whole interval

A useful choice of witnesses avoids division by the treatment fraction. For $`0\le t\le1` put $`u=t` and $`v=1-t`. Then the effect exceeds $`L` by $`(1-e)t+et=t`. This path works even if an enrollment row is empty.
-/

theorem completion_path (e a b t : ℝ) :
    effect e a b t (1-t) = floorATE e a b + t := by
  unfold floorATE effect
  ring

/-!
To realize any proposed $`d` between $`L` and $`L+1`, take $`t=d-L`. Both $`t` and $`1-t` lie in the unit interval. The path identity gives the desired effect. Together with the outer bounds this proves an equivalence between membership in a closed interval and existence of a feasible completion.
-/

theorem sharp_interval (e a b d : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    (∃ u v, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
       effect e a b u v = d) ↔
      floorATE e a b ≤ d ∧ d ≤ floorATE e a b + 1 := by
  constructor
  · rintro ⟨u, v, hu, hu', hv, hv', rfl⟩
    exact box_bounds e a b u v he he' hu hu' hv hv'
  · rintro ⟨hd, hd'⟩
    refine ⟨d - floorATE e a b, 1 - (d - floorATE e a b),
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    rw [completion_path]
    ring

/-!
The scope of this assertion is worth specifying carefully. We use real-valued means and unrestricted completions. For a fixed small population of binary outcomes, attainable fractions may live on a lattice. A constraint coupling the missing entries can also invalidate this path. Sharpness belongs to a model.

## Solved problem on simultaneous attainment

Suppose a survey supplies many strata, normalized nonnegative weights, and possibly different enrollment rates. A colleague proposes optimizing the unknown effects stratum by stratum and adding the endpoints. Does this procedure leave gaps between the endpoints?

Let $`L_i` denote the lower candidate in stratum $`i`. By the order property of the weighted mean, every population effect lies between $`M_w(L)` and $`M_w(L)+1`. For the reverse inclusion set $`t=d-M_w(L)` and use the same completion $`(t,1-t)` in every stratum. The resulting population effect is $`M_w(L)+M_w(t)=d`. Normalization is exactly what makes one common displacement sufficient. The theorem permits arbitrary finite indexing types and imposes no common enrollment rate.
-/

theorem sharp_population {X : Type*} [Fintype X] (w e a b : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∀ i, 0 ≤ e i) (he' : ∀ i, e i ≤ 1) (d : ℝ) :
    (∃ u v : X → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1 ∧ 0 ≤ v i ∧ v i ≤ 1) ∧
      avg w (fun i => effect (e i) (a i) (b i) (u i) (v i)) = d) ↔
    let L := avg w (fun i => floorATE (e i) (a i) (b i))
    L ≤ d ∧ d ≤ L + 1 := by
  let l := fun i => floorATE (e i) (a i) (b i)
  change _ ↔ avg w l ≤ d ∧ d ≤ avg w l + 1
  constructor
  · rintro ⟨u, v, hb, rfl⟩
    have h i := box_bounds (e i) (a i) (b i) (u i) (v i) (he i) (he' i)
      (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2
    refine ⟨avg_order w l _ hw (fun i => (h i).1), ?_⟩
    apply le_trans (avg_order w _ (fun i => l i + 1) hw (fun i => (h i).2))
    simp only [avg, mul_add, sum_add_distrib, mul_one, hs, le_refl]
  · rintro ⟨hd, hd'⟩
    let t := d - avg w l
    refine ⟨fun _ => t, fun _ => 1 - t, ?_, ?_⟩
    · intro i
      dsimp [t]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · calc
        _ = avg w l + avg w (fun _ => t) := by
          simp only [avg, completion_path, mul_add, sum_add_distrib, l]
        _ = d := by rw [avg_constant w t hs]; unfold t; ring

/-!
In research on partial identification, this construction suggests a diagnostic. Write down a proposed constraint such as a fixed total of missing treated outcomes. Test whether the common displacement path stays feasible. If it fails, the outer inequalities may still hold while the inner witness needs an entirely different argument.

# 4. Sensitivity and decisions that survive bias

## Replacing equality by a budget

A subject-matter argument might bound differences between groups under the same intervention without claiming perfect equality. Suppose $`|u-a|\le r` and $`|v-b|\le s`. Keep the two budgets distinct. Applicants who decline the program may have especially uncertain outcomes under enrollment even when the outcomes of entrants without training are fairly predictable.

Define a radius centered at the factual contrast.

$$`R=(1-e)r+es.`
-/

noncomputable def radius (e r s : ℝ) : ℝ := (1-e)*r + e*s

/-!
Apply the selection identity and bound the absolute value of a difference by the sum of absolute values. Pull the nonnegative enrollment shares outside the absolute values. The budgets then give $`|D-(a-b)|\le R`. In a nearly universal program, uncertainty about the untreated outcomes of entrants carries almost the entire burden.
-/

theorem sensitivity (e a b u v r s : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : |u-a| ≤ r) (hv : |v-b| ≤ s) :
    |effect e a b u v - (a-b)| ≤ radius e r s := by
  rw [selection_identity]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr he'), abs_of_nonneg he]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he'))
    (mul_le_mul_of_nonneg_left hv he)

/-!
## The signs of worst-case departures

For the largest effect use $`u=a+r` and $`v=b-s`. For the smallest reverse both signs. Substitution gives $`a-b+R` and $`a-b-R`, respectively. These witnesses respect the symmetric budgets for nonnegative $`r,s`. If the outcome also has bounded support, either witness may leave the outcome range. The displayed identities remain true, while attainability must then be checked against the intersection of restrictions.
-/

theorem both_extremes (e a b r s : ℝ) :
    effect e a b (a+r) (b-s) = a-b + radius e r s ∧
    effect e a b (a-r) (b+s) = a-b - radius e r s := by
  unfold radius effect
  constructor <;> ring

/-!
A positive recommendation survives every allowed departure whenever $`R<a-b`. The lower half of the absolute error bound gives $`D\ge a-b-R`, whose right side is strictly positive. This test is conservative if extra restrictions rule out the extreme completion.
-/

theorem positive_sign (e a b u v r s : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : |u-a| ≤ r) (hv : |v-b| ≤ s) (h : radius e r s < a-b) :
    0 < effect e a b u v := by
  have hl := (abs_le.mp (sensitivity e a b u v r s he he' hu hv)).1
  linarith

/-!
## Solved problem on asymmetric uncertainty

Let one quarter enroll. Use observed rates $`3/5` and $`2/5`, with budgets $`r=1/5` and $`s=1/10`. How far can adverse selection erode the apparent benefit? The radius is three quarters of a fifth plus one quarter of a tenth, or $`7/40`. The adverse pair is $`u=2/5` and $`v=1/2`. It respects the outcome range. Its effect is $`1/40`, strictly positive but much smaller than the reported gap.
-/

theorem threshold_example :
    radius (1/4) (1/5) (1/10) = 7/40 ∧
    effect (1/4) (3/5) (2/5) (2/5) (1/2) = 1/40 := by
  norm_num [radius, effect]

/-!
## Sharp sensitivity analysis with bounded outcomes

A budget around a factual response can extend outside the possible outcome range. Represent the intersection by two intervals $`[l,h]` for $`u` and $`[k,j]` for $`v`. For instance, intersecting the first budget with $`[0,1]` replaces its endpoints by $`\max(0,a-r)` and $`\min(1,a+r)`. This follows by separating the two inequalities in the absolute value constraint and then taking the tighter bound on each side.
-/

theorem intersect_budget (a r u : ℝ) :
    (0 ≤ u ∧ u ≤ 1 ∧ |u-a| ≤ r) ↔
      max 0 (a-r) ≤ u ∧ u ≤ min 1 (a+r) := by
  rw [abs_le, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h₀, h₁, hl, hh⟩
    exact ⟨⟨h₀, by linarith⟩, h₁, by linarith⟩
  · rintro ⟨⟨h₀, hl⟩, h₁, hh⟩
    exact ⟨h₀, h₁, by linarith, by linarith⟩

/-!
Increasing $`u` or decreasing $`v` can only increase the effect. To compare two completions, subtract their effects and collect terms to get a sum of two nonnegative weighted differences. Thus the adverse pair is $`(l,j)` and the favorable one is $`(h,k)`.
-/

theorem completion_order (e a b u v u' v' : ℝ) (he : 0 ≤ e) (he' : e ≤ 1)
    (hu : u ≤ u') (hv : v' ≤ v) :
    effect e a b u v ≤ effect e a b u' v' := by
  unfold effect
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hv a) he)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hu b) (sub_nonneg.mpr he'))

/-!
For exact attainability, move simultaneously along the two allowed intervals. At fraction $`t` of this journey take $`u=l+t(h-l)` and $`v=k+(1-t)(j-k)`. Expansion gives $`D=L+t(U-L)` where $`L,U` are the effects of the two extremes. When $`L=U` the first corner suffices. Otherwise $`t=(d-L)/(U-L)` realizes the desired value. The proof handles a collapsed interval explicitly.
-/

theorem sharp_rectangle (e a b l h k j d : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1) (hu : l ≤ h) (hv : k ≤ j) :
    (∃ u v, l ≤ u ∧ u ≤ h ∧ k ≤ v ∧ v ≤ j ∧ effect e a b u v = d) ↔
      effect e a b l j ≤ d ∧ d ≤ effect e a b h k := by
  constructor
  · rintro ⟨u, v, hl, hh, hk, hj, rfl⟩
    exact ⟨completion_order _ _ _ _ _ _ _ he he' hl hj,
      completion_order _ _ _ _ _ _ _ he he' hh hk⟩
  · let L := effect e a b l j
    let U := effect e a b h k
    change L ≤ d ∧ d ≤ U → _
    rintro ⟨hl, hh⟩
    rcases (hl.trans hh).eq_or_lt with heq | hlt
    · exact ⟨l, j, le_rfl, hu, hv, le_rfl, hl.antisymm (hh.trans heq.ge)⟩
    let t := (d-L)/(U-L)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le)
    have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    have h₁ := mul_nonneg ht (sub_nonneg.mpr hu)
    have h₂ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu)
    have h₃ := mul_nonneg ht (sub_nonneg.mpr hv)
    have h₄ := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hv)
    refine ⟨l + t*(h-l), k + (1-t)*(j-k), by linarith, by linarith,
      by linarith, by linarith, ?_⟩
    calc
      _ = L + t*(U-L) := by unfold L U effect; ring
      _ = d := by
        unfold t
        rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        ring

/-!
**Solved problem.** Let both groups have equal mass, $`a=9/10`, $`b=1/10`, and let both budgets be $`1/2`. How much of the apparent gain survives? The two clipped intervals are $`[2/5,1]` and $`[0,3/5]`. Applying the rectangle theorem and evaluating the corners gives exactly $`[3/10,9/10]`. Ignoring the outcome ceiling would have allowed an impossible upper gain of $`13/10`.
-/

theorem clipped_identified_set (d : ℝ) :
    (∃ u v : ℝ, 2/5 ≤ u ∧ u ≤ 1 ∧ 0 ≤ v ∧ v ≤ 3/5 ∧
      effect (1/2) (9/10) (1/10) u v = d) ↔ 3/10 ≤ d ∧ d ≤ 9/10 := by
  rw [sharp_rectangle _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [effect]

/-!
A sensitivity budget represents a model of what might have been missing. A sampling interval describes repeated data variation. Holding one fixed while varying the other answers a different question from simultaneously allowing both. The next chapters keep sampling noise outside the model to study the behavior of weighted functionals exactly.

# 5. Inverse weights and the price of clipping

## Reconstructing a mean from an observed contribution

For the moment study a single intervention arm. In one stratum, let $`p` be the fraction assigned to the arm and $`a` the mean among those assigned. The observed response total in that arm per member of the entire stratum is $`pa`. For a working assignment probability $`q` define

$$`W(p,q,a)=pa/q.`
-/

noncomputable def weightedArm (p q a : ℝ) : ℝ := p * a / q

/-!
With the correct denominator and $`p>0`, division recovers $`a` by cancellation. Interpretation as an intervention mean still requires mean exchangeability. The algebra only reconstructs the observed conditional mean.
-/

theorem inverse_recovers (p a : ℝ) (hp : 0 < p) :
    weightedArm p p a = a := by
  unfold weightedArm
  field_simp

/-!
Lean extends division to zero, making $`0/0` a defined term. That convention does not supply a missing factual mean. For example, with no entrants, the observed contribution to a treated mean vanishes whether the unspecified mean is one or zero. Two completions with $`u=1` and $`u=0` and all other means zero have unequal effects. The formal witness puts the identical observed contributions and the differing causal targets side by side.
-/

theorem no_overlap :
    weightedArm 0 0 1 = weightedArm 0 0 0 ∧
      effect 0 0 0 1 0 ≠ effect 0 0 0 0 0 := by
  norm_num [weightedArm, effect]

/-!
## Two arms and a target population

To compute a weighted contrast, use $`e_i` for entrants and $`1-e_i` for nonparticipants. Suppose $`0<e_i<1` wherever $`w_i\ne0`. In each stratum with nonzero weight, apply cancellation to both arm contributions. In the other strata both weighted summands are zero. After summing, linearity yields $`M_w(a)-M_w(b)`. Combined with standardization, this identifies the intervention contrast under the assumptions already stated.
-/

theorem weighted_recovers {X : Type*} [Fintype X] (w e a b : X → ℝ)
    (h : ∀ i, w i ≠ 0 → 0 < e i ∧ e i < 1) :
    avg w (fun i => weightedArm (e i) (e i) (a i) -
      weightedArm (1-e i) (1-e i) (b i)) = avg w a - avg w b := by
  rw [← avg_diff]
  unfold avg
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : w i = 0
  · simp [hi]
  · rw [inverse_recovers _ _ (h i hi).1,
      inverse_recovers _ _ (sub_pos.mpr (h i hi).2)]

/-!
## From the observed records to both potential responses

Under mean exchangeability the two arm totals of $`Y_1` are $`ea` and $`(1-e)a`, and those of $`Y_0` are $`eb` and $`(1-e)b`. Under consistency only the first and the last of these four totals are observable. What happens if we divide the two observed totals by their actual arm fractions?

By consistency we may replace each observed total by its factual potential-response total. Positivity permits cancellation of both denominators, giving $`a-b`. The individual-effect theorem and mean identification give exactly that answer for the population contrast. Thus the weighted expression recovers a quantity involving both potential responses for every individual.
-/

theorem records_identify {I : Type*} [Fintype I] (h : I → ℝ)
    (A : I → Bool) (Y Y₁ Y₀ : I → ℝ) (e a b : ℝ)
    (hc : ∀ i, Y i = if A i then Y₁ i else Y₀ i)
    (he : 0 < e) (he' : e < 1)
    (ha : armTotal h A true Y₁ = e*a)
    (hb : armTotal h A false Y₀ = (1-e)*b)
    (hu : armTotal h A false Y₁ = (1-e)*a)
    (hv : armTotal h A true Y₀ = e*b) :
    armTotal h A true Y / e - armTotal h A false Y / (1-e) =
      avg h (fun i => Y₁ i - Y₀ i) := by
  obtain ⟨ht, hf⟩ := factual_totals h A Y Y₁ Y₀ hc
  rw [ht, hf, individual_effect h A Y₁ Y₀ e a b a b ha hb hu hv,
    mean_identification e a b a b rfl rfl, ha, hb]
  exact congrArg₂ (· - ·) (inverse_recovers e a he)
    (inverse_recovers (1-e) b (sub_pos.mpr he'))

/-!
For stratum summaries there is also a direct equality between the weighted functional and the completed causal effect. Apply cancellation on the support of $`w` and then use standardization in the reverse direction. Positivity and exchangeability appear separately, so an analyst can see exactly which step uses each assumption.
-/

theorem weighted_identification {X : Type*} [Fintype X] (w e a b u v : X → ℝ)
    (ho : ∀ i, w i ≠ 0 → 0 < e i ∧ e i < 1)
    (hu : ∀ i, w i ≠ 0 → u i = a i)
    (hv : ∀ i, w i ≠ 0 → v i = b i) :
    avg w (fun i => weightedArm (e i) (e i) (a i) -
      weightedArm (1-e i) (1-e i) (b i)) =
      avg w (fun i => effect (e i) (a i) (b i) (u i) (v i)) := by
  rw [weighted_recovers _ _ _ _ ho, standardized _ _ _ _ _ _ hu hv]

/-!
A sample analyst would replace the observed contributions by empirical sums and possibly estimate $`e_i`. The identity alone gives no limit law for that procedure. Very small assignment fractions can cause individual observations to carry enormous weights.

## Solved problem on clipping

Suppose a weighting rule replaces small probabilities by a positive floor. To diagnose its population effect, first leave $`q` arbitrary and positive. Subtract the reconstruction from the original mean and put the result over a common denominator.

$$`a-W(p,q,a)=(q-p)a/q.`
-/

theorem clipping_gap (p q a : ℝ) (hq : 0 < q) :
    a - weightedArm p q a = (q-p) * a / q := by
  unfold weightedArm
  field_simp

/-!
When $`q\ge p` and responses are nonnegative, every factor in this expression has the sign required for a nonnegative loss. Clipping from below therefore weakly decreases the arm contribution. For a contrast both arms enter with opposite signs. This one-arm inequality gives no automatic direction for the contrast.
-/

theorem clipped_below (p q a : ℝ) (hq : 0 < q) (hp : p ≤ q) (ha : 0 ≤ a) :
    weightedArm p q a ≤ a := by
  rw [← sub_nonneg, clipping_gap p q a hq]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp) ha) hq.le

/-!
A rare arm occurs with probability $`1/100`, has conditional mean $`4/5`, and is weighted with a floor of $`1/20`. The contribution is $`4/25`, while the exact denominator recovers $`4/5`. The clipped weight retains only a fifth of the original contribution. This example motivates using a response prediction to limit what needs to be reconstructed by weighting.
-/

theorem clipping_example :
    weightedArm (1/100) (1/20) (4/5) = 4/25 ∧
    weightedArm (1/100) (1/100) (4/5) = 4/5 := by
  norm_num [weightedArm]

/-!
# 6. Augmentation and the product of errors

## Predict first, then correct

Suppose $`m` predicts the mean of a single arm and $`q` is a working assignment probability. Give every member the prediction and use the observed arm to estimate the missing correction. At the population level the resulting functional is

$$`B(p,q,a,m)=m+p(a-m)/q.`
-/

noncomputable def aug (p q a m : ℝ) : ℝ := m + p * (a-m) / q

/-!
Its target conditional mean is $`a`. Under the same exchangeability premise as before, this becomes a causal target. To analyze the error subtract $`a`, multiply by $`q\ne0`, and collect the coefficient of $`m-a`. The prediction contributes $`q(m-a)` while the correction contributes $`-p(m-a)`. Consequently

$$`B-a=(q-p)(m-a)/q.`
-/

theorem product_error (p q a m : ℝ) (hq : q ≠ 0) :
    aug p q a m - a = (q-p) * (m-a) / q := by
  unfold aug
  field_simp
  ring

/-!
The error is zero exactly when the denominator model is correct or the prediction is correct. Indeed division by a nonzero real preserves the zero test, and a product of reals vanishes precisely when one factor vanishes. This is an equivalence at a single cell. Across many cells, signed errors could cancel.
-/

theorem exact_iff (p q a m : ℝ) (hq : q ≠ 0) :
    aug p q a m = a ↔ q = p ∨ m = a := by
  rw [← sub_eq_zero, product_error _ _ _ _ hq, div_eq_zero_iff,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, or_iff_left hq]

/-!
## Local choices of the correct model

The two alternatives need not be chosen globally. Suppose the assignment model is reliable in one collection of strata and the outcome regression is reliable in the rest. Formally, at every stratum with nonzero weight, the denominator is nonzero and at least one model is correct. Applying the one-cell equivalence at each contributing stratum gives $`M_w(B)=M_w(a)`. Ignoring zero-weight cells avoids imposing meaningless fitting requirements.
-/

theorem mixed_correctness {X : Type*} [Fintype X] (w p q a m : X → ℝ)
    (h : ∀ i, w i ≠ 0 → q i ≠ 0 ∧ (q i = p i ∨ m i = a i)) :
    avg w (fun i => aug (p i) (q i) (a i) (m i)) = avg w a := by
  unfold avg
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : w i = 0
  · simp [hi]
  · rw [(exact_iff _ _ _ _ (h i hi).1).mpr (h i hi).2]

/-!
This is a finite population analogue of double robustness. The logic is local. A claim about a fitted estimator would need a sampling model and a way to control the estimated errors. The following deterministic bounds describe what such a proof can use.

## A quantitative remainder

Assume a positive floor $`\delta\le q`, with $`|q-p|\le r` and $`|m-a|\le s`. Apply absolute values to the product identity, use positivity to replace $`|q|` by $`q`, and enlarge the numerator to $`rs`. The numerator is nonnegative, so lowering the denominator to $`\delta` gives the upper bound $`rs/\delta`.
-/

theorem local_error (p q a m δ r s : ℝ)
    (hδ : 0 < δ) (hq : δ ≤ q) (hr : |q-p| ≤ r) (hs : |m-a| ≤ s) :
    |aug p q a m - a| ≤ r*s/δ := by
  have h := hδ.trans_le hq
  rw [product_error _ _ _ _ h.ne', abs_div, abs_mul, abs_of_pos h]
  exact div_le_div₀
    (mul_nonneg ((abs_nonneg _).trans hr) ((abs_nonneg _).trans hs))
    (mul_le_mul hr hs (abs_nonneg _) ((abs_nonneg _).trans hr)) hδ hq

/-!
Now impose these same bounds in all strata. For normalized nonnegative $`w`, the pointwise errors lie between the constants $`-rs/\delta` and $`rs/\delta`. Apply the order property to both inequalities. Constants survive averaging, and the mean of the errors is the error of the mean. Hence the same bound holds for the target population.
-/

theorem population_error {X : Type*} [Fintype X] (w p q a m : X → ℝ)
    (δ r s : ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hd : 0 < δ) (hq : ∀ i, δ ≤ q i)
    (hr : ∀ i, |q i - p i| ≤ r) (hs : ∀ i, |m i - a i| ≤ s) :
    |avg w (fun i => aug (p i) (q i) (a i) (m i)) - avg w a| ≤ r*s/δ := by
  rw [← avg_diff, abs_le]
  have h i := abs_le.mp (local_error _ _ _ _ _ _ _ hd (hq i) (hr i) (hs i))
  constructor
  · apply le_trans (avg_constant w (-(r*s/δ)) hsum).symm.le
    exact avg_order w _ _ hw (fun i => (h i).1)
  · apply le_trans _ (avg_constant w (r*s/δ) hsum).le
    exact avg_order w _ _ hw (fun i => (h i).2)

/-!
## Solved problem on a sharp constant

Can the coefficient one in the preceding local bound be decreased uniformly? Set $`p=3/10`, $`q=\delta=1/5`, $`a=1/2` and $`m=4/5`. The errors in the two models have magnitudes $`1/10` and $`3/10`. Since the denominator equals its floor, the absolute error is precisely their product divided by the floor. Any smaller uniform coefficient fails at this cell.
-/

theorem bound_attained :
    |aug (3/10) (1/5) (1/2) (4/5) - 1/2| =
      (1/10) * (3/10) / (1/5) := by
  norm_num [aug]

/-!
The product form offers a useful guide when improving a model. An expensive reduction in one error may have little value in cells where the other is already negligible. In later chapters the same reasoning will apply at successive histories, with an extra term carrying error from the future.

# 7. Dynamic regimes as trees of histories

## From one action to a sequence

Think of a program that enrolls a participant, measures an interim response, and then assigns extra training according to that response. A regime specifies the action at each possible history. Evaluate one fixed regime by retaining its recommended branch at every decision, then branching on the next binary response. Let $`t` denote the chance of the left history under the recommended action. Write its averaging operator as follows.

$$`H_t(x,y)=tx+(1-t)y.`
-/

noncomputable def mix (t a b : ℝ) : ℝ := t*a + (1-t)*b

/-!
The tree is finite but its depth is unrestricted. A leaf carries a terminal response mean. An internal node stores the actual probability $`p` of obeying the recommendation, a working probability $`q`, a predicted continuation value $`m`, a transition probability $`t`, and two future histories. The node fields are real numbers. Probability interpretation requires the appropriate fields to lie in the unit interval.
-/

inductive History where
  | leaf (y : ℝ)
  | step (p q m t : ℝ) (left right : History)

/-!
The causal interpretation requires that the transition and response means supplied by the tree are valid under intervention. When they come from observational data, this involves sequential exchangeability, consistency and support for recommended actions at relevant histories. The tree treats these inputs as given. It does not establish their validity from observational data.

## Backward evaluation

The target of a leaf is its mean. At a node, average the two child targets using the transition probability. This is the backward recursion of a finite g-formula for a specified regime.
-/

noncomputable def target : History → ℝ
  | .leaf y => y
  | .step _ _ _ t l r => mix t (target l) (target r)

/-!
A corrected evaluation also returns the terminal value at a leaf. At a node, average the two child scores and use this average as the response in the augmented functional $`B`. The distinction between a child target and a child score is crucial. Local correction can pass on errors made below.
-/

noncomputable def score : History → ℝ
  | .leaf y => y
  | .step p q m t l r => aug p q (mix t (score l) (score r)) m

/-!
Call a tree compatible if every node uses a nonzero denominator and either its assignment model is exact or its prediction equals the transition-weighted average of the true child targets. Both children must also be compatible. This sufficient condition checks even a child with zero transition mass.
-/

def compatible : History → Prop
  | .leaf _ => True
  | .step p q m t l r =>
    q ≠ 0 ∧ (q = p ∨ m = mix t (target l) (target r)) ∧
      compatible l ∧ compatible r

/-!
## A theorem for every finite depth

For a compatible tree the corrected score equals the target. Prove this by induction on the history. At a leaf equality is definitional. At a node, the two induction hypotheses allow replacement of child scores by child targets. Their mixture is now the true continuation value. The local disjunction in compatibility puts the node exactly under the one-cell equivalence for $`B`. This completes the induction without any restriction on where the two kinds of correctness alternate.
-/

theorem sequential_robustness (h : History) (hc : compatible h) :
    score h = target h := by
  induction h with
  | leaf y => rfl
  | step p q m t l r ihl ihr =>
    rw [compatible] at hc
    obtain ⟨hq, hgood, hl, hr⟩ := hc
    rw [score, target, ihl hl, ihr hr]
    exact (exact_iff _ _ _ _ hq).mpr hgood

/-!
The recursive proof makes one limitation visible. A correct prediction of the local target may be paired with incorrect scores below. Let $`T` be the mixture of child targets and $`E` the mixture of their score errors. Expansion of the node functional gives

$$`B(p,q,T+E,m)-T=(q-p)(m-T)/q+(p/q)E.`

To see this, split $`p(T+E-m)` into $`p(T-m)+pE` and apply the product identity to the first term together with $`m-T`. The downstream error is multiplied by the ratio $`p/q`.
-/

theorem downstream_error (p q m t : ℝ) (l r : History) (hq : q ≠ 0) :
    score (.step p q m t l r) - target (.step p q m t l r) =
      (q-p) * (m - mix t (target l) (target r)) / q +
      p/q * mix t (score l - target l) (score r - target r) := by
  rw [score, target]
  unfold mix aug
  field_simp
  ring

/-!
## Propagating error bounds down the entire tree

A useful certificate should also work when neither fitted component is exactly correct. Assign zero error to a terminal response. At an internal node add the magnitude of the local product error to the child bounds multiplied by the magnitudes of their propagation coefficients. This gives a recursively computed radius. The expression uses the true child targets, so applying it with imperfect information requires separate upper bounds for the local errors.
-/

noncomputable def treeRadius : History → ℝ
  | .leaf _ => 0
  | .step p q m t l r =>
      |(q-p) * (m - mix t (target l) (target r)) / q| +
        |p/q| * (|t| * treeRadius l + |1-t| * treeRadius r)

def denominators : History → Prop
  | .leaf _ => True
  | .step _ q _ _ l r => q ≠ 0 ∧ denominators l ∧ denominators r

/-!
For a leaf the difference vanishes. For an internal node apply the downstream identity and the triangle inequality. Splitting the mixture once more gives two child errors. Take absolute values of the coefficients before inserting the inductive bounds. The resulting expression is precisely the radius above.
-/

theorem tree_certificate (h : History) (hd : denominators h) :
    |score h - target h| ≤ treeRadius h := by
  induction h with
  | leaf y => simp [score, target, treeRadius]
  | step p q m t l r ihl ihr =>
    rw [denominators] at hd
    obtain ⟨hq, hl, hr⟩ := hd
    rw [downstream_error _ _ _ _ _ _ hq, treeRadius]
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold mix
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (ihl hl) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (ihr hr) (abs_nonneg _))

/-!
**Solved problem.** Can the two-child compatibility test be weakened at a deterministic transition? If the left branch has full probability, the right score is multiplied by zero. With a correct assignment probability the node returns its left score. The right subtree can then be arbitrary, even if the stronger compatibility condition fails there.
-/

theorem ignore_unreachable (p m : ℝ) (hp : p ≠ 0) (l r : History)
    (hl : score l = target l) :
    score (.step p p m 1 l r) = target (.step p p m 1 l r) := by
  rw [score, target, hl]
  simp only [mix, one_mul, sub_self, zero_mul, add_zero]
  apply (exact_iff _ _ _ _ hp).mpr
  exact Or.inl rfl

/-!
## Two solved trees

At the root let the recommendation probability and its working value both be one half. Set the prediction to zero. With probability one quarter a second decision follows, and otherwise the terminal mean is $`4/5`. At that second decision the actual and fitted probabilities are $`1/3` and $`1/2`, while the two equiprobable terminal means are zero and $`4/5`. Predict $`2/5` there.
-/

noncomputable def trial : History :=
  .step (1/2) (1/2) 0 (1/4)
    (.step (1/3) (1/2) (2/5) (1/2) (.leaf 0) (.leaf (4/5)))
    (.leaf (4/5))

/-!
The root probability model is exact, and the second prediction is exact. All denominators are positive. Compatibility gives an exact score, and backward averaging gives one quarter of $`2/5` plus three quarters of $`4/5`, namely $`7/10`.
-/

theorem trial_check : compatible trial ∧ score trial = 7/10 := by
  have h : compatible trial := by norm_num [trial, compatible, target, mix]
  refine ⟨h, ?_⟩
  rw [sequential_robustness trial h]
  norm_num [trial, target, mix]

/-!
For a stress test let every terminal mean be one, actual recommendation probabilities one half, and working probabilities one quarter. Predict zero at the lower node and one at the root. The lower score is two, so its error is one. The root prediction is correct locally. Yet the ratio of probabilities doubles the inherited error to two. This computation shows why the induction checks both children.
-/

theorem amplified_error :
    let l := History.step (1/2) (1/4) 0 1 (.leaf 1) (.leaf 1)
    let h := History.step (1/2) (1/4) 1 1 l l
    score l - target l = 1 ∧ score h - target h = 2 := by
  norm_num [score, target, mix, aug]

/-!
# 8. Encouragement and the population that moves

## Changing access rather than forcing treatment

Suppose an invitation $`Z` is randomized, but enrollment is voluntary. For each person specify enrollment under invitation and under no invitation. Always-takers enroll either way. Compliers enroll only if invited. Defiers enroll only without invitation. Never-takers do neither. Let $`a,c,d` be the first three population shares. The remaining share belongs to never-takers.

Under a common population mix for both invitation groups, the uptake at $`z=0,1` is

$$`A(z)=a+cz+d(1-z).`
-/

noncomputable def uptake (always compliers defiers z : ℝ) : ℝ :=
  always + compliers*z + defiers*(1-z)

/-!
Assume exclusion, meaning that invitation affects the response only through enrollment. Let $`b` collect the contributions unchanged across invitations, including untreated baselines for switchers. Let $`y_c` and $`y_d` denote average treatment effects among compliers and defiers. Then use the response schedule

$$`Y(z)=b+czy_c+d(1-z)y_d.`
-/

noncomputable def response (base c d yc yd z : ℝ) : ℝ :=
  base + c*z*yc + d*(1-z)*yd

/-!
These affine schedules are the model's starting point. The empirical relevance of random invitation, exclusion and stable group composition requires a design argument. The equations themselves are defined on the real line, though the two invitation settings suffice.

## The two changes and their ratio

Subtract uptake under no invitation from uptake under invitation. Always-takers cancel, compliers add $`c`, and defiers subtract $`d`. The net change $`c-d` is called the first stage.
-/

theorem first_stage (a c d : ℝ) :
    uptake a c d 1 - uptake a c d 0 = c-d := by
  unfold uptake
  ring

/-!
Subtract the two responses in the same order. The baseline disappears, leaving $`cy_c-dy_d`. This change is the reduced form. The coefficient of each effect is the signed change in uptake. A negative treatment effect reverses the sign of that group’s contribution relative to its change in uptake.
-/

theorem reduced_form (b c d yc yd : ℝ) :
    response b c d yc yd 1 - response b c d yc yd 0 =
      c*yc - d*yd := by
  unfold response
  ring

/-!
Define the Wald ratio by dividing the reduced form by the first stage. It has an empirical interpretation only with a nonzero first stage.
-/

noncomputable def wald (a b c d yc yd : ℝ) : ℝ :=
  (response b c d yc yd 1 - response b c d yc yd 0) /
    (uptake a c d 1 - uptake a c d 0)

/-!
Monotone enrollment rules out defiers, so $`d=0`. If $`c>0`, the ratio simplifies to $`cy_c/c=y_c`. Its target is local to the people whose actions change. No effects of people with constant enrollment appear in this cancellation.
-/

theorem complier_target (a b c yc yd : ℝ) (hc : 0 < c) :
    wald a b c 0 yc yd = yc := by
  unfold wald
  rw [first_stage, reduced_form, zero_mul, sub_zero, sub_zero]
  field_simp

/-!
## Solved problem on forbidden weights

Allow defiers but suppose $`d<c`. Subtract $`y_c` from the ratio over the common denominator $`c-d`. The $`cy_c` terms cancel, leaving $`d(y_c-y_d)/(c-d)`. The expression quantifies the interaction between the mass of defiers, effect heterogeneity and a small first stage.
-/

theorem defier_bias (a b c d yc yd : ℝ) (h : d < c) :
    wald a b c d yc yd - yc = d*(yc-yd)/(c-d) := by
  unfold wald
  rw [first_stage, reduced_form]
  have hd := sub_pos.mpr h
  field_simp
  ring

/-!
Can a ratio exceed every switcher effect? Let $`a=1/10`, $`b=1/5`, $`c=3/10`, $`d=1/5`, $`y_c=1` and $`y_d=-1`. The first stage is one tenth. The reduced form is a half because the two groups move in opposite directions and have opposite treatment effects. Their ratio is five. Reading the ratio as a convex average would therefore be untenable here.
-/

theorem outside_range :
    wald (1/10) (1/5) (3/10) (1/5) 1 (-1) = 5 := by
  norm_num [wald, uptake, response]

/-!
# 9. Choosing actions from uncertain contrasts

## What an effect estimate is for

A planner can choose a different action for each baseline stratum. Subtract any fixed treatment cost from the benefit and denote the resulting conditional gain by $`d`. Use a fraction $`a` between zero and one as a randomized action, so the incremental value is $`ad`. This formulation assumes no shared resource limit and no cross-stratum spillovers.

Choose treatment when the gain is nonnegative, resolving a tie in favor of treatment. Denote this rule by $`J`.
-/

noncomputable def decision (d : ℝ) : ℝ := if 0 ≤ d then 1 else 0

/-!
For any $`0\le a\le1`, one has $`ad\le J(d)d`. If $`d` is nonnegative, multiply $`a\le1` by $`d`. If $`d` is negative, multiply $`0\le a` by $`d` and reverse the inequality. This proves optimality even against randomized actions.
-/

theorem pointwise_optimal (d a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    a*d ≤ decision d*d := by
  unfold decision
  split
  · exact mul_le_mul_of_nonneg_right ha' (by assumption)
  · exact mul_le_mul_of_nonpos_right ha (by linarith)

/-!
## A regret inequality with constant one

Suppose a fitted contrast $`f` is available. The regret from using its sign is $`J(d)d-J(f)d`. If both decisions agree, regret is zero. If $`d\ge0>f`, regret is $`d`, at most $`d-f`. If $`f\ge0>d`, regret is $`-d`, at most $`f-d`. All branches give a bound of $`|d-f|`.
-/

theorem regret (d f : ℝ) :
    decision d*d - decision f*d ≤ |d-f| := by
  unfold decision
  split <;> split <;>
    linarith [le_abs_self (d-f), neg_le_abs (d-f), abs_nonneg (d-f)]

/-!
Weight these inequalities by nonnegative target shares. The mean of the left differences equals the difference of mean values. Thus population regret is bounded by the weighted absolute error of the fitted contrast. The comparison concerns the same target population on both sides.
-/

theorem policy_bound {X : Type*} [Fintype X] (w d f : X → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    avg w (fun i => decision (d i) * d i) -
      avg w (fun i => decision (f i) * d i) ≤
      avg w (fun i => |d i - f i|) := by
  rw [← avg_diff]
  exact avg_order w _ _ hw (fun i => regret _ _)

/-!
## Solved problem on a safe margin

How accurate must an estimated effect be to guarantee the exact action? A sufficient condition is $`|d-f|<|d|`. If $`d` and $`f` prescribe different actions, the segment joining them crosses zero or ends there. In the positive branch $`d-f\ge d` and in the negative branch $`f-d\ge-d`. Both contradict the strict error bound.
-/

theorem margin_stability (d f : ℝ) (h : |d-f| < |d|) :
    decision d = decision f := by
  unfold decision
  split <;> split
  · rfl
  · rw [abs_of_nonneg (by assumption : 0 ≤ d)] at h
    linarith [le_abs_self (d-f)]
  · rw [abs_of_nonpos (by linarith : d ≤ 0)] at h
    linarith [neg_le_abs (d-f)]
  · rfl

/-!
Can equality replace this strict premise? Take $`d<0` and $`f=0`. The fitted rule treats on the tie, whereas the true rule declines. The regret is $`-d=|d-f|`. This proves at once that a boundary case can change the decision and that the preceding error inequality has the best possible universal coefficient.
-/

theorem tie_sharp (d : ℝ) (hd : d < 0) :
    decision d*d - decision 0*d = |d-0| := by
  simp [decision, not_le.mpr hd, abs_of_neg hd]

/-!
The distinction between value and decision accuracy is important near a tie. A sign mistake can be easy to make precisely where its cost is small. Conversely, an analyst reporting very low aggregate regret has not necessarily recovered which action each person should receive.

# 10. Minimax regret under partial identification

## A choice before the missing cells are revealed

Return to the program director. Suppose the sharp interval for the net gain crosses zero and write it as $`[-a,b]` with $`a,b>0`. Here $`a` is the magnitude of the largest possible loss from universal treatment and $`b` the largest possible gain. An action allocates a fraction $`x` of the population to treatment, at random within this population. The same allocation must be used for every possible value of the unknown gain.

Measure performance relative to an oracle that knows the gain and chooses its preferred action. This gives a loss

$$`L(x,d)=J(d)d-xd.`
-/

noncomputable def loss (x d : ℝ) : ℝ := decision d*d - x*d

/-!
At the negative endpoint the oracle declines and the allocation incurs loss $`ax`. At the positive endpoint it treats everyone and the allocation incurs loss $`b(1-x)`. Define the larger endpoint loss as the following function.

$$`V(x)=\max\{ax,b(1-x)\}.`
-/

noncomputable def worst (a b x : ℝ) : ℝ := max (a*x) (b*(1-x))

/-!
Substitute $`-a` and $`b` into the loss. Since $`a,b` are positive, the decisions are zero and one respectively. Multiplication and subtraction give the stated maximum.
-/

theorem endpoint_max (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) :
    max (loss x (-a)) (loss x b) = worst a b x := by
  simp [loss, decision, not_le.mpr (neg_neg_of_pos ha), hb.le, worst]
  congr 1 <;> ring

/-!
To see that no interior gain can be worse, take $`0\le x\le1`. For $`d\ge0` the loss is $`(1-x)d\le(1-x)b`. For $`d<0` it is $`-xd\le xa`. Consequently $`V` is the actual worst-case regret. If some interior gains are unattainable, these two arguments still establish the same worst case provided both endpoints are feasible.
-/

theorem interior_bound (a b x d : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hd : -a ≤ d) (hd' : d ≤ b) : loss x d ≤ worst a b x := by
  unfold loss decision worst
  split
  · apply le_trans _ (le_max_right _ _)
    linarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hx')]
  · apply le_trans _ (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hd hx]

/-!
## Certifying the maximum on an incomplete identified set

Let $`P(d)` mean that the gain $`d` is attainable. Assume it implies the interval restrictions and holds at both endpoints. Then there exists a feasible gain whose loss equals $`V(x)`, and every feasible gain has loss at most $`V(x)`. To construct the witness, compare the two endpoint losses and select the larger. This proof works even when the set has gaps.
-/

theorem worst_attained (P : ℝ → Prop) (a b x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hl : P (-a)) (hu : P b) (hs : ∀ d, P d → -a ≤ d ∧ d ≤ b) :
    (∃ d, P d ∧ loss x d = worst a b x) ∧
      (∀ d, P d → loss x d ≤ worst a b x) := by
  refine ⟨?_, fun d hd => interior_bound a b x d hx hx' (hs d hd).1 (hs d hd).2⟩
  rw [← endpoint_max a b x ha hb]
  rcases le_total (loss x (-a)) (loss x b) with h | h
  · exact ⟨b, hu, (max_eq_right h).symm⟩
  · exact ⟨-a, hl, (max_eq_left h).symm⟩

/-!
## Equalizing the costs of two mistakes

One endpoint loss rises with $`x`, the other falls. Their intersection suggests the allocation

$$`x_*=\frac{b}{a+b}.`
-/

noncomputable def hedge (a b : ℝ) : ℝ := b / (a+b)

/-!
This is an interior action. The numerator is positive, and adding a positive $`a` to it gives the strictly larger denominator.
-/

theorem hedge_feasible (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < hedge a b ∧ hedge a b < 1 := by
  unfold hedge
  exact ⟨div_pos hb (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

/-!
At this fraction, $`ax_*=b(1-x_*)`. Multiply by $`a+b` to obtain the identical product $`ab` on both sides.
-/

theorem equalize (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * hedge a b = b * (1 - hedge a b) := by
  unfold hedge
  have h := add_pos ha hb
  field_simp
  ring

/-!
Since both arguments of the maximum are now equal, the worst-case loss is their common value $`ab/(a+b)`.
-/

theorem minimax_value (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    worst a b (hedge a b) = a*b/(a+b) := by
  unfold worst
  rw [← equalize a b ha hb, max_self]
  unfold hedge
  ring

/-!
The equalizer is the unique minimizer. For any smaller $`x`, the right endpoint cost $`b(1-x)` strictly exceeds the equalized cost. For any larger $`x`, the left endpoint cost $`ax` strictly exceeds it. The maximum is at least the offending endpoint cost in either case. This proof supplies a global certificate without differentiation.
-/

theorem unique_hedge (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hne : x ≠ hedge a b) : worst a b (hedge a b) < worst a b x := by
  unfold worst
  rw [← equalize a b ha hb, max_self]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [equalize a b ha hb]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_left h 1) hb)
      (le_max_right _ _)
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h ha) (le_max_left _ _)

/-!
## Solved problem for the director

Our original two extreme completions give the interval $`[-2/5,3/5]`. Suppose the effect itself is the net gain. The minimax allocation treats three fifths of the eligible population and has worst-case loss $`6/25`. Treating no one risks losing $`3/5`, and treating everyone risks losing $`2/5`. The allocation is a recommendation under a stated criterion. It assigns no probability distribution to the unknown effect.
-/

theorem robust_example :
    hedge (2/5) (3/5) = 3/5 ∧
    worst (2/5) (3/5) (3/5) = 6/25 ∧
    worst (2/5) (3/5) 0 = 3/5 ∧ worst (2/5) (3/5) 1 = 2/5 := by
  norm_num [hedge, worst, max_def]

/-!
A natural extension would couple several such decisions through a shared training budget. Per-stratum minimizers might jointly exceed capacity. One would then need to solve an allocation problem with a common constraint and specify whether adverse completions can vary independently across strata.

# 11. Who would benefit? A coupling problem

## Marginal success is only half of the story

Consider a randomized training study with a binary response. Suppose both intervention success rates are identified. Write $`p` for success under enrollment and $`q` for success without it. A person benefits if they succeed under enrollment and fail without it. How much of the population has this property?

Let $`z` be the population mass benefiting. Write $`B` for success under both regimes, $`H` for success only without enrollment, and $`N` for failure under both. These are four joint response types. A feasible table has nonnegative cells, row and column marginals $`p,q`, and total mass one. We encode feasibility by quantifying over the three unreported cells.
-/

def hasJoint (p q z : ℝ) : Prop :=
  ∃ both harm neither : ℝ, 0 ≤ both ∧ 0 ≤ harm ∧ 0 ≤ neither ∧ 0 ≤ z ∧
    both + z = p ∧ both + harm = q ∧ both + z + harm + neither = 1

/-!
## Elimination gives exact bounds

The two success marginals give $`B=p-z` and $`H=q-p+z`. The total gives $`N=1-q-z`. Each nonnegativity restriction contributes one inequality. Combining them yields

$$`\max(0,p-q)\le z\le\min(p,1-q).`

Conversely, for any $`z` satisfying this pair, use the three displayed formulas as witnesses. Their nonnegativity follows directly from the bounds. Adding the appropriate pairs recovers the success rates and summing all four gives one. Every mass in the interval occurs under a valid joint distribution.
-/

theorem benefit_interval (p q z : ℝ) :
    hasJoint p q z ↔ max 0 (p-q) ≤ z ∧ z ≤ min p (1-q) := by
  simp only [hasJoint, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨b, h, n, hb, hh, hn, hz, hp, hq, ht⟩
    exact ⟨⟨hz, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hz, h⟩, hu, hv⟩
    exact ⟨p-z, q-p+z, 1-q-z, by linarith, by linarith, by linarith, hz,
      by ring, by ring, by ring⟩

/-!
The interval is nonempty for all valid marginals. Both upper candidates are nonnegative since $`p\ge0` and $`q\le1`. Also $`p-q\le p` since $`q\ge0`, and $`p-q\le1-q` since $`p\le1`. Hence each lower candidate lies below both upper candidates.
-/

theorem benefit_nonempty (p q : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    max 0 (p-q) ≤ min p (1-q) := by
  simp only [max_le_iff, le_min_iff]
  exact ⟨⟨hp, by linarith⟩, by linarith, by linarith⟩

/-!
## Attribution among those who would succeed

Restrict attention to the people who would succeed under treatment. When $`p>0`, the fraction of this group who would otherwise fail is $`z/p`. Its sharp interval is obtained by dividing the preceding endpoints by $`p`. Necessity follows because division by a positive number preserves order. For sufficiency, multiply the proposed fraction by $`p` and use the feasible-table theorem to construct the joint law.
-/

theorem conditional_benefit (p q r : ℝ) (hp : 0 < p) :
    (∃ z, hasJoint p q z ∧ z / p = r) ↔
      max 0 (p-q) / p ≤ r ∧ r ≤ min p (1-q) / p := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hl, hu⟩ := (benefit_interval p q z).mp hz
    exact ⟨div_le_div_of_nonneg_right hl hp.le, div_le_div_of_nonneg_right hu hp.le⟩
  · rintro ⟨hl, hu⟩
    refine ⟨r*p, (benefit_interval p q _).mpr ?_, ?_⟩
    · exact ⟨(div_le_iff₀ hp).mp hl, (le_div_iff₀ hp).mp hu⟩
    · field_simp

/-!
If the substantive hypothesis of no harm rules out success only without enrollment, then $`B=q`. Combining this with $`B+z=p` forces $`z=p-q`. This is an additional restriction on potential responses within the same person. Randomization alone supplies no observation of that person's second response.
-/

theorem no_harm (p q both z : ℝ) (hp : both + z = p) (hq : both = q) :
    z = p-q := by
  linarith

/-!
## Solved problem with two indistinguishable trials

Let $`p=3/5` and $`q=2/5`. One compatible population has $`z=1/5`, with both-success mass $`2/5` and no harm. Another has $`z=3/5`, zero both-success mass and harm mass $`2/5`. The two trials have the same intervention rates even though the beneficiaries differ sharply. A mass $`1/10` is impossible because the implied harm cell would be negative.
-/

theorem joint_example :
    hasJoint (3/5) (2/5) (1/5) ∧ hasJoint (3/5) (2/5) (3/5) ∧
    ¬ hasJoint (3/5) (2/5) (1/10) := by
  norm_num [benefit_interval, max_def, min_def]

/-!
Two sources of uncertainty have now been separated. The opening chapters allowed missing intervention marginals. This chapter assumes those marginals are known and studies how the two outcomes are paired. Even an ideal experiment can leave the second question unsettled.

# 12. Moving a causal answer between populations

## Reweighting requires support

A study and its target population can have quite different distributions of measured characteristics. Let $`s_i` and $`t_i` be their respective shares in the same finite baseline strata, and let $`d_i` be a source effect. If effects carry over within strata, the target effect is $`M_t(d)`. A useful expression writes this as a source mean with density ratios.

$$`M_s((t/s)d)=M_t(d).`

Assume every nonzero target share has nonzero source share. For such an index, cancel the source share against the ratio denominator. At a zero target share both weighted contributions vanish, with Lean's convention covering the case in which both shares vanish. Summing gives the identity.
-/

theorem reweight {X : Type*} [Fintype X] (s t d : X → ℝ)
    (h : ∀ i, t i ≠ 0 → s i ≠ 0) :
    avg s (fun i => t i / s i * d i) = avg t d := by
  unfold avg
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : t i = 0
  · simp [hi]
  · have hs := h i hi
    field_simp

/-!
Source support is distinct from treatment overlap inside the source. The former lets a target stratum borrow a source contrast. The latter is needed to identify that contrast from observed arm means in the first place.

## Two ways transfer can fail

Let $`f` denote the actual target effect function. The discrepancy between the target answer and the original source answer splits into a composition term and an effect-change term.

$$`M_t(f)-M_s(d)=M_{t-s}(d)+M_t(f-d).`

Insert the intermediate quantity $`M_t(d)`, then distribute differences across finite sums. This algebra is valid even without support. A missing source stratum then requires a scientific choice of how to extend $`d` before either component is interpreted.
-/

theorem shift_split {X : Type*} [Fintype X] (s t d f : X → ℝ) :
    avg t f - avg s d = avg (fun i => t i - s i) d +
      avg t (fun i => f i - d i) := by
  simp only [avg, sub_mul, mul_sub, sum_sub_distrib]
  ring

/-!
## Centering sharpens a bound

Assume each weight vector sums to one. If $`|d_i-c|\le r` in every stratum, then

$$`|M_t(d)-M_s(d)|\le r\sum_i |t_i-s_i|.`

Subtract the constant $`c` from both effect functions. The two constant contributions cancel by normalization. Take the absolute value of the resulting sum and apply the triangle inequality. Each absolute product is at most $`|t_i-s_i|r`. Sum and factor out $`r`. This argument uses heterogeneity around a center. A large uniform treatment gain need not make transfer difficult.
-/

theorem shift_bound {X : Type*} [Fintype X] (s t d : X → ℝ) (c r : ℝ)
    (hs : ∑ i, s i = 1) (ht : ∑ i, t i = 1)
    (h : ∀ i, |d i - c| ≤ r) :
    |avg t d - avg s d| ≤ (∑ i, |t i - s i|) * r := by
  have he : avg t d - avg s d = ∑ i, (t i - s i) * (d i - c) := by
    simp only [avg, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ht, hs]
    ring
  rw [he, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-!
## Solved problem on two populations

There are two stratum effects $`u,v`. The first stratum carries mass $`e` in the target population and $`f` in the source. Show exactly how much a change in composition can move the answer. Subtract the two mixtures and factor the result into $`(e-f)(u-v)`. Taking absolute values gives $`|e-f||u-v|`. If the effect barely varies, even a large compositional change moves the answer little.
-/

theorem shift_witness (e f u v : ℝ) :
    |mix e u v - mix f u v| = |e-f| * |u-v| := by
  rw [← abs_mul]
  unfold mix
  congr 1
  ring

/-!
The practical question is which covariates must be shared to make transport credible. Finer partitions can improve comparability while exposing new support gaps. The algebra identifies the quantities a study would have to control. It leaves the scientific choice of covariates to a defensible account of the two populations.

## Research seminar and further reading

For a semiparametric perspective read Edward Kennedy, [Semiparametric doubly robust targeted double machine learning](https://arxiv.org/abs/2203.06469). Locate the product remainder in a statistical error decomposition. What extra assumptions would turn a finite bias identity into a confidence statement? The algebra of this volume does not verify those sampling conditions.
-/

end CausalInference
