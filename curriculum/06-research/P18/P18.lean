import Mathlib.Tactic.NormNum

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

namespace DistributionFree

open Finset

variable {I J S Ω : Type*} [Fintype I] [Fintype J] [LinearOrder S] [Fintype Ω]

/-!
# Distribution-Free Inference

**Ranks, randomization and conformal risk**

The order of a row among its peers can be more useful than its measured value. Start with a counting argument that survives ties. Track exactly which transformations of a finite experiment turn that count into a probability guarantee.

## A route through the proofs

The catalogue preparation is P7. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. Counting before sampling

## A calibration puzzle

An analyst has two anomaly scores and enough evidence to reject the more surprising observation at level one half. Both scores happen to be seven. Is either observation the more surprising one? Sorting software can always return a first row. If file order records which point arrived last, the sort can also identify the test observation without using the data. A confidence statement should survive a change in file order.

The first task is purely deterministic. Given a finite set $`I` of positions, let $`n=|I|` and let $`x:I\to S` take values in a linearly ordered set. A large value signals disagreement with a proposed explanation. For each $`i` take the upper rank

$$`R_x(i)=|\{j\in I:x_j\ge x_i\}|.`

For an integer $`k\ge0`, mark the positions in $`A_k(x)=\{i:R_x(i)\le k\}`. A tie block gets the rank of its last member in descending order. No auxiliary choice is needed. A comparison function and a counter are enough to build this rule. A density, a moment and even a subtraction operation on the scores play no part in its definition.
-/

def upper (x : I → S) (i : I) : ℕ :=
  (univ.filter fun j => x i ≤ x j).card

def rejected (x : I → S) (k : ℕ) : Finset I :=
  univ.filter fun i => upper x i ≤ k

/-!
## The range of an upper rank

**Proposition.** Every defined upper rank lies between one and $`n`, inclusive.

**Proof.** The counted set contains the position itself, by reflexivity of the order. It lies inside the index set. Apply the two elementary cardinality bounds to this set. In Lean the chosen position doubles as a witness that the set is nonempty. If there are no positions, both universal statements hold vacuously.
-/

theorem upper_pos (x : I → S) (i : I) : 0 < upper x i := by
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩

theorem upper_bound (x : I → S) (i : I) : upper x i ≤ Fintype.card I :=
  (card_le_card (filter_subset _ _)).trans_eq card_univ

/-!
**Order reversal.** If $`x_i\le x_j`, then $`R_x(j)\le R_x(i)`. Indeed, every observation at least as large as $`x_j` is at least as large as $`x_i`. Counting the inclusion proves the assertion. This reversal is worth checking each time the score convention changes.
-/

theorem upper_antitone (x : I → S) {i j : I} (h : x i ≤ x j) :
    upper x j ≤ upper x i := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp ha).2⟩

/-!
## The counting theorem

**Theorem.** At most $`k` positions can be marked, including when scores coincide.

**Proof.** The empty marked set satisfies the assertion. Otherwise choose $`i` with smallest score among the marked positions. Every marked position belongs to the upper tail at $`i`. The size of that tail is $`R_x(i)`, bounded by $`k` because $`i` is marked. Thus one witnessed tail covers the entire rejection set.
-/

theorem capacity (x : I → S) (k : ℕ) : (rejected x k).card ≤ k := by
  by_cases h : (rejected x k).Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image (rejected x k) x h
    have hi' : upper x i ≤ k := (mem_filter.mp hi).2
    refine le_trans ?_ hi'
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hmin j hj⟩
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-!
A common attempted proof starts by arranging observations in a list. It then identifies ranks with list positions. This identification fails precisely at ties. The extremal proof remembers only the weakest marked score, and the inequality at that score includes the entire block. Later we can replace cardinality by an arbitrary nonnegative measure on the positions without changing the selection of a witness.

## Problems with solutions

**Problem.** A score is released only after rounding according to a nondecreasing map $`g:S\to T`. Can an individual upper rank decrease?

**Solution.** No. For each threshold $`x_i`, every $`j` with $`x_i\le x_j` still satisfies $`g(x_i)\le g(x_j)`. Taking cardinalities gives $`R_x(i)\le R_{g\circ x}(i)`. Rounding can include new points in the upper tail. The conclusion depends on using the same map for every position.
-/

theorem monotone_score {T : Type*} [LinearOrder T] (x : I → S)
    {g : S → T} (hg : Monotone g) (i : I) :
    upper x i ≤ upper (g ∘ x) i := by
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _, hg (mem_filter.mp ha).2⟩

/-!
**Problem.** Suppose the reporting map is strictly increasing. Identify precisely which upper ranks change.

**Solution.** None change. A strictly increasing map between linear orders reflects as well as preserves each weak comparison. Thus the two tail predicates coincide pointwise. The code simplifies the comparison under the finite filter before counting.
-/

theorem strict_score {T : Type*} [LinearOrder T] (x : I → S)
    {g : S → T} (hg : StrictMono g) (i : I) :
    upper (g ∘ x) i = upper x i := by
  simp [upper, hg.le_iff_le]

/-!
**Problem.** What is the outcome if every score has the same value $`v`?

**Solution.** For each position the tail predicate is true on the whole index set, so each upper rank is $`n`. A capacity bound alone says very little about how much of the available budget a rule actually spends.
-/

theorem flat_score (v : S) (i : I) :
    upper (fun _ : I => v) i = Fintype.card I := by
  simp [upper]

/-!
**Worked calculation.** Return to the two scores from the opening puzzle. With the two positions indexed by truth values, the rank of the true position is two for the pair of sevens. Change only the false position to two. Now the true position has rank one. Evaluating the two finite filters gives both assertions directly.
-/

theorem tied_pair :
    upper (fun _ : Bool => (7 : ℕ)) true = 2 ∧
      upper (fun b : Bool => if b then 7 else 2) true = 1 := by
  decide

/-!
# 2. Relabeling and the cost of ties

## Moving the distinguished observation

The notation $`x\circ e` is a useful guard against indexing mistakes. If $`e:J\to I` is a bijection, the observation now stored at $`j` came from $`e(j)`. When data are shuffled, the location being tested must be tracked in the same convention.

**Lemma.** For every $`i\in J`,

$$`R_{x\circ e}(i)=R_x(e(i)).`

**Proof.** Map an index $`j` from the left tail to $`e(j)`. The defining comparison says exactly that $`e(j)` belongs to the right tail. Conversely send $`a` to $`e^{-1}(a)`. Applying $`e` recovers $`a` and hence its comparison with $`e(i)`. These maps restrict to inverse bijections. Taking cardinalities establishes the formula, even with ties.
-/

theorem permutation_rank (x : I → S) (e : J ≃ I) (i : J) :
    upper (x ∘ e) i = upper x (e i) := by
  apply card_bij' (fun j _ => e j) (fun j _ => e.symm j)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  · intro j hj
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hj ⊢
    simpa using hj
  · intro j _
    exact e.symm_apply_apply j
  · intro j _
    exact e.apply_symm_apply j

/-!
There are two distinct roles for a permutation in this book. A permutation of positions changes an array. A permutation of possible worlds moves probability mass. A valid statistical argument must connect these two actions. The lemma just proved handles the first role.

## A reverse inequality from a missed position

**Theorem.** Suppose $`x` is injective and $`0\le k\le n`. Then $`|A_k(x)|=k`.

**Proof.** The counting theorem already gives one inequality. For the reverse inequality first suppose some position is unmarked. Among those unmarked choose $`i` with largest score. We know $`k<R_x(i)`. If $`j` lies in its upper tail and $`j\ne i`, then $`j` must be marked. Otherwise maximality gives $`x_j\le x_i`, and membership in the tail gives the opposite comparison. Injectivity then forces $`j=i`.

It follows that the entire tail is contained in the marked set together with $`i`. Consequently

$$`k<R_x(i)\le |A_k(x)|+1.`

Integrality gives $`k\le |A_k(x)|`. If no unmarked position exists the marked set has size $`n`, so the stipulated range of $`k` gives the same conclusion. The Lean proof makes the exceptional position explicit by inserting it into a finite set.
-/

theorem exact_capacity (x : I → S) (hx : Function.Injective x)
    {k : ℕ} (hk : k ≤ Fintype.card I) : (rejected x k).card = k := by
  classical
  apply le_antisymm (capacity x k)
  by_cases h : (univ.filter fun j => k < upper x j).Nonempty
  · obtain ⟨i, hi, hmax⟩ :=
      exists_max_image (univ.filter fun j => k < upper x j) x h
    have ht : k < upper x i := (mem_filter.mp hi).2
    have hs : (univ.filter fun j => x i ≤ x j) ⊆ insert i (rejected x k) := by
      intro j hj
      by_cases hji : j = i
      · exact mem_insert.mpr (Or.inl hji)
      refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, ?_⟩))
      by_contra! hbad
      have hji' := hmax j (mem_filter.mpr ⟨mem_univ _, hbad⟩)
      exact hji (hx (le_antisymm hji' (mem_filter.mp hj).2))
    have hb : upper x i ≤ (rejected x k).card + 1 :=
      (card_le_card hs).trans (card_insert_le _ _)
    omega
  · have hf : rejected x k = univ := by
      ext j
      simp only [rejected, mem_filter, mem_univ, true_and, iff_true]
      exact le_of_not_gt (fun hj => h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
    rw [hf, card_univ]
    exact hk

/-!
## Reading the two extremal proofs together

The proofs use different boundaries of the same cut. A minimum among the marked scores gives the upper bound. A maximum among the unmarked scores gives the lower bound. In the second argument an unmarked tie at the boundary could force several insertions. This locates the precise point where the distinctness hypothesis enters. Formalizing the cut avoids having to prove a separate library of sorting properties.

**Solved exercise.** A protocol proposes to break ties by assigning each file row its own secondary score. What remains to be established before the exact counting theorem can be used for inference?

**Solution.** At the deterministic level one must check injectivity of the composite scores in the chosen order. The theorem above then supplies the exact count. At the probabilistic level one must still verify that moving the tested position preserves the law and relabels the composite scores. Row numbers fixed in advance carry position information. The next construction separates these obligations and gives an explicit failure when the second obligation is missing.

# 3. From arrays to probability laws

## Two orders of summation

Use a finite space $`\Omega` of possible worlds with nonnegative masses $`p(w)`. Write $`M=\sum_w p(w)`. A probability law has $`M=1`. We keep $`M` available because restricting a law to a stratum will usually change it. In world $`w` the score vector is $`s(w)`. Write

$$`L_k(x,i)=\mathbf{1}\{R_x(i)\le k\},\qquad E_i=\sum_w p(w)L_k(s(w),i).`
-/

noncomputable def loss (x : I → S) (k : ℕ) (i : I) : ℝ :=
  if upper x i ≤ k then 1 else 0

noncomputable def errorMass (p : Ω → ℝ) (s : Ω → I → S)
    (k : ℕ) (i : I) : ℝ := ∑ w, p w * loss (s w) k i

/-!
The loss takes real values zero and one. Thus $`E_i` measures marked mass at a fixed position. For a single array the sum of its losses is the number marked, since each member of the filtered set contributes one and all other terms vanish.
-/

theorem loss_sum (x : I → S) (k : ℕ) :
    ∑ i, loss x k i = ((rejected x k).card : ℝ) := by
  exact sum_boole (fun i => upper x i ≤ k) univ

/-!
**Accounting identity.** The sum of all position errors is the weighted average, with total mass $`M`, of the numbers marked.

$$`\sum_i E_i=\sum_w p(w)|A_k(s(w))|.`

**Proof.** Expand $`E_i` and commute the two finite sums. In each world take the common scalar $`p(w)` outside the sum over positions. Apply the indicator count. This identity remains valid for signed weights.
-/

theorem total_error (p : Ω → ℝ) (s : Ω → I → S) (k : ℕ) :
    ∑ i, errorMass p s k i = ∑ w, p w * ((rejected (s w) k).card : ℝ) := by
  unfold errorMass
  rw [sum_comm]
  simp only [← mul_sum, loss_sum]

/-!
**Budget inequality.** For nonnegative masses, $`\sum_i E_i\le Mk`. Apply the deterministic capacity in every world, multiply by its nonnegative mass, then sum. This is the first step that uses the sign of the weights.
-/

theorem error_budget {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (s : Ω → I → S) (k : ℕ) :
    ∑ i, errorMass p s k i ≤ (∑ w, p w) * (k : ℝ) := by
  rw [total_error, sum_mul]
  exact sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (capacity (s w) k)) (hp w)

/-!
## A finite form of exchangeability

Fix a test position $`t`. For every $`i` suppose we can exhibit a bijection $`e` of worlds and a permutation $`r` of positions with

$$`r(t)=i,\qquad p(e(w))=p(w),\qquad s(e(w))=s(w)\circ r.`

We call this a symmetry witness at $`i`. The pair can depend on $`i`. A full action of the symmetric group would provide many more witnesses than needed. Our finite formulation asks directly for the witnesses used by the proof. For an arbitrary representation of a law on atoms, equality in distribution alone need not supply a bijection of those particular atoms.
-/

def Symmetry (p : Ω → ℝ) (s : Ω → I → S) (t : I) : Prop :=
  ∀ i : I, ∃ (e : Equiv.Perm Ω) (r : Equiv.Perm I),
    r t = i ∧ (∀ w, p (e w) = p w) ∧ (∀ w, s (e w) = s w ∘ r)

/-!
**Lemma.** Under these hypotheses $`E_t=E_i` for each $`i`.

**Proof.** In the sum defining $`E_t`, replace its world variable by $`e(w)`. This is an exact enumeration because $`e` is bijective. The mass at $`e(w)` is $`p(w)`. By the relabeling lemma the rank tested there is the rank at $`r(t)=i` in world $`w`. Hence the terms after substitution are those of $`E_i`.
-/

theorem invariant_error {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry p s t) (k : ℕ) (i : I) :
    errorMass p s k t = errorMass p s k i := by
  obtain ⟨e, r, ht, hp, hs⟩ := H i
  unfold errorMass
  rw [← Equiv.sum_comp e (fun w => p w * loss (s w) k t)]
  apply sum_congr rfl
  intro w _
  simp only [hp, hs, loss, permutation_rank, ht]

/-!
Summing these equalities over $`i` gives $`\sum_i E_i=nE_t`. The natural number $`n` here is coerced to a real scalar. The formal statement records this conversion in the simplification of a constant sum.
-/

theorem symmetry_sum {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry p s t) (k : ℕ) :
    ∑ i, errorMass p s k i = Fintype.card I * errorMass p s k t := by
  calc
    _ = ∑ _i : I, errorMass p s k t := sum_congr rfl fun i _ =>
      (invariant_error H k i).symm
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-!
## Validity and exact size

**Theorem.** Under symmetry and nonnegative masses, $`nE_t\le Mk`.

**Proof.** Replace the sum of errors in the budget inequality by the constant sum from the preceding lemma. The two ingredients have independent meanings. Counting limits the total number of poor positions and the probability model protects the particular position selected for deployment.
-/

theorem rank_valid {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry p s t) (hp : ∀ w, 0 ≤ p w) (k : ℕ) :
    Fintype.card I * errorMass p s k t ≤ (∑ w, p w) * (k : ℝ) := by
  rw [← symmetry_sum H]
  exact error_budget hp s k

/-!
**Exact version.** If the scores are injective in every world and $`k\le n`, the identity becomes $`nE_t=Mk`. In the accounting identity replace each cardinality by $`k` using exact capacity, then factor out $`k`. The formal equality even holds for signed weights satisfying the same symmetries because this proof uses only equalities.
-/

theorem rank_exact {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry p s t) (hinj : ∀ w, Function.Injective (s w))
    {k : ℕ} (hk : k ≤ Fintype.card I) :
    Fintype.card I * errorMass p s k t = (∑ w, p w) * (k : ℝ) := by
  rw [← symmetry_sum H, total_error, sum_mul]
  exact sum_congr rfl fun w _ => by rw [exact_capacity (s w) (hinj w) hk]

/-!
**Level choice.** For a probability law choose a natural number $`k` satisfying $`k\le n\alpha`. Then $`E_t\le\alpha`. Indeed $`M=1`, and $`n` is positive since $`t` exists. Cancel this positive scalar in the inequality $`nE_t\le k\le n\alpha`. A protocol can choose the greatest permissible integer to minimize the unused part of the budget. The theorem accepts any permissible choice.
-/

theorem level_control {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry p s t) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    {k : ℕ} {α : ℝ} (hk : (k : ℝ) ≤ Fintype.card I * α) :
    errorMass p s k t ≤ α := by
  have h := rank_valid H hp k
  rw [h1, one_mul] at h
  have hn : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨t⟩)
  exact le_of_mul_le_mul_left (h.trans hk) hn

variable {Y : Type*}

/-!
## A failure with a single possible world

**Solved problem.** Does the counting theorem by itself guarantee a level of one half for a fixed position of a pair?

**Solution.** Put mass one on a single world, with score seven at the tested true position and two at the false position. With $`k=1` the tested position is marked in the only possible world. Its error mass is one. The calculation uses the same rank as in the first chapter. No relabeling of this single world can exchange two unequal scores. The construction isolates a statistical failure even when the counting calculation is exact.
-/

theorem adversary :
    errorMass (fun _ : Unit => 1)
      (fun _ b => if b = true then 7 else (2 : ℕ)) 1 true = 1 := by
  have h : upper (fun b : Bool => if b = true then 7 else (2 : ℕ)) true = 1 := by
    decide
  simp [errorMass, loss, h]

/-!
# 4. Inverting a test into a prediction set

## What the candidate changes

Suppose the label of the tested observation has yet to be revealed. For a candidate label $`y` compute an array $`s_y` by completing the data with that label. One possible rule is to use absolute residuals against a predictor trained on a separate sample. Another is to refit on each completed data set. In the second protocol a changed label can alter every score. Both protocols raise the same mathematical question. What symmetries hold for the array formed using the actual label?

Given a label space $`Y` and $`s:Y\to(I\to S)`, define the prediction region by inverting the test,

$$`C_k=\{y\in Y:k<R_{s_y}(t)\}.`

The label space can be infinite. Our sampling space of worlds remains finite. The inversion describes which candidates are accepted, leaving the computational task of enumerating or representing that set to the application.
-/

def region (scores : Y → I → S) (k : ℕ) (t : I) : Set Y :=
  {y | k < upper (scores y) t}

/-!
## Shape constraints that need no probability

**Nestedness.** For $`k\le l`, one has $`C_l\subseteq C_k`. If a candidate's rank is larger than $`l`, transitivity makes it larger than $`k`. This direction is easy to reverse by mistake because increasing the rejection budget makes acceptance harder.
-/

theorem nested (scores : Y → I → S) {k l : ℕ} (hl : k ≤ l) (t : I) :
    region scores l t ⊆ region scores k t :=
  fun _ hy => lt_of_le_of_lt hl hy

/-!
**Effect of coarsening.** Replacing every array by its image under the same nondecreasing map can only enlarge the prediction region at fixed $`k`. Start with an accepted label. The upper rank of its completed score cannot decrease by the monotone score lemma. Its rank therefore still exceeds $`k`.
-/

theorem coarsening {T : Type*} [LinearOrder T] (scores : Y → I → S)
    {g : S → T} (hg : Monotone g) (k : ℕ) (t : I) :
    region scores k t ⊆ region (fun y => g ∘ scores y) k t := by
  intro y hy
  exact lt_of_lt_of_le hy (monotone_score (scores y) hg t)

/-!
**Solved design problem.** An interface rounds displayed residuals. Should a set computed after this rounding be described as equally selective?

**Solution.** Nestedness controls how a change of threshold changes the region. The coarsening theorem controls a change of reporting scale at fixed threshold. It gives containment in the enlarged direction only. For strict containment at the level of a candidate, use the pair from the first calculation and $`k=1`. Mapping both scores to seven changes the tested rank from one to two, so this candidate switches from rejected to accepted. The proof uses the two evaluated ranks and the defining strict inequality.

## Truth enters exactly once

Let the candidate routine now depend on the world, so $`s(w,y)` is a score array. Write $`Y(w)` for the actual label and $`x(w)=s(w,Y(w))` for the truthful array. In a deployment, the routine must be computable without looking at the hidden truth. This requirement concerns the information available to the application. The following identity only concerns the acceptance event.

**Miscoverage identity.** The mass of worlds in which $`Y(w)` fails to belong to the region equals $`E_t` computed on $`x`.

**Proof.** Fix a world and split on membership. On membership the rank strictly exceeds $`k` and the loss vanishes. On nonmembership the rank is at most $`k` and the loss is one. Multiplying by $`p(w)` in each case gives the contribution to missed mass. Sum over worlds. The decision procedure in the statement is simply for membership of the true label in a particular world.
-/

theorem miscoverage (p : Ω → ℝ) (scores : Ω → Y → I → S) (y : Ω → Y)
    (t : I) (k : ℕ)
    [dec : DecidablePred (fun w => y w ∈ region (scores w) k t)] :
    (∑ w, if y w ∈ region (scores w) k t then 0 else p w) =
      errorMass p (fun w => scores w (y w)) k t := by
  apply sum_congr rfl
  intro w _
  by_cases h : y w ∈ region (scores w) k t
  · rw [ite_eq_left h]
    have h' : k < upper (scores w (y w)) t := h
    simp [loss, not_le.mpr h']
  · rw [ite_eq_right h]
    have h' : upper (scores w (y w)) t ≤ k := le_of_not_gt h
    simp [loss, h']

/-!
**Conformal prediction theorem.** Take a probability law on worlds, an integer $`k\le n\alpha` and symmetry witnesses for the truthful array $`x`. Then the probability that the region misses the true label is at most $`\alpha`.

**Proof.** Use the miscoverage identity and apply level control to $`x`. There is no step requiring a probability law under each incorrect candidate. This matters in problems where a fitted model can behave quite differently when supplied with a false label.
-/

theorem conformal (p : Ω → ℝ) (scores : Ω → Y → I → S) (y : Ω → Y)
    (t : I) (k : ℕ) (α : ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (H : Symmetry p (fun w => scores w (y w)) t)
    (hk : (k : ℝ) ≤ Fintype.card I * α)
    [dec : DecidablePred (fun w => y w ∈ region (scores w) k t)] :
    (∑ w, if y w ∈ region (scores w) k t then 0 else p w) ≤ α := by
  rw [miscoverage]
  exact level_control H hp h1 hk

variable {G : Type*} [Group G] [Fintype G] [MulAction G Ω]

/-!
## A valid route to conditioning

Marginal coverage averages across all worlds. A reader might want the same guarantee on a subgroup $`A`. Define $`p_A(w)=p(w)` on $`A` and zero elsewhere. The total mass of this restriction is the subgroup probability. No normalization is required in the cross-multiplied guarantee.
-/

noncomputable def restrictMass (p : Ω → ℝ) (A : Ω → Prop)
    [DecidablePred A] (w : Ω) : ℝ := if A w then p w else 0

/-!
**Theorem.** If for every position the chosen symmetry witness also preserves the truth of $`A(w)`, then

$$`nE_t(p_A)\le k\sum_w p_A(w).`

**Proof.** Under each witness, both factors of the restricted mass are preserved. The original mass is unchanged and the event indicator agrees before and after transformation. The restricted masses are nonnegative, so rank validity applies directly. With positive subgroup mass the inequality bounds the conditional error by $`k/n`. When the mass vanishes it is a statement about zero mass only.
-/

theorem stratified {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (hp : ∀ w, 0 ≤ p w) (A : Ω → Prop) [DecidablePred A]
    (H : ∀ i : I, ∃ (e : Equiv.Perm Ω) (r : Equiv.Perm I),
      r t = i ∧ (∀ w, p (e w) = p w) ∧ (∀ w, s (e w) = s w ∘ r) ∧
      (∀ w, A (e w) ↔ A w)) (k : ℕ) :
    Fintype.card I * errorMass (restrictMass p A) s k t ≤
      (∑ w, restrictMass p A w) * (k : ℝ) := by
  apply rank_valid
  · intro i
    obtain ⟨e, r, ht, h, hs, ha⟩ := H i
    refine ⟨e, r, ht, ?_, hs⟩
    intro w
    simp only [restrictMass, h, ha]
  · intro w
    unfold restrictMass
    split
    · exact hp w
    · exact le_rfl

/-!
**Solved audit.** A researcher examines every failed prediction and defines the subgroup after looking at those failures. Which line of the proof now needs evidence?

**Solution.** The equality of event indicators under the witness must be checked. Preserving the multiset of scores provides no direct reason for a failure at a designated position to stay a failure there. In contrast, a subgroup specified by a property of the whole multiset has precisely the invariance needed whenever the witness permutes the scores. To apply the theorem in an actual study, record the event and the transformations that preserve it before interpreting the conditional bound.

# 5. Randomization over a finite group

## Turning a null model into an array

A finite group $`G` acts on the world space on the left. We write $`gw` for the transformed world. A null model assigns the same mass to $`gw` and $`w` for every $`g`. Think of a design that regards certain relabelings of experimental units as equally plausible. Which relabelings are admissible is a substantive modeling question. The proof begins once the invariance has been specified.

For a statistic $`T` define the orbit array

$$`x(w)_g=T(gw),\qquad g\in G.`

The identity element is the tested position. The array records transformations with multiplicity. Distinct transformations can produce the same world, and distinct worlds can have equal statistic values. There is no instruction to discard duplicates.
-/

def orbit (G : Type*) [Group G] [MulAction G Ω] (T : Ω → S) (w : Ω) (g : G) : S :=
  T (g • w)

/-!
## The side of multiplication

For a fixed $`g`, the map $`w\mapsto gw` is bijective with inverse $`w\mapsto g^{-1}w`. Each composition acts by the identity since the action respects group multiplication. The explicit permutation packages precisely these inverse equations.
-/

def actPerm (g : G) : Equiv.Perm Ω where
  toFun := fun w => g • w
  invFun := fun w => g⁻¹ • w
  left_inv := by intro w; simp only [← mul_smul, inv_mul_cancel, one_smul]
  right_inv := by intro w; simp only [← mul_smul, mul_inv_cancel, one_smul]

/-!
**Lemma.** The orbit array admits symmetry witnesses at the identity.

**Proof.** Fix the target position $`g`. Use the preceding permutation of worlds and let $`r(h)=hg` on positions. This is a bijection by right multiplication and $`r(1)=g`. Null invariance gives preservation of mass. For the array relation, calculate

$$`x(gw)_h=T(h(gw))=T((hg)w)=x(w)_{r(h)}.`

Thus the action on worlds is on the left and the relabeling of the array uses multiplication on the right. Commutativity was never used. The distinction matters for permutation groups.
-/

omit [LinearOrder S] [Fintype Ω] [Fintype G] in
theorem orbit_symmetry (T : Ω → S) {p : Ω → ℝ}
    (hp : ∀ (g : G) (w : Ω), p (g • w) = p w) :
    Symmetry p (orbit G T) 1 := by
  intro g
  refine ⟨actPerm g, Equiv.mulRight g, one_mul g, hp g, ?_⟩
  intro w
  funext h
  change T (h • g • w) = T ((h * g) • w)
  rw [mul_smul]

/-!
## The exhaustive randomization test

**Theorem.** Suppose the invariant masses form a probability law. Mark the observed statistic if at most $`k` transformations give a statistic at least as large as the observed one. If $`k\le |G|\alpha`, the null rejection probability is at most $`\alpha`.

**Proof.** The statistic in the identity position equals the observed statistic by the identity action. The rejection count is its upper rank in the orbit array. Apply level control with the witnesses just constructed.
-/

theorem randomization_test (T : Ω → S) {p : Ω → ℝ}
    (hp : ∀ (g : G) (w : Ω), p (g • w) = p w) (h0 : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) {k : ℕ} {α : ℝ}
    (hk : (k : ℝ) ≤ Fintype.card G * α) :
    errorMass p (orbit G T) k 1 ≤ α :=
  level_control (orbit_symmetry T hp) h0 h1 hk

/-!
**Solved problem.** A test implementation omits the identity when making its list of transformed statistics. Can its raw upper count be used in the displayed theorem?

**Solution.** The proved test explicitly includes the observed statistic as the identity entry. Omitting it changes the tail being counted, since the self-comparison always succeeds. Restore the identity and use the size of the complete group when deciding the allowable integer cutoff. A list generated by sampling only some transformations calls for its own sampling argument. A weighted alternative appears after the next chapter.

# 6. Measuring the failure of symmetry

## Two laws on the same atoms

Suppose a reference design $`q` has the required symmetry, while a deployment law $`p` places extra mass on some configurations. Keep the score function fixed across this comparison. Define the one-sided surplus

$$`D(p,q)=\sum_{w\in\Omega}\max\{p(w)-q(w),0\}.`

This quantity is explicit on a finite space. It can be used with unnormalized weights too. The direction matters in the next proof because we want an upper bound for the error under the first law.
-/

noncomputable def surplus (p q : Ω → ℝ) : ℝ :=
  ∑ w, max (p w - q w) 0

/-!
**Change of law.** At the same position and cutoff,

$$`E_t(p)\le E_t(q)+D(p,q).`

**Proof.** At a marked world the difference in the two contributions is $`p(w)-q(w)`, bounded by its positive part. At an unmarked world the difference is zero, also bounded by the positive part. Sum these inequalities over all worlds. No sign assumption is needed for this algebraic comparison.
-/

theorem drift (p q : Ω → ℝ) (s : Ω → I → S) (k : ℕ) (t : I) :
    errorMass p s k t ≤ errorMass q s k t + surplus p q := by
  unfold errorMass surplus
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  unfold loss
  split
  · simp only [mul_one]
    linarith [le_max_left (p w - q w) 0]
  · simp

/-!
**Reference bound.** If $`q` is an invariant probability law for the score array, $`k\le n\alpha` implies $`E_t(p)\le\alpha+D(p,q)`. Combine the change of law with the level guarantee under $`q`. To interpret the left side as a probability, use a normalized nonnegative deployment law. The code leaves the purely algebraic conclusion available for more general $`p` as well.
-/

theorem robust {p q : Ω → ℝ} {s : Ω → I → S} {t : I}
    (H : Symmetry q s t) (hq : ∀ w, 0 ≤ q w) (h1 : ∑ w, q w = 1)
    {k : ℕ} {α : ℝ} (hk : (k : ℝ) ≤ Fintype.card I * α) :
    errorMass p s k t ≤ α + surplus p q :=
  (drift p q s k t).trans (add_le_add (level_control H hq h1 hk) le_rfl)

/-!
## Comparing transformed worlds directly

A reference law with exact symmetry may itself be hard to specify. An alternative experiment is to compare the actual law to its own relabelings. Assume a bijection $`e` on worlds and a permutation $`r` on positions satisfy the score relation $`s(e(w))=s(w)\circ r` and $`r(t)=i`. We make no claim about the preservation of mass.

**Transport lemma.** For such a pair,

$$`E_t(p)\le E_i(p)+D(p\circ e,p).`

**Proof.** Substitute $`e(w)` for the variable of the sum defining $`E_t(p)`. The loss becomes that of position $`i` by the relabeling lemma. The weight attached to it is now $`p(e(w))`. Consequently the transformed sum is exactly $`E_i(p\circ e)`. Apply the change of law at position $`i`. The order of arguments in the surplus follows directly from the substitution.
-/

theorem transport_error (p : Ω → ℝ) (s : Ω → I → S) (k : ℕ) (t i : I)
    (e : Equiv.Perm Ω) (r : Equiv.Perm I) (ht : r t = i)
    (hs : ∀ w, s (e w) = s w ∘ r) :
    errorMass p s k t ≤ errorMass p s k i + surplus (p ∘ e) p := by
  have he : errorMass p s k t = errorMass (p ∘ e) s k i := by
    unfold errorMass
    rw [← Equiv.sum_comp e (fun w => p w * loss (s w) k t)]
    apply sum_congr rfl
    intro w _
    simp only [hs, loss, permutation_rank, ht, Function.comp_apply]
  rw [he]
  exact drift _ _ _ _ _

/-!
**Theorem.** Let $`p` be a probability law. Suppose each position $`i` admits a pair $`(e_i,r_i)` with the preceding score relation. Then

$$`nE_t(p)\le k+\sum_i D(p\circ e_i,p).`

**Proof.** Write $`nE_t(p)` as a constant sum. Apply the transport lemma separately in each summand and collect the surpluses. The remaining sum is the sum of position errors. Its upper bound $`k` follows from the deterministic capacity averaged under $`p`, without any symmetry requirement on the law.
-/

theorem asymmetric {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (e : I → Equiv.Perm Ω) (r : I → Equiv.Perm I)
    (ht : ∀ i, r i t = i) (hs : ∀ i w, s (e i w) = s w ∘ r i) (k : ℕ) :
    Fintype.card I * errorMass p s k t ≤
      (k : ℝ) + ∑ i, surplus (p ∘ e i) p := by
  have b := error_budget hp s k
  rw [h1, one_mul] at b
  calc
    _ = ∑ _i : I, errorMass p s k t := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, (errorMass p s k i + surplus (p ∘ e i) p) :=
      sum_le_sum fun i _ => transport_error p s k t i (e i) (r i) (ht i) (hs i)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add b le_rfl

/-!
## A research design problem

**Question.** Two families of relabelings implement the same moves of the tested position. The first gives a smaller surplus for some positions and the second for the others. Is the choice of family forced to be global?

**Solution.** The theorem requires a witness for each position separately. At any index one may supply either pair, with its associated score identity. No compatibility of witnesses for different indices occurs in the summation proof. Thus an audit can minimize the contribution at each position among available valid witnesses. A data-dependent choice made separately at each world requires new evidence that the resulting world map is still a bijection. This last requirement is precisely what justifies reindexing the sum.

This result is a finite way to study the robustness question explored in Barber, Candès, Ramdas and Tibshirani, *Conformal prediction beyond exchangeability*. The proof here works with atom masses and exact score relabelings. Extending it to a fitted score that changes under reordering requires accounting for the induced changes of the scores themselves.

# 7. Weighted tails and a random anchor

## Changing the sampling unit

The upper rank gives each position a unit of mass. In a nonuniform design a selected position might instead have probability $`a_i`. For nonnegative weights and a fixed score array let

$$`W_x(i)=\sum_{j:x_i\le x_j}a_j.`

A position is now marked at threshold $`b` if $`W_x(i)\le b`. There is no division in this rule. For probability weights the quantity $`W_x(i)` is a weighted upper-tail probability. For general masses the threshold must use the same units as the masses.
-/

noncomputable def tailWeight (x : I → S) (a : I → ℝ) (i : I) : ℝ :=
  ∑ j ∈ univ.filter (fun j => x i ≤ x j), a j

/-!
**Weighted capacity.** For any $`b\ge0`,

$$`\sum_{i:W_x(i)\le b}a_i\le b.`

**Proof.** If there are marked positions, choose a marked position of minimum score. Its upper tail contains every marked position. Since all the weights are nonnegative, the mass of the marked set is no larger than that of this tail. The chosen position is marked, so its tail mass is at most $`b`. In the empty case use $`0\le b`. The finite sum comparison in Lean asks explicitly for nonnegativity on the extra points of the larger set.
-/

theorem weighted_capacity (x : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (b : ℝ) (hb : 0 ≤ b) :
    ∑ i ∈ univ.filter (fun i => tailWeight x a i ≤ b), a i ≤ b := by
  let A := univ.filter fun i => tailWeight x a i ≤ b
  by_cases h : A.Nonempty
  · obtain ⟨i, hi, hmin⟩ := exists_min_image A x h
    have hi' : tailWeight x a i ≤ b := (mem_filter.mp hi).2
    refine le_trans ?_ hi'
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, hmin j hj⟩
    · exact fun j _ _ => ha j
  · change ∑ i ∈ A, a i ≤ b
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    exact hb

/-!
**Mixture theorem.** Sample a world according to a probability law $`p`. In each world use an array $`s(w)` and a possibly different nonnegative weight vector $`a(w)`. The expected marked mass is at most $`b`.

**Proof.** Apply weighted capacity in each world, multiply by $`p(w)` and sum. The common upper bound averages to $`b` because $`\sum_w p(w)=1`. If each vector is also normalized, this is the probability of marking an index drawn from its specified conditional distribution given the world. Normalization of these vectors is needed only for this probability interpretation.
-/

theorem weighted_mixture (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (s : Ω → I → S) (a : Ω → I → ℝ)
    (ha : ∀ w i, 0 ≤ a w i) (b : ℝ) (hb : 0 ≤ b) :
    ∑ w, p w * (∑ i ∈ univ.filter (fun i =>
      tailWeight (s w) (a w) i ≤ b), a w i) ≤ b := by
  calc
    _ ≤ ∑ w, p w * b := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (weighted_capacity (s w) (a w) (ha w) b hb) (hp w)
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-!
## A seemingly awkward inverse

The group test suggests putting more weight on transformations of scientific interest. An arbitrary weighting, however, singles out positions in the orbit array while the observed identity remains fixed. To make the observed position random, introduce an independent anchor $`g` with law $`a` on $`G`. First move the observed world $`w` to $`g^{-1}w`. Then compute the weighted upper tail of the orbit array there at position $`g`. Reject if that mass is at most $`b`.

At the sampled anchor, the orbit statistic evaluates the original observation, since $`g(g^{-1}w)=w`. The remaining entries involve relative transformations $`hg^{-1}`. An implementer can therefore evaluate a tail against the observed statistic after a single random choice of anchor. In particular there is no need for the support of $`a` itself to form a subgroup.

**Random-anchor theorem.** Suppose $`p` is an invariant probability law on worlds, $`a` is nonnegative and $`b\ge0`. The joint marked mass for this procedure is at most $`b`. When $`a` is a probability law, this bounds the actual rejection probability.

**Proof.** Write the joint mass as a sum over anchors followed by a sum over worlds. For the inner sum at fixed $`g`, substitute $`w=gv`. The acting permutation is bijective and null invariance changes $`p(gv)` to $`p(v)`. The inverse in the score computation cancels, leaving the orbit array at $`v`. The tested position remains $`g`.

Interchange the sums. For each fixed $`v` the sum over $`g` is now precisely the mass of marked positions using the single array $`x(v)` and weights $`a`. The mixture theorem bounds its expectation by $`b`. The Lean proof performs the substitution before it commutes the sums. This order prevents a world transformation depending on $`g` from being treated as one common transformation.
-/

theorem random_anchor (T : Ω → S) (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (hinv : ∀ (g : G) (w : Ω), p (g • w) = p w)
    (a : G → ℝ) (ha : ∀ g, 0 ≤ a g) (b : ℝ) (hb : 0 ≤ b) :
    (∑ g, ∑ w, p w * (if tailWeight (orbit G T (g⁻¹ • w)) a g ≤ b
      then a g else 0)) ≤ b := by
  calc
    _ = ∑ g, ∑ w, p w * (if tailWeight (orbit G T w) a g ≤ b
        then a g else 0) := by
      apply sum_congr rfl
      intro g _
      rw [← Equiv.sum_comp (actPerm (Ω := Ω) g)
        (fun w => p w * (if tailWeight (orbit G T (g⁻¹ • w)) a g ≤ b
          then a g else 0))]
      apply sum_congr rfl
      intro w _
      change p (g • w) * (if tailWeight (orbit G T (g⁻¹ • g • w)) a g ≤ b
        then a g else 0) = _
      rw [hinv, ← mul_smul, inv_mul_cancel, one_smul]
    _ ≤ b := by
      rw [sum_comm]
      simp only [← mul_sum, ← sum_filter]
      exact weighted_mixture p hp h1 (orbit G T) (fun _ => a) (fun _ => ha) b hb

/-!
**Solved problem.** Why does the proof permit some transformation probabilities to vanish?

**Solution.** The only weight comparison comes from summing over a subset of an upper tail. Nonnegativity suffices in that comparison. A position with zero weight contributes nothing in either sum. No ratio by a position weight appears. This observation also identifies the scope of the result. Arbitrary weights are permitted together with the sampled anchor in this design. A fixed identity with an arbitrarily reweighted list is a different procedure.

The design is a finite group-action version of the question studied by Ramdas, Barber, Candès and Tibshirani in *Permutation tests using arbitrary permutation distributions*. Our argument exhibits the link to conformal prediction by passing through the same extremal upper-tail proof.

# 8. Controlling a loss beyond miscoverage

## A family of calibration problems

Coverage counts whether an error occurred. A scientific application may care about its magnitude. A set-valued detector, for example, could be evaluated by the fraction of relevant features that it misses. Enlarging a reported set can then decrease loss in several steps.

Let $`S` be a linearly ordered set of tuning parameters. At position $`j` the loss curve is $`L_j:S\to\mathbb R` and is antitone, so larger parameter values give smaller or equal losses. Imagine leaving out position $`i` and selecting a tuning value $`u_i` on the remaining observations. We want a bound on the sum of the losses incurred on the held-out positions,

$$`\sum_j L_j(u_j).`

Each term uses a different parameter. The calibration procedure at position $`i` sees the sum over $`j\ne i` evaluated at $`u_i`. For an upper bound $`B` on the missing term, require that the calibrated sum plus $`B` is at most a common budget $`c`. The code writes the sum over remaining positions as the full sum minus the missing term. This form also covers a single position.

## The diagonal lemma

**Theorem.** Suppose $`I` is nonempty, each loss is antitone and every $`i` satisfies

$$`L_i(u_i)\le B,\qquad \sum_j L_j(u_i)-L_i(u_i)+B\le c.`

Then $`\sum_j L_j(u_j)\le c`.

**Proof.** Choose $`i` minimizing $`u_i`. For every $`j`, antitonicity gives $`L_j(u_j)\le L_j(u_i)`. This compares the diagonal of the array of losses to one common column. Sum over $`j`. Adding the given upper bound for the omitted term to the calibration inequality yields $`\sum_j L_j(u_i)\le c`. Chaining the two estimates gives the result. A designated position $`t` suffices as the witness of nonemptiness.
-/

theorem diagonal_budget (L : I → S → ℝ) (u : I → S) (t : I)
    (mono : ∀ i, Antitone (L i)) (B c : ℝ)
    (bound : ∀ i, L i (u i) ≤ B)
    (cal : ∀ i, (∑ j, L j (u i)) - L i (u i) + B ≤ c) :
    ∑ j, L j (u j) ≤ c := by
  obtain ⟨i, _, hmin⟩ := exists_min_image univ u ⟨t, mem_univ t⟩
  calc
    _ ≤ ∑ j, L j (u i) :=
      sum_le_sum fun j hj => mono j (hmin j hj)
    _ ≤ c := by linarith [cal i, bound i]

/-!
**Solved problem.** Does a proof of this kind require choosing the smallest feasible parameter separately in every calibration problem?

**Solution.** No. In the proof, the minimization is performed over the finite collection of already selected values. The only properties checked for the selected values are the displayed calibration and missing-term inequalities. A search method may return any feasible value. Existence of a feasible value is a separate obligation. If the inequalities fail, the lemma offers no fallback guarantee.

## Expected risk at the designated position

Restore the world variable $`w`. The loss curves and the selected parameters can now vary across worlds. Suppose $`p` is a probability law and the array of diagonal losses

$$`d(w)_i=L_{w,i}(u_{w,i})`

admits symmetry witnesses at $`t`. This is a requirement on the output of the complete fitting and calibration procedure. It makes no reference to a parametric noise model. Let the common budget in the diagonal lemma be $`n\alpha` in every world.

**Risk theorem.** Under the stated conditions the expected held-out loss at $`t` satisfies

$$`\sum_w p(w)L_{w,t}(u_{w,t})\le\alpha.`

**Proof.** Multiply the expected loss by $`n`, which is positive because $`t` exists. Write the product as a sum of identical expectations indexed by $`i`. In the $`i`th term use its symmetry witness to reindex worlds. Mass preservation and the diagonal-array relation turn that term into the expected loss at $`i`.

Commute the finite sums. Inside each world the sum of diagonal losses is at most $`n\alpha` by the diagonal lemma. Multiply by nonnegative masses and sum. Normalization gives an upper bound $`n\alpha`. Cancel $`n` to conclude.
-/

theorem risk_control (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (L : Ω → I → S → ℝ) (u : Ω → I → S) (t : I)
    (H : Symmetry p (fun w i => L w i (u w i)) t)
    (mono : ∀ w i, Antitone (L w i)) (B α : ℝ)
    (bound : ∀ w i, L w i (u w i) ≤ B)
    (cal : ∀ w i, (∑ j, L w j (u w i)) - L w i (u w i) + B ≤
        Fintype.card I * α) :
    ∑ w, p w * L w t (u w t) ≤ α := by
  have hn : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨t⟩)
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = ∑ _i : I, ∑ w, p w * L w t (u w t) := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ i, ∑ w, p w * L w i (u w i) := by
      apply sum_congr rfl
      intro i _
      obtain ⟨e, r, ht, h, hs⟩ := H i
      rw [← Equiv.sum_comp e (fun w => p w * L w t (u w t))]
      apply sum_congr rfl
      intro w _
      have ht' : L (e w) t (u (e w) t) = L w (r t) (u w (r t)) := congrFun (hs w) t
      rw [h, ht', ht]
    _ ≤ ∑ w, p w * (Fintype.card I * α) := by
      rw [sum_comm]
      simp only [← mul_sum]
      exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (diagonal_budget (L w) (u w) t (mono w) B _ (bound w) (cal w)) (hp w)
    _ = _ := by rw [← sum_mul, h1, one_mul]

/-!
## What remains to be checked in applications

A proposed detector must specify a nested rule or another reason for antitonicity. It must produce tuning parameters satisfying the budget and exhibit symmetry of the resulting held-out losses. These are three different tasks. In particular, a fit that treats one row specially can obstruct the final step even if every calibration inequality is feasible.

The method takes its motivation from Angelopoulos, Bates, Fisch, Lei and Schuster, *Conformal Risk Control*. We have proved a finite certificate for selected tuning parameters. We have left out existence questions for optimization over a continuum and convergence questions for repeated use on a dependent time series. A precise research direction is to quantify how the expected bound changes if fitted loss curves only approximately respect the same transformations used to compare worlds. The earlier surplus argument controls the change in atom masses. Variation of the loss values would need its own estimate.

# 9. From a probability guarantee to a deployment audit

## Which boundary cases matter?

The counting proof can be checked against two operational decisions. The first is whether to round scores. The second is whether to keep a duplicate record of the observed statistic in a randomization list. We can state precisely where each decision enters the acceptance rule.
-/

theorem rounding_switch :
    () ∉ region (fun _ : Unit => fun b : Bool => if b then 7 else (2 : ℕ)) 1 true ∧
    () ∈ region (fun _ : Unit => fun _ : Bool => (7 : ℕ)) 1 true := by
  change ¬ (1 < upper (fun b : Bool => if b then 7 else (2 : ℕ)) true) ∧
    1 < upper (fun _ : Bool => (7 : ℕ)) true
  rw [tied_pair.1, tied_pair.2]
  decide

/-!
The first calculation proves strict enlargement for a single candidate. Its original rank is one and its rounded rank is two, so the cutoff one separates the two decisions.

**Removing a position.** Let the tail be the set of all indices scoring at least as high as position $`i`. The cardinality after erasing $`i`, plus one, is its original rank. The self-comparison is reflexive, so the erased element was in the set. Apply the finite deletion formula. In the group experiment choose $`i` to be the identity. The adjustment applies to the identity position itself, even if other transformations give exactly the same statistic.
-/

theorem erase_correction [DecidableEq I] (x : I → S) (i : I) :
    ((univ.filter fun j => x i ≤ x j).erase i).card + 1 = upper x i := by
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)

/-!
## An actual conditional probability

**Conditional error theorem.** Under the stratum-preserving witnesses from Chapter 4, suppose the stratum mass $`M_A` is positive. Then $`E_t(p_A)/M_A\le k/n`.

**Proof.** The designated index supplies positivity of $`n`. Multiply both sides by the two positive denominators. After commuting the factors the result is precisely the stratified bound. Requiring positive mass here excludes a formally defined quotient that would have no interpretation as a conditional probability.
-/

theorem conditional_error {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (hp : ∀ w, 0 ≤ p w) (A : Ω → Prop) [DecidablePred A]
    (hA : 0 < ∑ w, restrictMass p A w)
    (H : ∀ i : I, ∃ (e : Equiv.Perm Ω) (r : Equiv.Perm I),
      r t = i ∧ (∀ w, p (e w) = p w) ∧ (∀ w, s (e w) = s w ∘ r) ∧
      (∀ w, A (e w) ↔ A w)) (k : ℕ) :
    errorMass (restrictMass p A) s k t / (∑ w, restrictMass p A w) ≤
      (k : ℝ) / Fintype.card I := by
  have hn : (0 : ℝ) < Fintype.card I :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨t⟩)
  rw [div_le_div_iff₀ hA hn, mul_comm, mul_comm (k : ℝ)]
  exact stratified hp A H k

/-!
**Solved exercise.** Suppose the subgroup label is computed from the score array alone by a predicate $`B` invariant under all permutations. Do we need to find new symmetry witnesses?

**Solution.** Use the original witnesses. Their score equation replaces the transformed array by the old one composed with the witness permutation. Invariance of $`B` then preserves subgroup membership. This proves the extra premise of the preceding theorem. Positivity of the selected stratum must still be checked on its own.
-/

omit [Fintype I] [LinearOrder S] [Fintype Ω] in
theorem symmetric_subgroup {p : Ω → ℝ} {s : Ω → I → S} {t : I}
    (h : Symmetry p s t) (B : (I → S) → Prop)
    (hb : ∀ x (r : Equiv.Perm I), B (x ∘ r) ↔ B x) (i : I) :
    ∃ (e : Equiv.Perm Ω) (r : Equiv.Perm I),
      r t = i ∧ (∀ w, p (e w) = p w) ∧ (∀ w, s (e w) = s w ∘ r) ∧
      (∀ w, B (s (e w)) ↔ B (s w)) := by
  obtain ⟨e, r, ht, hp, hs⟩ := h i
  refine ⟨e, r, ht, hp, hs, ?_⟩
  intro w
  rw [hs]
  exact hb _ _

/-!
## Instability of a fitted rule

Chapter 6 compared the masses of worlds while transporting the scores exactly. Suppose now that retraining changes the ordering. We will charge explicitly for additional losses. Let $`L(w,i)` be a real loss between zero and a common upper bound $`B`. Write $`Q_i` for its expectation. For any bijection $`e` on worlds, let $`d(w)` bound the positive change in the loose sense $`L(e(w),t)\le L(w,i)+d(w)`. One can choose $`d` nonnegative, though the algebra does not require it.
-/

noncomputable def expectedLoss (p : Ω → ℝ) (L : Ω → I → ℝ) (i : I) : ℝ :=
  ∑ w, p w * L w i

/-!
**Transport with refitting.** For nonnegative masses,

$$`Q_t\le Q_i+B D(p\circ e,p)+\sum_w p(w)d(w).`

**Proof.** Reindex the left side by $`e`. Split each transformed mass into its original mass and a signed change. On the original mass use the loss comparison. On the change first replace the coefficient by its positive part, using nonnegativity of the transformed loss. Next use the bound $`B`. Summing gives a distributional correction and a separate refitting correction. In particular, preserving the law alone cannot remove the second term.
-/

omit [Fintype I] in
theorem refit_transport (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (L : Ω → I → ℝ) (B : ℝ) (hb : ∀ w j, 0 ≤ L w j ∧ L w j ≤ B)
    (t i : I) (e : Equiv.Perm Ω) (d : Ω → ℝ)
    (hd : ∀ w, L (e w) t ≤ L w i + d w) :
    expectedLoss p L t ≤ expectedLoss p L i + B * surplus (p ∘ e) p +
      ∑ w, p w * d w := by
  unfold expectedLoss surplus
  rw [← Equiv.sum_comp e (fun w => p w * L w t), mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro w _
  simp only [Function.comp_apply]
  have h₁ := mul_le_mul_of_nonneg_left (hd w) (hp w)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_left (p (e w) - p w) 0) (hb (e w) t).1
  have h₃ := mul_le_mul_of_nonneg_right (hb (e w) t).2 (le_max_right (p (e w) - p w) 0)
  linarith

/-!
**Robust risk theorem.** Suppose in each world $`\sum_iL(w,i)\le c`. Choose one bijection and one loss comparison for each position. Then $`nQ_t` is at most $`c` plus the sum of the two corrections over positions.

**Proof.** Sum the previous theorem in the index $`i`. The left side is constant. Exchange sums in the uncorrected term and apply the within-world budget, followed by normalization of the masses. The budget can come from the diagonal lemma for antitone loss curves or from the rank capacity for indicator losses.
-/

theorem robust_risk (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (L : Ω → I → ℝ) (B c : ℝ) (hb : ∀ w j, 0 ≤ L w j ∧ L w j ≤ B)
    (hc : ∀ w, ∑ i, L w i ≤ c) (t : I)
    (e : I → Equiv.Perm Ω) (d : I → Ω → ℝ)
    (hd : ∀ i w, L (e i w) t ≤ L w i + d i w) :
    Fintype.card I * expectedLoss p L t ≤
      c + ∑ i, (B * surplus (p ∘ e i) p + ∑ w, p w * d i w) := by
  have hsum : ∑ i, expectedLoss p L i ≤ c := by
    unfold expectedLoss
    rw [sum_comm]
    simp only [← mul_sum]
    calc
      _ ≤ ∑ w, p w * c := sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hc w) (hp w)
      _ = _ := by rw [← sum_mul, h1, one_mul]
  calc
    _ = ∑ _i : I, expectedLoss p L t := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, (expectedLoss p L i +
        (B * surplus (p ∘ e i) p + ∑ w, p w * d i w)) := by
      apply sum_le_sum
      intro i _
      rw [← add_assoc]
      exact refit_transport p hp L B hb t i (e i) (d i) (hd i)
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hsum le_rfl

/-!
**Solved problem.** Which discrepancy should be logged for a binary loss if a refit changes many scores but only sometimes changes rejection?

**Solution.** Take the positive part of the difference between the transformed test loss and the comparison loss. It dominates the difference itself. For two binary values the only positive possibility is a transformed rejection paired with acceptance at the comparison position. This choice leaves a change between two accepted scores uncharged.
-/

theorem binary_charge (a b : ℝ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a ≤ b + max (a - b) 0 ∧
      max (a - b) 0 = (if a = 1 ∧ b = 0 then 1 else 0) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-!
## A different comparison for each position

The research design problem of Chapter 6 asked whether two proposed relabeling families can be mixed. Here is the corresponding guarantee with the smaller surplus at each position.

**Theorem.** For each position $`i` suppose both bijections $`e_i` and $`f_i` transport the entire score array according to the relabeling condition of Chapter 6, with permutations sending $`t` to $`i`. Then

$$`n E_t\le k+\sum_i\min(D(p\circ e_i,p),D(p\circ f_i,p)).`

**Proof.** Apply the transport bound twice at each position, with the binary loss bounded by one. The discrepancy vanishes for either relabeling by the rank permutation law. Both inequalities bound the same difference, hence the minimum does too. Finally sum over positions and invoke the rank budget. The two bijections can be compared after reindexing the full world sum. Choosing a separate transformation within each world would change that step.
-/

theorem smaller_surplus {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (s : Ω → I → S) (t : I) (k : ℕ) (e f : I → Equiv.Perm Ω)
    (r u : I → Equiv.Perm I)
    (hr : ∀ i, r i t = i) (hu : ∀ i, u i t = i)
    (he : ∀ i w, s (e i w) = s w ∘ r i) (hf : ∀ i w, s (f i w) = s w ∘ u i) :
    Fintype.card I * errorMass p s k t ≤ (k : ℝ) +
      ∑ i, min (surplus (p ∘ e i) p) (surplus (p ∘ f i) p) := by
  have hsum := error_budget hp s k
  rw [h1, one_mul] at hsum
  calc
    _ = ∑ _i : I, errorMass p s k t := by
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ i, (errorMass p s k i +
        min (surplus (p ∘ e i) p) (surplus (p ∘ f i) p)) := by
      apply sum_le_sum
      intro i _
      rw [add_min]
      exact le_min (transport_error p s k t i (e i) (r i) (hr i) (he i))
        (transport_error p s k t i (f i) (u i) (hu i) (hf i))
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hsum le_rfl

/-!

## Research seminar and further reading

Read [Conformal prediction beyond exchangeability](https://arxiv.org/abs/2202.13415) alongside [Conformal Risk Control](https://arxiv.org/abs/2208.02814). In the first paper look for the objects being compared under changes of law. In the second separate the role of a loss bound from that of monotonicity. The chapter proofs here use finite experiments.
-/

end DistributionFree
