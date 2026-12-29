import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

open Finset

namespace BayesianNP

/-!
# Bayesian Nonparametrics

**Predictive laws, partitions and discovery**

A naturalist can predict a whole region without predicting every species in it. We ask how that forecast should change under a finer classification, what exchangeability buys, and when a discount changes a prediction many draws ahead.

## A route through the proofs

The catalogue preparation is P4, P7. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. Counts before densities

Imagine recording the first appearance of each species on an island. On the seventh visit a bird resembles two classes already in the notebook. A decision to merge those classes changes the number of observed species. Should it change the chance of a bird belonging to their union?

Start with a finite measurable partition. Write $`a_i` for prior mass in cell $`i`, $`n_i` for its observed count, $`A` for the sum of the prior masses and $`n` for the sample size. Prior masses are strengths, measured on the same scale as observations. The Pólya rule assigns mass proportional to $`a_i+n_i`. We will study this rule directly. This lets us ask precise questions about predictive laws without assuming the existence of a random measure.
-/

noncomputable def forecast (a n total : ℝ) : ℝ := (a + n) / total

/-!
## Normalization as an invariant

**Proposition.** With a common nonzero denominator equal to the sum of the updated masses, the forecasts sum to one. With nonnegative inputs and positive total, every entry is nonnegative. Thus the assignment really is a probability vector under these conditions.

**Proof.** Bring the common denominator outside the sum. Add the two sums in the numerator and use the stated identity. A quotient of two nonnegative reals is nonnegative. Observe the role of the separate positivity check. Normalization by itself would allow signed weights.
-/

theorem forecast_sum {I : Type} [Fintype I] (a n : I → ℝ) (t : ℝ)
    (ht : t ≠ 0) (h : (∑ i, a i) + (∑ i, n i) = t) :
    ∑ i, forecast (a i) (n i) t = 1 := by
  unfold forecast
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, h, mul_inv_cancel₀ ht]

theorem forecast_nonneg {a n t : ℝ} (ha : 0 ≤ a) (hn : 0 ≤ n)
    (ht : 0 < t) : 0 ≤ forecast a n t :=
  div_nonneg (add_nonneg ha hn) ht.le

/-!
## Coarsening the notebook

**Coherence law.** At any fixed denominator the sum over a finite family of cells equals the forecast formed after merging their sufficient statistics. This is the consistency test to run before using multiple resolutions of the same data.

**Proof.** Distribute addition over the two totals, then use linearity of division with fixed divisor. In applications the cells must be disjoint if their counts are to represent a union. The algebra alone cannot diagnose double counting.
-/

theorem coarsen {I : Type} (s : Finset I) (a n : I → ℝ) (t : ℝ) :
    forecast (∑ i ∈ s, a i) (∑ i ∈ s, n i) t =
      ∑ i ∈ s, forecast (a i) (n i) t := by
  unfold forecast
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

/-!
**Exercise.** An analyst assigns unit prior mass anew to every cell. Starting with two empty cells, split just the first into two. Compare the prior predictions for the original first cell.

**Solution.** In the initial partition that cell has half the mass. After splitting, its children together have two thirds. Reinitializing strengths has changed the prior. Consistent refinement would divide the parent's strength between its children.
-/

theorem reset_failure : forecast 1 0 2 < forecast 1 0 3 + forecast 1 0 3 := by
  norm_num [forecast]

/-!
# 2. A sequence of arbitrary length

Use a function $`w` from labels to weights. Drawing $`x` increments precisely its weight and the total. Working with an externally tracked total lets us state the algebra even on an infinite alphabet. A probabilistic interpretation still requires normalized predictions. On a finite alphabet we just proved how to check them.
-/

noncomputable def bump {I : Type} [DecidableEq I] (w : I → ℝ) (x : I) :=
  fun i => w i + if i = x then 1 else 0

/-!
**Lemma.** The updates commute. At any fixed label both orders add the same pair of indicators, possibly two ones. Function extensionality turns pointwise agreement into equality of states.
-/

theorem bump_comm {I : Type} [DecidableEq I] (w : I → ℝ) (x y : I) :
    bump (bump w x) y = bump (bump w y) x := by
  funext i
  unfold bump
  ring

/-!
**Lemma.** On a finite alphabet a single update increases the total by one. Sum the old weights and the singleton indicator separately. The observation belongs to the alphabet by its type.
-/

theorem bump_sum {I : Type} [Fintype I] [DecidableEq I] (w : I → ℝ) (x : I) :
    ∑ i, bump w x i = (∑ i, w i) + 1 := by
  simp [bump, Finset.sum_add_distrib]

/-!
## Path weights

The probability of an ordered word is a product of successive predictions, with empty product one. Lean's list recursion exposes the first letter, pays for it and passes the updated state to the tail. A word specifies every label. It is a different event from the unordered count vector.
-/

noncomputable def word {I : Type} [DecidableEq I] (w : I → ℝ) (t : ℝ) :
    List I → ℝ
  | [] => 1
  | x :: xs => (w x / t) * word (bump w x) (t + 1) xs

/-!
**Exchangeability theorem.** Permuting a word leaves its weight unchanged.

**Proof.** The empty word is fixed. A common prefix letter contributes the same leading factor and changes the initial state identically. For an adjacent transposition of distinct letters, the first draw leaves the other weight untouched. Both products therefore have numerator $`w(x)w(y)` and denominators $`t` and $`t+1`. Their tails begin at the same state by commutation. Equal letters need no calculation. Concatenating two permutation proofs preserves the conclusion by transitivity.

The induction must range over all starting states. Fixing the original prior too early would make the induction hypothesis unavailable after the first draw.
-/

theorem word_perm {I : Type} [DecidableEq I] {xs ys : List I}
    (p : xs.Perm ys) (w : I → ℝ) (t : ℝ) :
    word w t xs = word w t ys := by
  induction p generalizing w t with
  | nil => rfl
  | cons x _ ih =>
    simp only [word]
    rw [ih]
  | swap x y rest =>
    by_cases h : x = y
    · subst y
      rfl
    simp only [word]
    rw [bump_comm w y x]
    have a : bump w y x = w x := by simp [bump, h]
    have b : bump w x y = w y := by simp [bump, Ne.symm h]
    rw [a, b]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ w t).trans (ih₂ w t)

/-!
## Is the path weight a probability law?

A list permutation identifies histories of equal weight. It cannot tell us whether their weights sum to one. We need two more statements before calling the weights probabilities. Each weight must be nonnegative, and summing over unobserved future labels must recover the mass of the observed prefix.

**Nonnegativity.** Start with nonnegative cell weights and a positive total. The empty word has weight one. For a nonempty word the leading ratio is nonnegative. The state update adds either zero or one at each label, and the new total remains positive. Induction on the remaining word gives a nonnegative second factor.
-/

theorem word_nonnegative {I : Type} [DecidableEq I] (xs : List I)
    (w : I → ℝ) (t : ℝ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < t) :
    0 ≤ word w t xs := by
  induction xs generalizing w t with
  | nil => simp [word]
  | cons x xs ih =>
    rw [word]
    refine mul_nonneg (div_nonneg (hw x) ht.le)
      (ih (bump w x) (t + 1) ?_ (by linarith))
    intro i
    unfold bump
    apply add_nonneg (hw i)
    split <;> norm_num

/-!
**Prefix consistency.** Assume that the initial total equals the sum of the cell weights and is positive. Summing the mass of a prefix extended by one letter over every possible letter gives precisely the mass of the prefix.

**Proof.** At the empty prefix the required equality is normalization of the initial weights. At a nonempty prefix take the first factor outside the sum over the final letter. The sum of the updated weights is the new total, by the single-update lemma. The induction hypothesis thus applies to the shorter prefix in the updated state. This argument never divides by the mass of the given history, so it also handles impossible histories.
-/

theorem prefix_sum {I : Type} [Fintype I] [DecidableEq I] (xs : List I)
    (w : I → ℝ) (t : ℝ) (hw : ∑ i, w i = t) (ht : 0 < t) :
    ∑ i, word w t (xs ++ [i]) = word w t xs := by
  induction xs generalizing w t with
  | nil =>
    simp only [List.nil_append, word, mul_one, div_eq_mul_inv, ← sum_mul,
      hw, mul_inv_cancel₀ ht.ne']
  | cons x xs ih =>
    simp only [List.cons_append, word, ← mul_sum]
    rw [ih (bump w x) (t + 1) (by rw [bump_sum, hw]) (by linarith)]

/-!
A finite tree of continuations can be tall enough that explicit enumeration is impractical. Define its mass recursively. At depth zero retain the given history. At positive depth branch once for every label, then sum the masses of the remaining trees.
-/

noncomputable def continuation {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (t : ℝ) : ℕ → List I → ℝ
  | 0, xs => word w t xs
  | n + 1, xs => ∑ i, continuation w t n (xs ++ [i])

/-!
**Finite horizon theorem.** For every depth and every history, the mass of the continuation tree equals the mass of the history. At zero this is the definition. At the next depth, replace each subtree by the mass of its own extended history using induction. Prefix consistency evaluates the remaining sum. Taking the empty history gives total mass one at every finite horizon.
-/

theorem continuation_mass {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (t : ℝ) (hw : ∑ i, w i = t) (ht : 0 < t)
    (n : ℕ) (xs : List I) :
    continuation w t n xs = word w t xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [continuation]
    exact (sum_congr rfl fun i _ => ih (xs ++ [i])).trans (prefix_sum xs w t hw ht)

theorem finite_law {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (t : ℝ) (hw : ∑ i, w i = t) (ht : 0 < t) (n : ℕ) :
    continuation w t n [] = 1 := by
  rw [continuation_mass w t hw ht, word]

/-!
**Solved exercise.** Verify the second marginal used in the two-color calculation without specifying either the alphabet size or the weights.

**Solution.** Fix a second label $`y`. For every $`x`, exchange the two letters in the joint mass. The resulting sum is over all extensions of the one-letter history $`[y]`, so prefix consistency gives its mass.
-/

theorem second_marginal {I : Type} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (t : ℝ) (hw : ∑ i, w i = t) (ht : 0 < t) (y : I) :
    ∑ x, word w t [x,y] = word w t [y] := by
  calc
    _ = ∑ x, word w t ([y] ++ [x]) :=
      sum_congr rfl fun x _ => word_perm (List.Perm.swap y x []) w t
    _ = _ := prefix_sum [y] w t hw ht

/-!
**Exercise.** With unit weights on two colors, are the first two draws independent?

**Solution.** Two successive red draws have probability one half times two thirds, strictly greater than the product of two one-half marginals. The second marginal follows from exchangeability. Reinforcement is compatible with symmetry in the order of observations.
-/

theorem reinforcement :
    word (fun _ : Bool => 1) 2 [true, true] >
    word (fun _ : Bool => 1) 2 [true] ^ 2 := by
  norm_num [word, bump]

/-!
# 3. Learning a single event

Fix one cell or union of cells. Its updated mass is $`x` and the current total is $`t`. Write $`p=x/t`. The next report is a hit with probability $`p`. The conditional forecasts are $`(x+1)/(t+1)` and $`x/(t+1)`. This compression works even when the labels inside the event are scientifically uninteresting.

## A forecast cannot anticipate its revision

**Martingale step.** The conditional average of the next forecast equals the current forecast.

**Proof.** Multiply through by $`t^2(t+1)`. The terms involving $`x^2` cancel, leaving $`xt(t+1)` on each side. Positive total licenses every cancellation. This is a statement about the two possible continuations at any history.
-/

theorem tower (x t : ℝ) (h : 0 < t) :
    x / t * ((x + 1) / (t + 1)) + (1 - x / t) * (x / (t + 1)) =
    x / t := by
  have ht : 0 < t + 1 := by linarith
  field_simp
  ring

/-!
## Predictable variation

**Theorem.** The mean squared revision is $`p(1-p)/(t+1)^2`.

**Proof.** The two revisions are $`(1-p)/(t+1)` and $`-p/(t+1)`. After squaring and averaging, factor out $`p(1-p)` in the numerator. The remaining factors add to one. The distinction between a small revision and a well calibrated forecast matters here. A large prior strength depresses the revision regardless of whether the prior is well placed.
-/

theorem revision (x t : ℝ) (h : 0 < t) :
    x / t * ((x + 1) / (t + 1) - x / t)^2 +
    (1 - x / t) * (x / (t + 1) - x / t)^2 =
    (x / t) * (1 - x / t) / (t + 1)^2 := by
  have ht : 0 < t + 1 := by linarith
  field_simp
  ring

/-!
**Exercise.** Find the largest possible numerator and a forecast achieving it.

**Solution.** Subtract $`p(1-p)` from one quarter. The difference is the square of the displacement from one half. The bound is attained at perfect indecision.
-/

theorem revision_ceiling (p : ℝ) :
    p * (1 - p) ≤ 1 / 4 ∧ (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 := by
  constructor
  · nlinarith [sq_nonneg (p - 1 / 2)]
  · norm_num

/-!
# 4. Discovery under a discount

Now suppose a new table receives a fresh label. A table is an occupied block of a partition of the sample indices. At sample size $`n` there are $`k` occupied tables. The Pitman–Yor rule gives an existing table of size $`s` weight $`s-d` and the new table weight $`\theta+dk`. We take $`\theta>0` and $`0\le d<1`. New tables need not correspond to new observed labels when the base law has atoms. Throughout this chapter discovery means the creation of a table.
-/

noncomputable def fresh (θ d n k : ℝ) : ℝ := (θ + d * k) / (θ + n)

/-!
**Conservation law.** Discounting every occupied table by the same amount transfers precisely the total discount to the new table.

**Proof.** Sum the constant discount over the index set. This gives $`d` times its cardinality. Upon addition it cancels the bonus. A size of at least one leaves strictly positive weight.
-/

theorem budget {I : Type} [Fintype I] (s : I → ℝ) (θ d : ℝ) :
    (∑ i, (s i - d)) + (θ + d * Fintype.card I) =
    θ + ∑ i, s i := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem occupied {s d : ℝ} (hs : 1 ≤ s) (hd : d < 1) : 0 < s - d := by
  linarith

/-!
**Probability check.** For $`0\le k\le n` the innovation probability lies in the unit interval. The denominator is positive. Bounding the bonus by $`k` bounds the numerator by the denominator.
-/

theorem valid_fresh {θ d n k : ℝ} (hθ : 0 < θ) (hd : 0 ≤ d)
    (hd' : d ≤ 1) (hk : 0 ≤ k) (hn : k ≤ n) :
    0 ≤ fresh θ d n k ∧ fresh θ d n k ≤ 1 := by
  have ht : 0 < θ + n := by linarith
  unfold fresh
  constructor
  · exact div_nonneg (add_nonneg hθ.le (mul_nonneg hd hk)) ht.le
  · apply (div_le_one ht).2
    nlinarith

/-!
## Where partition resolution enters

**Exercise.** Split an occupied table in two while holding $`n` fixed. How much does the innovation probability change?

**Solution.** There is one more discount in the old-table pool. The change is exactly $`d/(\theta+n)`. Setting $`d=0` eliminates this dependence on resolution. There is no contradiction with the earlier coarsening theorem. The earlier model added the same sufficient statistics across cells, whereas the discount is charged once per block.
-/

theorem resolution (θ d n k : ℝ) :
    fresh θ d n (k + 1) - fresh θ d n k = d / (θ + n) := by
  unfold fresh
  ring

/-!
# 5. Forecasting beyond the next sample

Suppose a future observation either creates a block or joins one. Call the current innovation probability $`p`. The next state has one additional block with probability $`p` and the old block count otherwise. A campaign to discover species needs the entire horizon, since a failed discovery changes tomorrow's forecast as surely as a successful one does.

**One-step drift.** The expected innovation probability at the next step equals the present probability times
$$`\frac{\theta+n+d}{\theta+n+1}.`

**Proof.** Average the two new numerators at their common denominator. Their average is $`\theta+dk+dp`. Replace the first two terms by $`(\theta+n)p` and collect the result.
-/

theorem discovery_drift (θ d n k : ℝ) (h : 0 < θ + n) :
    fresh θ d n k * fresh θ d (n + 1) (k + 1) +
      (1 - fresh θ d n k) * fresh θ d (n + 1) k =
    fresh θ d n k * ((θ + n + d) / (θ + n + 1)) := by
  have ht : 0 < θ + (n + 1) := by linarith
  unfold fresh
  rw [add_assoc θ n 1]
  field_simp
  ring

/-!
## Removing the binary tree

Define the expected innovation probability after $`m` more observations by conditioning on the first step. At depth zero return the present probability. A naïve evaluation duplicates a subtree at each step. The next theorem replaces the tree by a product of deterministic factors.
-/

noncomputable def ahead (θ d : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, n, k => fresh θ d n k
  | m + 1, n, k =>
    fresh θ d n k * ahead θ d m (n + 1) (k + 1) +
      (1 - fresh θ d n k) * ahead θ d m (n + 1) k

noncomputable def decay (d : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, t => (t + d) / (t + 1) * decay d m (t + 1)

/-!
**Horizon theorem.** At every natural horizon the expected innovation probability factors into the current forecast and a decay product depending only on total mass, horizon and discount.

**Proof.** At zero the empty product is one. At the next level, apply the induction hypothesis to both subtrees. Their starting totals agree, so the tail factor is common. Pull it through the weighted sum. The remaining average is precisely the one-step drift, supplying the missing first factor.
-/

theorem horizon (θ d : ℝ) (m : ℕ) (n k : ℝ) (h : 0 < θ + n) :
    ahead θ d m n k = fresh θ d n k * decay d m (θ + n) := by
  induction m generalizing n k with
  | zero => simp [ahead, decay]
  | succ m ih =>
    have ht : 0 < θ + (n + 1) := by linarith
    rw [ahead, ih (n + 1) (k + 1) ht, ih (n + 1) k ht, decay]
    rw [← mul_assoc, ← mul_assoc (1 - fresh θ d n k), ← add_mul,
      discovery_drift θ d n k h, ← add_assoc θ n 1, mul_assoc]

/-!
**Exercise.** Recover the Dirichlet case at all horizons without multiplying fractions one at a time.

**Solution.** When the discount vanishes, the factor starting at $`t` is $`t/(t+1)`. By induction the remaining product is $`(t+1)/(t+1+m)`. Cancel the intermediate mass, retaining both endpoints.
-/

theorem telescoping (m : ℕ) (t : ℝ) (ht : 0 < t) :
    decay 0 m t = t / (t + m) := by
  induction m generalizing t with
  | zero => simp [decay, ht.ne']
  | succ m ih =>
    have hp : 0 < t + 1 := by linarith
    rw [decay, ih (t + 1) hp, add_zero, Nat.cast_succ,
      show t + ((m : ℝ) + 1) = t + 1 + m by ring]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

/-!
# 6. A finite view of missing mass

Two priors can have the same strength yet make very different predictions after seeing many singletons. The simplest diagnostic peels away the concentration parameter. In the expression below $`k/n` is the proportion of occupied blocks per observation.

**Bias decomposition.** For positive sample size and positive total, subtracting the empirical term $`dk/n` leaves
$$`\frac{\theta}{\theta+n}\left(1-\frac{dk}{n}\right).`

**Proof.** Put the two terms over the common denominator $`n(\theta+n)`. The two copies of $`ndk` cancel. This separates a contribution associated with repeated sampling from one associated with prior strength.
-/

theorem empirical_split (θ d n k : ℝ) (hn : 0 < n) (ht : 0 < θ + n) :
    fresh θ d n k - d * k / n =
      θ / (θ + n) * (1 - d * k / n) := by
  unfold fresh
  field_simp
  ring

/-!
**Exercise.** If every draw has been a discovery, can a fixed positive discount leave the predicted novelty strictly above the discount?

**Solution.** Yes. Subtract $`d` at $`k=n` and cancel $`dn`. The remaining numerator is $`\theta(1-d)`, strictly positive even at a very large finite sample size.
-/

theorem singleton_floor {θ d n : ℝ} (ht : 0 < θ) (hd : d < 1) (hn : 0 ≤ n) :
    d < fresh θ d n n := by
  unfold fresh
  apply (lt_div_iff₀ (add_pos_of_pos_of_nonneg ht hn)).2
  nlinarith

/-!
# 7. Counting the mass hidden by truncation

## A different representation of uncertainty

The discovery probabilities studied earlier describe an observable sequence. A complementary computational problem arises when a program represents a random probability measure by a growing collection of weighted atoms. A finite run has to stop. We want a certificate of what the omitted part could still change.

Fix one realization of a sequence of fractions $`v_0,v_1,\ldots` in the unit interval. Start with a stick of mass one. Just before break $`j` let its remaining mass be $`R_j`. Remove the fraction $`v_j` of that remainder and assign the removed piece to atom $`j`. Thus

$$`R_0=1,\qquad R_{j+1}=R_j(1-v_j),\qquad W_j=R_jv_j.`

The subscript of $`R` counts completed breaks. In particular $`R_n` is available as soon as the first $`n` weights have been generated. None of the pathwise arguments in this chapter chooses a distribution for the fractions. Different random mechanisms can therefore use the same deterministic checks.
-/

noncomputable def residual (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => residual v n * (1 - v n)

noncomputable def piece (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  residual v n * v n

/-!
**Local accounting.** At a single break, $`W_j+R_{j+1}=R_j`. Substitute the definitions and factor out $`R_j`. The two fractions remaining in the bracket sum to one.
-/

theorem split_mass (v : ℕ → ℝ) (n : ℕ) :
    piece v n + residual v (n + 1) = residual v n := by
  rw [piece, residual]
  ring

/-!
**Conservation theorem.** For every natural depth $`n`,

$$`\sum_{j<n} W_j+R_n=1.`

**Proof.** At depth zero the sum is empty and the initial mass is one. In the step from $`n` to $`n+1`, isolate the last piece in the longer sum. Combine it with the new residual using local accounting. The resulting expression is the conservation identity at depth $`n`. Notice that this proof even works for algebraic fractions outside the physical range. Their interpretation as probabilities needs the next inequalities.
-/

theorem stick_conservation (v : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, piece v j) + residual v n = 1 := by
  induction n with
  | zero => simp [residual]
  | succ n ih => rw [sum_range_succ, add_assoc, split_mass, ih]

/-!
## Checking the signs

If every $`v_j\le1`, the residual is nonnegative. Induct from one and multiply at each step by the nonnegative factor $`1-v_j`. If also $`v_j\ge0`, each removed piece is a product of two nonnegative numbers. Thus conservation describes a finite probability allocation, with the residual treated as one additional category.
-/

theorem remaining_nonneg (v : ℕ → ℝ) (hv : ∀ j, v j ≤ 1) (n : ℕ) :
    0 ≤ residual v n := by
  induction n with
  | zero => simp [residual]
  | succ n ih => exact mul_nonneg ih (sub_nonneg.mpr (hv n))

theorem piece_nonneg (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (n : ℕ) :
    0 ≤ piece v n :=
  mul_nonneg (remaining_nonneg v (fun j => (hv j).2) n) (hv n).1

/-!
**Monotonicity.** The residual is nonincreasing with depth. Indeed $`R_{j+1}=R_j-W_j\le R_j` by nonnegativity of the new piece. The adjacent comparison gives the full antitone property on the natural numbers.
-/

theorem residual_mono (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    Antitone (residual v) := by
  apply antitone_nat_of_succ_le
  intro n
  linarith [split_mass v n, piece_nonneg v hv n]

/-!
**Geometric certificate.** Suppose $`0\le1-v_j\le\rho` at every step and $`\rho\ge0`. Then $`R_n\le\rho^n`. The empty product gives equality at zero. For the induction step multiply the old bound by the nonnegative retained fraction and bound that fraction by $`\rho`. When $`\rho<1` this is useful for planning a fixed computational depth.
-/

theorem residual_geometric (v : ℕ → ℝ) (hv : ∀ j, v j ≤ 1)
    {ρ : ℝ} (hr : 0 ≤ ρ) (h : ∀ j, 1 - v j ≤ ρ) (n : ℕ) :
    residual v n ≤ ρ ^ n := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [residual, pow_succ]
    exact mul_le_mul ih (h n) (sub_nonneg.mpr (hv n)) (pow_nonneg hr n)

/-!
**Exercise.** Is the geometric estimate attainable?

**Solution.** Use the same fraction $`v` at every break. The initial residual is $`(1-v)^0`. Each subsequent update multiplies by $`1-v`, giving $`R_n=(1-v)^n` by induction. With $`\rho=1-v` the proposed ceiling is attained at every depth, including the cases of an untouched stick and a completely removed stick.
-/

theorem equal_breaks (v : ℝ) (n : ℕ) :
    residual (fun _ => v) n = (1 - v) ^ n := by
  induction n with
  | zero => simp [residual]
  | succ n ih => rw [residual, ih, pow_succ]

/-!
# 8. What a finite mixture can certify

## Querying an unfinished probability measure

A bounded query assigns a number $`a_j` to atom $`j`. For a probability of an event, $`a_j` is an indicator. For a mixture prediction, it can be the probability that a draw from component $`j` falls in the event. Encode the average response of the unseen part by $`z` and define

$$`C_n(z)=\sum_{j<n}W_ja_j+R_nz.`

This treatment preserves total mass even when the computation stops early. In particular, $`z=0` is an assignment of zero response to the remaining mass. Renormalizing the existing atoms would be another approximation and would need its own estimate.
-/

noncomputable def completed (v a : ℕ → ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  (∑ j ∈ range n, piece v j * a j) + residual v n * z

/-!
**One-step update.** With a fixed fallback response $`z`,

$$`C_{n+1}(z)-C_n(z)=W_n(a_n-z).`

**Proof.** Subtract the two prefix sums, leaving the last term $`W_na_n`. The change in the residual term is $`(R_{n+1}-R_n)z=-W_nz` by local accounting. Combine the two contributions. The sign of this update depends on the new component relative to the fallback.
-/

theorem new_atom (v a : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    completed v a (n + 1) z - completed v a n z =
      piece v n * (a n - z) := by
  unfold completed
  rw [sum_range_succ]
  have h := congrArg (fun x : ℝ => x * z) (split_mass v n)
  linarith

/-!
**Sensitivity to the fallback.** The difference $`C_n(z)-C_n(z')` equals $`R_n(z-z')` since all computed terms cancel.
-/

theorem completion_change (v a : ℕ → ℝ) (n : ℕ) (z z' : ℝ) :
    completed v a n z - completed v a n z' = residual v n * (z - z') := by
  unfold completed
  ring

/-!
If $`|z-z'|\le\Delta` and the residual is nonnegative, taking absolute values gives an error at most $`R_n\Delta`. This is the calculation needed for a query whose known range has width $`\Delta`.
-/

theorem completion_bound (v a : ℕ → ℝ) (n : ℕ)
    (hv : ∀ j, v j ≤ 1) {z z' Δ : ℝ} (h : |z - z'| ≤ Δ) :
    |completed v a n z - completed v a n z'| ≤ residual v n * Δ := by
  rw [completion_change, abs_mul, abs_of_nonneg (remaining_nonneg v hv n)]
  exact mul_le_mul_of_nonneg_left h (remaining_nonneg v hv n)

/-!
## A certificate for all deeper runs

**Probability range.** If all atom responses and the fallback lie in $`[0,1]`, and all fractions are valid, then $`0\le C_n(z)\le1`. Every term is nonnegative. Replacing each response by one bounds the result above by the total assigned mass, which is one by conservation.
-/

theorem bounded_completion (v a : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (n : ℕ) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ completed v a n z ∧ completed v a n z ≤ 1 := by
  have hr := remaining_nonneg v (fun j => (hv j).2) n
  constructor
  · exact add_nonneg (sum_nonneg fun j _ =>
      mul_nonneg (piece_nonneg v hv j) (ha j).1) (mul_nonneg hr hz.1)
  · calc
      _ ≤ (∑ j ∈ range n, piece v j) + residual v n := by
        apply add_le_add
        · exact sum_le_sum fun j _ =>
            mul_le_of_le_one_right (piece_nonneg v hv j) (ha j).2
        · exact mul_le_of_le_one_right hr hz.2
      _ = _ := stick_conservation v n

/-!
**Truncation theorem.** Under the same unit interval conditions, for every $`m\ge n` and any valid deeper fallback $`z`,

$$`C_n(0)\le C_m(z)\le C_n(1).`

**Proof.** Use the one-step update with fallback zero. The increment is $`W_na_n\ge0`, so the lower endpoint increases with depth. At fallback one the increment $`W_n(a_n-1)` is nonpositive, so the upper endpoint decreases. At depth $`m`, nonnegativity of $`R_m` places $`C_m(z)` between the two endpoints there. The monotonicity comparisons then place it inside the earlier interval.
-/

theorem truncation_window (v a : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    {n m : ℕ} (hm : n ≤ m) {z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) :
    completed v a n 0 ≤ completed v a m z ∧
      completed v a m z ≤ completed v a n 1 := by
  have h0 : Monotone (fun k => completed v a k 0) := by
    apply monotone_nat_of_le_succ
    intro k
    apply sub_nonneg.mp
    rw [new_atom, sub_zero]
    exact mul_nonneg (piece_nonneg v hv k) (ha k).1
  have h1 : Antitone (fun k => completed v a k 1) := by
    apply antitone_nat_of_succ_le
    intro k
    apply sub_nonpos.mp
    rw [new_atom]
    exact mul_nonpos_of_nonneg_of_nonpos (piece_nonneg v hv k) (sub_nonpos.mpr (ha k).2)
  have hr := remaining_nonneg v (fun j => (hv j).2) m
  constructor
  · exact (h0 hm).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.1 hr))
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz.2 hr)) (h1 hm)

/-!
**Solved problem.** A solver must report a one-sided lower approximation and a certificate of its largest possible error if a colleague continues to an arbitrary finite depth. Which quantities should it save?

**Solution.** Save $`C_n(0)` and $`R_n`. The theorem puts every deeper value above the saved lower endpoint and below $`C_n(1)`. The fallback difference identity gives $`C_n(1)-C_n(0)=R_n`. These two saved numbers suffice even if the deeper fallback and depth are chosen after examining the computed prefix. The argument concerns finite continuations. An infinite random measure also requires a construction and a limit argument.

# 9. Posterior uncertainty about the residual

## When a uniform bound on fractions is unavailable

An individual realization may contain breaks that remove almost nothing. It would be wasteful to plan every computation using the worst retained fraction across all scenarios. Instead consider a finite collection $`\Omega` of posterior scenarios with probabilities $`p(w)`. Let the sequence of fractions in scenario $`w` be $`v(w)`. Write $`E_p f=\sum_w p(w)f(w)` for expectation. The formulas apply exactly to a finite posterior or to the stated finite approximation of a more complicated law.
-/

noncomputable def average {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ :=
  ∑ w, p w * f w

/-!
**Expected accounting.** We have $`E_pW_n+E_pR_{n+1}=E_pR_n`. Combine the two finite sums, factor out the scenario weight in each term, and use local accounting. No assumption about dependence across breaks enters this argument.
-/

theorem expected_split {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (v : Ω → ℕ → ℝ) (n : ℕ) :
    average p (fun w => piece (v w) n) +
      average p (fun w => residual (v w) (n + 1)) =
      average p (fun w => residual (v w) n) := by
  unfold average
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by rw [← mul_add, split_mass]

/-!
## A condition on removed mass

Fix $`\rho\ge0` and assume the following lower bound on expected removal at every step,

$$`E_pW_j\ge(1-\rho)E_pR_j.`

This is a condition on the product $`R_jv_j`. A statement about the mean of the fraction alone leaves its association with the available mass unspecified. For a practical audit the quantity of interest is how much mass the break removes in scenarios where much is still available.

**Geometric mean bound.** Under normalization of the scenario weights and the stated removal condition,

$$`E_pR_n\le\rho^n.`

**Proof.** Initially $`R_0=1` in every scenario, so the expectation is one. Expected accounting and the removal condition give

$$`E_pR_{j+1}=E_pR_j-E_pW_j\le\rho E_pR_j.`

Multiply the induction hypothesis by nonnegative $`\rho` and combine. The conclusion permits a scenario with a large remaining mass if the average obeys the bound.
-/

theorem mean_geometric {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∑ w, p w = 1) (v : Ω → ℕ → ℝ) {ρ : ℝ} (hr : 0 ≤ ρ)
    (debit : ∀ j, (1 - ρ) * average p (fun w => residual (v w) j) ≤
      average p (fun w => piece (v w) j)) (n : ℕ) :
    average p (fun w => residual (v w) n) ≤ ρ ^ n := by
  induction n with
  | zero => simp [average, residual, hp]
  | succ n ih =>
    rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih hr)
    linarith [expected_split p v n, debit n]

/-!
## An exceedance probability

**Finite Markov inequality.** Let $`f` be nonnegative and $`p` have nonnegative entries. For a threshold $`t`,

$$`t\sum_{w:f(w)\ge t}p(w)\le E_p f.`

**Proof.** Distribute $`t` into the filtered sum and write it as a sum over all scenarios. On the selected event the summand is $`p(w)t\le p(w)f(w)`. Outside the event it is zero, still at most $`p(w)f(w)`. Sum the comparisons. The useful probability interpretation after division requires $`t>0`.
-/

theorem tail_budget {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w) (t : ℝ) :
    (∑ w ∈ univ.filter (fun w => t ≤ f w), p w) * t ≤ average p f := by
  rw [sum_mul, sum_filter]
  apply sum_le_sum
  intro w _
  split
  · next h => exact mul_le_mul_of_nonneg_left h (hp w)
  · exact mul_nonneg (hp w) (hf w)

/-!
**Posterior tail certificate.** For valid fractions, nonnegative normalized weights and the expected removal hypothesis, one has

$$`t\,P_p(R_n\ge t)\le\rho^n.`

Use nonnegativity of each residual to invoke the finite Markov bound. Its right side is at most $`\rho^n` by the geometric mean theorem.
-/

theorem residual_tail {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (v : Ω → ℕ → ℝ) (hv : ∀ w j, v w j ≤ 1)
    {ρ : ℝ} (hr : 0 ≤ ρ)
    (debit : ∀ j, (1 - ρ) * average p (fun w => residual (v w) j) ≤
      average p (fun w => piece (v w) j)) (n : ℕ) (t : ℝ) :
    (∑ w ∈ univ.filter (fun w => t ≤ residual (v w) n), p w) * t ≤ ρ ^ n :=
  (tail_budget p hp (fun w => residual (v w) n)
    (fun w => remaining_nonneg (v w) (hv w) n) t).trans (mean_geometric p h1 v hr debit n)

/-!
**Solved problem.** How should a practitioner distinguish a pathwise tolerance from a posterior probability tolerance?

**Solution.** Once a prefix has been simulated, the realized $`R_n` certifies the width of its own continuation interval. Before simulation, the last inequality bounds the posterior mass of scenarios where that width reaches a specified positive threshold. A small upper bound on the average permits exceptional paths. The pathwise certificate remains available on those paths by computing their own residuals.

# 10. The cost of a truncated Bayes action

## Decision loss is a different error metric

Suppose the quantity to be reported is a scalar $`F(w)` determined by the scenario. A single action $`a` is chosen before observing which scenario holds. Under squared loss its posterior risk is

$$`Q_F(a)=E_p[(a-F)^2].`

The algorithm might instead compute $`G(w)` from a short prefix and report its posterior mean. The relevant cost of doing so is evaluated against the original target $`F`. Changing the target in the risk evaluation would hide part of the approximation error.
-/

noncomputable def squareRisk {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) (a : ℝ) : ℝ :=
  average p (fun w => (a - f w)^2)

/-!
**Orthogonal decomposition.** Put $`\mu=E_p F` and assume the masses sum to one. For every real action,

$$`Q_F(a)=Q_F(\mu)+(a-\mu)^2.`

**Proof.** Expand the loss around $`\mu`. The cross term is $`-2(a-\mu)(F(w)-\mu)` in each scenario. Its weighted sum is zero because $`\sum_w p(w)(F(w)-\mu)=E_pF-\mu=0`. The constant square $`(a-\mu)^2` averages to itself by normalization. The remaining term is the risk at $`\mu`.
-/

theorem square_decomposition {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∑ w, p w = 1) (a : ℝ) :
    squareRisk p f a = squareRisk p f (average p f) + (a - average p f)^2 := by
  let m := average p f
  have hsum : (∑ w, p w * (f w - m)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp, one_mul]
    exact sub_self _
  calc
    _ = ∑ w, (p w * (m - f w)^2 + p w * (a - m)^2 -
          (2 * (a - m)) * (p w * (f w - m))) :=
      sum_congr rfl fun w _ => by ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, mul_zero,
        sub_zero, ← sum_mul, hp, one_mul]
      rfl

/-!
**Optimality.** The posterior mean minimizes the risk because the extra square is nonnegative.
-/

theorem bayes_optimal {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∑ w, p w = 1) (a : ℝ) :
    squareRisk p f (average p f) ≤ squareRisk p f a := by
  rw [square_decomposition p f hp a]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-!
**Uniqueness.** If $`a` achieves the same risk as $`\mu`, the decomposition forces $`(a-\mu)^2=0`. A real number whose square vanishes must be zero, so $`a=\mu`.
-/

theorem unique_bayes {Ω : Type} [Fintype Ω] (p f : Ω → ℝ)
    (hp : ∑ w, p w = 1) (a : ℝ) (he : squareRisk p f a = squareRisk p f (average p f)) :
    a = average p f := by
  have hz : (a - average p f)^2 = 0 := by
    linarith [square_decomposition p f hp a]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-!
## From approximation in each world to regret

**Bias bound.** Suppose $`|G(w)-F(w)|\le r(w)` and the scenario weights are nonnegative. Then

$$`|E_pG-E_pF|\le E_pr.`

**Proof.** Subtract the finite sums term by term. In each term bound $`G(w)-F(w)` from below by $`-r(w)` and above by $`r(w)`. Multiplication by $`p(w)` preserves both inequalities. Sum each direction, then combine them into the absolute-value statement.
-/

theorem approximation_bias {Ω : Type} [Fintype Ω]
    (p f g r : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h : ∀ w, |g w - f w| ≤ r w) :
    |average p g - average p f| ≤ average p r := by
  unfold average
  rw [← sum_sub_distrib, abs_le]
  constructor
  · rw [← sum_neg_distrib]
    apply sum_le_sum
    intro w _
    rw [← mul_sub, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (h w)).1 (hp w)
  · apply sum_le_sum
    intro w _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (h w)).2 (hp w)

/-!
**Decision bound.** With normalized weights, if $`E_pr\le b` then

$$`Q_F(E_pG)-Q_F(E_pF)\le b^2.`

Use the orthogonal decomposition with $`a=E_pG`. The difference of risks becomes the square of the difference of expectations. Its absolute base is bounded above by $`b` by the bias estimate. Squaring preserves the comparison since both sides of the absolute-value inequality are nonnegative.
-/

theorem decision_budget {Ω : Type} [Fintype Ω] (p f g r : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) (h : ∀ w, |g w - f w| ≤ r w)
    {b : ℝ} (hb : average p r ≤ b) :
    squareRisk p f (average p g) - squareRisk p f (average p f) ≤ b^2 := by
  have h' := (approximation_bias p f g r hp h).trans hb
  rw [square_decomposition p f h1 (average p g), add_sub_cancel_left]
  have h0 := abs_nonneg (average p g - average p f)
  nlinarith [sq_abs (average p g - average p f)]

/-!
## An end-to-end certificate

**Finite-depth regret theorem.** Suppose all atom responses, fractions and fallback responses belong to the unit interval in every scenario. Let $`m\ge n`. Take $`F(w)` to be the completed response at depth $`m` with scenario-dependent fallback $`z(w)` and $`G(w)` the response at depth $`n` with fallback zero. For a probability law satisfying the expected removal bound,

$$`Q_F(E_pG)-Q_F(E_pF)\le(\rho^n)^2.`

**Proof.** In a fixed scenario, the truncation theorem brackets $`F(w)` between the two depth-$`n` endpoints. The lower endpoint is $`G(w)`. The difference between endpoints is $`R_n(w)` by the fallback identity. Thus $`|G(w)-F(w)|\le R_n(w)`. The geometric mean bound gives $`E_pR_n\le\rho^n`. Apply the decision bound with these choices. The result is uniform over the deeper finite depth and all its admissible fallback values.
-/

theorem finite_depth_regret {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (v a : Ω → ℕ → ℝ) (hv : ∀ w j, 0 ≤ v w j ∧ v w j ≤ 1)
    (ha : ∀ w j, 0 ≤ a w j ∧ a w j ≤ 1) (z : Ω → ℝ)
    (hz : ∀ w, 0 ≤ z w ∧ z w ≤ 1)
    {ρ : ℝ} (hr : 0 ≤ ρ)
    (debit : ∀ j, (1 - ρ) * average p (fun w => residual (v w) j) ≤
      average p (fun w => piece (v w) j))
    {n m : ℕ} (hm : n ≤ m) :
    let F := fun w => completed (v w) (a w) m (z w)
    let G := fun w => completed (v w) (a w) n 0
    squareRisk p F (average p G) - squareRisk p F (average p F) ≤ (ρ ^ n)^2 := by
  refine decision_budget p _ _ (fun w => residual (v w) n) hp h1 ?_
    (mean_geometric p h1 v hr debit n)
  intro w
  obtain ⟨hlo, hhi⟩ := truncation_window (v w) (a w) (hv w) (ha w) hm (hz w)
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  have hdiff := completion_change (v w) (a w) n 1 0
  linarith

/-!
**Solved problem.** Why does the squared rate appear in the risk bound even though the mass bound itself has only one power of $`\rho^n`?

**Solution.** The mass controls a difference in posterior means. The decision problem centers squared loss at the exact optimal action, making the linear term vanish. The remaining difference is a square of that mean error. A different loss would require a new decision argument even if every truncation estimate remained available.

For a wider class of random measure constructions see Campbell, Huggins, How and Broderick, [Truncated Random Measures](https://arxiv.org/abs/1603.00861). Our conclusion is conditional on a finite weighted ensemble and an explicit removal inequality. Bounding the error of that ensemble as a posterior approximation is a separate research problem.

# 11. An infinite target with a finite error certificate

The prefix bounds control every finite continuation. Can we also evaluate a countably infinite mixture? The key requirement is that all the mass eventually leaves the residual category. We first give a necessary and sufficient test and then a useful sufficient condition. All statements concern a fixed sequence of breaks until the final decision theorem.
-/

open Filter Topology

/-!
## Where lost probability would hide

**Exhaustion criterion.** For valid fractions, the pieces sum to one if and only if the residual tends to zero.

**Proof.** A nonnegative series has sum one precisely when its ordinary partial sums tend to one. By conservation the partial sum equals one minus the residual, and conversely the residual equals one minus the partial sum. Passing to limits in each subtraction gives the two directions. This proof separates a countable probability allocation from a mere sequence of finite allocations.
-/

theorem exhaustion_iff (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    HasSum (piece v) 1 ↔ Tendsto (residual v) atTop (𝓝 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (piece_nonneg v hv)]
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  constructor
  · intro h
    have hr : residual v = fun n => 1 - ∑ j ∈ range n, piece v j := by
      funext n
      linarith [stick_conservation v n]
    rw [hr]
    simpa only [sub_self] using hconst.sub h
  · intro h
    have hr : (fun n => ∑ j ∈ range n, piece v j) = fun n => 1 - residual v n := by
      funext n
      linarith [stick_conservation v n]
    rw [hr]
    simpa only [sub_zero] using hconst.sub h

/-!
**Geometric exhaustion.** If all retained fractions lie below a common $`\rho` with $`0\le\rho<1`, the pieces sum to one. Indeed the nonnegative residual is bounded above by $`\rho^n`. Squeeze it to zero and invoke the exhaustion criterion.
-/

theorem geometric_mass (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (h : ∀ j, 1 - v j ≤ ρ) :
    HasSum (piece v) 1 := by
  apply (exhaustion_iff v hv).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ')
    (remaining_nonneg v (fun j => (hv j).2))
    (residual_geometric v (fun j => (hv j).2) hρ h)

/-!
**Solved exercise.** Does exact conservation at every finite depth force the pieces to have total mass one?

**Solution.** Take the identically zero break sequence. Its residual is identically one by the equal-break formula. If the pieces summed to one, exhaustion would give limit zero, contradicting uniqueness of the limit. The missing unit of mass stays in the residual at every finite stage.
-/

theorem untouched_stick : ¬ HasSum (piece (fun _ => 0)) 1 := by
  intro h
  have ht := (exhaustion_iff (fun _ => 0) (by intro j; norm_num)).mp h
  have he : residual (fun _ => 0) = fun _ => (1 : ℝ) := by
    funext n
    simp [equal_breaks]
  rw [he] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

/-!
## Passing the bracket to the limit

Write $`F=\sum_{j\ge0}W_ja_j` with each response in the unit interval. The definition below is used with a proof of summability. Under exhaustion each summand is nonnegative and bounded by the corresponding piece. Comparison with the summable weights proves convergence. The lower completed value at depth $`n` is the ordinary partial sum, so these lower values converge to $`F`.
-/

noncomputable def infiniteQuery (v a : ℕ → ℝ) : ℝ := ∑' j, piece v j * a j

theorem query_converges (v a : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hm : HasSum (piece v) 1) :
    Tendsto (fun n => completed v a n 0) atTop (𝓝 (infiniteQuery v a)) := by
  have hs : Summable (fun j => piece v j * a j) :=
    hm.summable.of_nonneg_of_le
      (fun j => mul_nonneg (piece_nonneg v hv j) (ha j).1)
      (fun j => mul_le_of_le_one_right (piece_nonneg v hv j) (ha j).2)
  simpa only [completed, mul_zero, add_zero, infiniteQuery] using hs.hasSum.tendsto_sum_nat

/-!
**Infinite bracket.** At every depth $`n` the absolute error of the lower completed value for $`F` is at most $`R_n`.

**Proof.** For each $`m\ge n`, put the lower completed value at depth $`m` in the depth-$`n` interval using the truncation theorem. Both inequalities survive the limit because the bounding endpoints are fixed and included. The lower estimate determines the sign of the error. The upper estimate and the fallback identity then bound its magnitude by the interval width.
-/

theorem infinite_error (v a : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hm : HasSum (piece v) 1) (n : ℕ) :
    |completed v a n 0 - infiniteQuery v a| ≤ residual v n := by
  have h := query_converges v a hv ha hm
  have hb := (eventually_ge_atTop n).mono fun m he =>
    truncation_window v a hv ha he (z := 0) ⟨le_rfl, zero_le_one⟩
  have hlo := ge_of_tendsto h (hb.mono fun _ hh => hh.1)
  have hhi := le_of_tendsto h (hb.mono fun _ hh => hh.2)
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith [completion_change v a n 1 0]

/-!
## Infinite atoms in finitely many scenarios

**Decision theorem.** Suppose the posterior is a finite ensemble of countably infinite allocations. Each allocation has total mass one and satisfies the unit bounds above. Under the expected removal hypothesis of Chapter 9, the excess squared loss for using the posterior mean of the depth-$`n` lower approximation instead of the exact mixture mean is at most $`(\rho^n)^2`.

**Proof.** Apply the infinite bracket in each scenario. The prior decision bound takes the residual as its envelope. Its posterior mean is at most $`\rho^n` by the expected removal inequality and induction. No interchange of a limit with an integral over scenarios is needed. A general posterior on an infinite scenario space would require a separate extension.
-/

theorem infinite_depth_regret {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1)
    (v a : Ω → ℕ → ℝ) (hv : ∀ w j, 0 ≤ v w j ∧ v w j ≤ 1)
    (ha : ∀ w j, 0 ≤ a w j ∧ a w j ≤ 1)
    (hm : ∀ w, HasSum (piece (v w)) 1)
    {ρ : ℝ} (hr : 0 ≤ ρ)
    (debit : ∀ j, (1 - ρ) * average p (fun w => residual (v w) j) ≤
      average p (fun w => piece (v w) j)) (n : ℕ) :
    let F := fun w => infiniteQuery (v w) (a w)
    let G := fun w => completed (v w) (a w) n 0
    squareRisk p F (average p G) - squareRisk p F (average p F) ≤ (ρ ^ n)^2 := by
  exact decision_budget p _ _ (fun w => residual (v w) n) hp h1
    (fun w => infinite_error (v w) (a w) (hv w) (ha w) (hm w) n)
    (mean_geometric p h1 v hr debit n)

/-!

## Research seminar

A posterior prediction can be coherent at every finite stage and still require a delicate asymptotic analysis. In a continuous sampling model, focus on the difference between the location of a newly created atom and the event of its creation. Which test functions would expose a persistent discrepancy in the distribution of that location? In a discrete sampling model, ask how missing mass and the growth rate of the number of occupied blocks interact.

For the asymptotic problem read S. E. M. P. Franssen and A. W. van der Vaart, [The Bernstein–von Mises theorem for the Pitman–Yor process of nonnegative type](https://arxiv.org/abs/2102.06059). Compare their centering with the finite empirical decomposition above. The proofs here concern predictive recursions. Random-measure construction, posterior weak convergence and coverage of credible sets require additional arguments.
-/

end BayesianNP
