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
namespace MeanFieldGames

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-!
# Mean Field Games

**Population flows and equilibrium certificates**

One player sees a fixed environment. A whole population changes that environment. We look for conditions that make the resulting fixed point predictable and for inequalities that can be checked on an approximate equilibrium.

## A route through the proofs

The catalogue preparation is N21, P6. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. One player and a population

## What changes when a single player moves?

Imagine a crowd choosing among several ways to reach a destination. Some policies share the same road for a while. Others require a long detour but spare their users the cost of waiting. If only one player changes policy in a continuum of players, the resulting change in congestion is negligible. If the entire crowd changes its policy, the roads can look completely different. This distinction determines which variable to hold fixed in every comparison in this book.

Let $`X` be a finite set of policies. A population is a vector $`m` with $`m_i\geq0` and $`\sum_i m_i=1`. Think of $`m_i` as the share using policy $`i`. The same mathematical object can also describe a single player's randomized choice. We distinguish these two uses by their roles in the formulas. Write $`e_i` for the vector concentrated at $`i`.
-/

def Population (m : X → ℝ) : Prop :=
  (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1

def purePolicy [DecidableEq X] (i : X) (j : X) : ℝ :=
  if i = j then 1 else 0

/-!
For populations $`m,n` and a parameter $`t`, let $`m_t=(1-t)m+tn`. The bill at a vector of costs $`c` is $`B(m,c)=\sum_i m_i c_i`. Costs may include credits and hence can take negative values. The population requirement always concerns the weights.
-/

def blend (m n : X → ℝ) (t : ℝ) (i : X) : ℝ :=
  (1 - t) * m i + t * n i

def bill (m c : X → ℝ) : ℝ := ∑ i, m i * c i

variable {m n p : X → ℝ} {c d : X → ℝ} {t ε δ μ : ℝ}

/-!
## Tests at the corners

**Lemma.** Every $`e_i` is a population and $`B(e_i,c)=c_i`.

**Proof.** Each entry is either zero or one. In the mass sum only index $`i` contributes one. In the bill the same index contributes $`c_i` and every other term vanishes.
-/

theorem pure_population [DecidableEq X] (i : X) : Population (purePolicy i) := by
  constructor
  · intro j
    unfold purePolicy
    split <;> norm_num
  · simp [purePolicy]

theorem pure_bill [DecidableEq X] (i : X) (c : X → ℝ) :
    bill (purePolicy i) c = c i := by
  simp [bill, purePolicy]

/-!
**Lemma.** For $`0\leq t\leq 1`, the blend of populations is a population.

**Proof.** The two terms defining each entry are nonnegative. Summing the first terms gives $`1-t` and summing the second terms gives $`t`. Their sum is one.
-/

theorem blend_population (hm : Population m) (hn : Population n)
    (ht : 0 ≤ t) (hu : t ≤ 1) : Population (blend m n t) := by
  refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hm.1 i))
    (mul_nonneg ht (hn.1 i)), ?_⟩
  simp only [blend, sum_add_distrib, ← mul_sum, hm.2, hn.2]
  ring

/-!
**Identity.** Holding $`c` fixed, $`B(m_t,c)=(1-t)B(m,c)+tB(n,c)`.

**Proof.** Distribute each product with $`c_i` over the two terms in the blend. Separate the sums and extract their constant factors. This calculation holds even for real $`t` outside the interval of feasible mixtures.
-/

theorem blend_bill (m n c : X → ℝ) (t : ℝ) :
    bill (blend m n t) c = (1 - t) * bill m c + t * bill n c := by
  simp only [bill, blend, add_mul, mul_assoc, sum_add_distrib, mul_sum]

/-!
## Tools for comparing bills

**Lemma.** A constant charge $`r` yields a bill of $`r` at every population.

**Proof.** Pull the common factor $`r` out of the sum and use unit total mass.
-/

theorem bill_constant (hm : Population m) (x : ℝ) : bill m (fun _ => x) = x := by
  rw [bill, ← sum_mul, hm.2, one_mul]

/-!
**Lemma.** If $`c_i\leq d_i` on every policy, then $`B(m,c)\leq B(m,d)`. In particular, $`r\leq c_i` for all $`i` implies $`r\leq B(m,c)`.

**Proof.** Multiply the inequalities by the nonnegative shares and sum. For the second assertion take the lower vector to be the constant $`r` and apply the previous lemma.
-/

theorem bill_mono (hm : Population m) (h : ∀ i, c i ≤ d i) :
    bill m c ≤ bill m d :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hm.1 i)

theorem bill_lower (hm : Population m) {r : ℝ} (h : ∀ i, r ≤ c i) :
    r ≤ bill m c :=
  (bill_constant hm r).symm.trans_le (bill_mono hm h)

/-!
**Lemma.** Bills add in the cost variable. In particular, adding a common amount $`r` to each policy increases the bill by $`r`.

**Proof.** Expand the product in $`m_i(c_i+d_i)` and sum the two parts separately. The special case follows by evaluating the bill at the constant vector.
-/

theorem bill_add (m c d : X → ℝ) :
    bill m (fun i => c i + d i) = bill m c + bill m d := by
  simp only [bill, mul_add, sum_add_distrib]

theorem bill_shift (hm : Population m) (c : X → ℝ) (r : ℝ) :
    bill m (fun i => c i + r) = bill m c + r := by
  rw [bill_add, bill_constant hm]

/-!
**Exercise.** With all costs nonnegative, characterize populations whose total bill is zero.

**Solution.** Each contribution is nonnegative. Their sum is zero exactly when every contribution vanishes. In a cell with $`m_i\ne0` this forces $`c_i=0`. Conversely, if every occupied policy has cost zero, every term of the bill has a zero factor. No constraint is imposed on unused policies beyond the original nonnegativity.
-/

theorem bill_zero (hm : Population m) (hc : ∀ i, 0 ≤ c i) :
    bill m c = 0 ↔ ∀ i, m i ≠ 0 → c i = 0 := by
  rw [bill, sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hm.1 i) (hc i))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (mem_univ i))).resolve_left hi
  · intro h i _
    by_cases hi : m i = 0
    · rw [hi, zero_mul]
    · rw [h i hi, mul_zero]

/-!
# 2. Exploitability and support

## Freezing the environment

Let a cost field $`F` assign a vector $`F(m)` to each population. The average actual cost at $`m` is $`B(m,F(m))`. A single player who randomizes according to $`n` instead faces $`B(n,F(m))`. In particular, the field on the right is evaluated at $`m`. Replacing it by $`F(n)` would compare two different environments and would describe a collective decision.

Call $`m` an $`\varepsilon`-equilibrium when it is a population and, for every population $`n`,

$$`B(m,F(m))\leq B(n,F(m))+\varepsilon.`

An equilibrium is the case $`\varepsilon=0`. The Lean definition permits arbitrary real tolerances so that nonnegativity can be deduced from the comparison itself.
-/

def Approx (F : (X → ℝ) → X → ℝ) (m : X → ℝ) (ε : ℝ) : Prop :=
  Population m ∧ ∀ n, Population n → bill m (F m) ≤ bill n (F m) + ε

def Equilibrium (F : (X → ℝ) → X → ℝ) (m : X → ℝ) : Prop :=
  Approx F m 0

/-!
A best policy $`i` minimizes the frozen vector. Define the saving from switching to $`i` by

$$`E_i(m)=B(m,F(m))-F_i(m).`

For a best $`i` this saving is called exploitability. Elsewhere the same expression can be negative.
-/

def Best (c : X → ℝ) (i : X) : Prop := ∀ j, c i ≤ c j

def exploit (F : (X → ℝ) → X → ℝ) (m : X → ℝ) (i : X) : ℝ :=
  bill m (F m) - F m i

variable {F G : (X → ℝ) → X → ℝ} {i : X}

/-!
**Existence of a best policy.** A nonempty finite policy set contains a minimizer of every real cost vector.

**Proof.** Apply the finite minimum principle to the image of the full policy set under the cost function. Choose an index realizing that minimum. Its comparison with every element of the finite set gives the desired property.
-/

theorem best_exists [Nonempty X] (c : X → ℝ) : ∃ i, Best c i := by
  obtain ⟨i, _, hi⟩ := exists_min_image univ c univ_nonempty
  exact ⟨i, fun j => hi j (mem_univ j)⟩

/-!
## A finite set of tests

**Theorem.** A population $`m` is an $`\varepsilon`-equilibrium exactly when

$$`B(m,F(m))\leq F_j(m)+\varepsilon\qquad\text{for every }j.`

**Proof.** Use $`e_j` as a deviation to obtain each individual inequality. Conversely, suppose all the inequalities hold. Their common left side is a lower bound for the vector $`F(m)+\varepsilon`. Its average under any deviation $`n` is at least that lower bound. Evaluate the constant part of the average to recover the required comparison.
-/

theorem approx_pure (hm : Population m) :
    Approx F m ε ↔ ∀ j, bill m (F m) ≤ F m j + ε := by
  classical
  constructor
  · intro h j
    simpa only [pure_bill] using h.2 _ (pure_population j)
  · intro h
    refine ⟨hm, fun n hn => ?_⟩
    rw [← bill_shift hn]
    exact bill_lower hn h

/-!
**Proposition.** For a best $`i`, exploitability is nonnegative and $`m` is an $`\varepsilon`-equilibrium if and only if $`E_i(m)\leq\varepsilon`.

**Proof.** The minimum is a lower bound on its population average, giving nonnegativity. The inequality against the cheapest pure policy implies each of the other pure tests. Conversely, it is one of those tests. Subtract its individual cost to obtain the saving formulation.
-/

theorem exploit_nonneg (hm : Population m) (hi : Best (F m) i) :
    0 ≤ exploit F m i :=
  sub_nonneg.mpr (bill_lower hm hi)

theorem exploit_iff (hm : Population m) (hi : Best (F m) i) :
    Approx F m ε ↔ exploit F m i ≤ ε := by
  rw [approx_pure hm, exploit, sub_le_iff_le_add']
  exact ⟨fun h => h i, fun h j => h.trans (by linarith [hi j])⟩

/-!
**Corollary.** At a best policy $`i`, equilibrium is equivalent to $`B(m,F(m))=F_i(m)`.

**Proof.** With zero tolerance the saving is both nonpositive and nonnegative, hence zero. The converse follows by reading the same equality as a zero saving.
-/

theorem equilibrium_bill (hm : Population m) (hi : Best (F m) i) :
    Equilibrium F m ↔ bill m (F m) = F m i := by
  rw [Equilibrium, exploit_iff hm hi]
  exact ⟨fun h => sub_eq_zero.mp (le_antisymm h (exploit_nonneg hm hi)),
    fun h => by rw [exploit, h, sub_self]⟩

/-!
## Who is paying too much?

**Identity.** The average excess above any reference policy $`i` equals $`E_i(m)`.

**Proof.** Expand the average of $`F_j(m)-F_i(m)` over $`j`. Its second sum is $`F_i(m)` times total mass, hence just $`F_i(m)`.
-/

theorem residual_bill (hm : Population m) (F : (X → ℝ) → X → ℝ) (i : X) :
    bill m (fun j => F m j - F m i) = exploit F m i := by
  unfold exploit
  simp only [bill, mul_sub, sum_sub_distrib]
  rw [← sum_mul, hm.2, one_mul]

/-!
**Support criterion.** If $`i` is a best policy, a population is in equilibrium exactly when every policy with positive share has cost $`F_i(m)`.

**Proof.** At equilibrium the average excess is zero. Since the reference policy is best, every excess is nonnegative. Apply the zero bill characterization to the excess vector. Conversely, costs equal to the minimum throughout the support imply a zero average excess and hence equilibrium.
-/

theorem support_iff (hm : Population m) (hi : Best (F m) i) :
    Equilibrium F m ↔ ∀ j, m j ≠ 0 → F m j = F m i := by
  rw [equilibrium_bill hm hi, ← sub_eq_zero]
  change exploit F m i = 0 ↔ _
  rw [← residual_bill hm, bill_zero hm (fun j => sub_nonneg.mpr (hi j))]
  simp only [sub_eq_zero]

/-!
**Exercise.** A simulation certifies tolerance $`\varepsilon`. Bound the share paying at least $`\delta>0` more than a best policy.

**Solution.** Assign weights $`w_j` equal to one on the selected policies and zero elsewhere. Then $`\delta w_j\leq F_j(m)-F_i(m)` on every policy. Average the inequalities to obtain $`\delta B(m,w)\leq E_i(m)\leq\varepsilon`. The share is therefore at most $`\varepsilon/\delta`. The formal statement allows any weights satisfying the displayed comparison.
-/

theorem suboptimal_share (h : Approx F m ε) (hi : Best (F m) i)
    (w : X → ℝ) (hδ : 0 < δ) (hw : ∀ j, w j * δ ≤ F m j - F m i) :
    bill m w ≤ ε / δ := by
  apply (le_div_iff₀ hδ).mpr
  have he : bill m w * δ = bill m (fun j => w j * δ) := by
    simp only [bill, sum_mul, mul_assoc]
  rw [he]
  exact (bill_mono h.1 hw).trans
    ((residual_bill h.1 F i).trans_le ((exploit_iff h.1 hi).mp h))

/-!
## Two kinds of error

**Invariant charges.** Adding an amount $`u(m)` common to every policy at a given population preserves every approximate equilibrium.

**Proof.** Compare the original population with each deviation in turn. The same amount $`u(m)` enters both bills because the environment is frozen. Adding the amount to both sides preserves the comparison.
-/

theorem shift_equilibrium (h : Approx F m ε) (u : (X → ℝ) → ℝ) :
    Approx (fun n i => F n i + u n) m ε := by
  refine ⟨h.1, fun p hp => ?_⟩
  rw [bill_shift h.1, bill_shift hp]
  linarith [h.2 p hp]

/-!
**Perturbation theorem.** Suppose $`m` is an $`\varepsilon`-equilibrium for $`F`. If $`|F_j(m)-G_j(m)|\leq\delta` for every $`j`, then $`m` is an $`(\varepsilon+2\delta)`-equilibrium for $`G`.

**Proof.** The actual bill under $`G` is at most the original one plus $`\delta`, by monotonicity and the constant charge rule. The old bill is at most $`F_j(m)+\varepsilon` for each pure deviation. Finally $`F_j(m)\leq G_j(m)+\delta`. The two occurrences of $`\delta` cover the population bill and the deviation respectively. The pure test theorem completes the proof.
-/

theorem perturb_equilibrium (h : Approx F m ε)
    (hc : ∀ j, |F m j - G m j| ≤ δ) :
    Approx G m (ε + 2 * δ) := by
  rw [approx_pure h.1]
  have hu : ∀ j, G m j ≤ F m j + δ := by
    intro j
    linarith [(abs_le.mp (hc j)).1]
  have ht := bill_mono h.1 hu
  rw [bill_shift h.1] at ht
  intro j
  linarith [(approx_pure h.1).mp h j, (abs_le.mp (hc j)).2]

/-!
# 3. When two crowds disagree

## The comparison pairing

A small saving from deviation measures incentives. It need not describe how close a population is to any particular equilibrium. To connect the two questions, compare a pair of populations through the field itself. Define

$$`I_F(m,n)=\sum_i(m_i-n_i)(F_i(m)-F_i(n)),`

$$`S(m,n)=\sum_i(m_i-n_i)^2.`

We call $`F` monotone when $`I_F(m,n)\geq0` for all populations. We call the inequality $`I_F(m,n)\geq\mu S(m,n)` strong monotonicity when $`\mu>0`. The Lean predicate records the inequality separately from the sign of its coefficient.
-/

def interaction (F : (X → ℝ) → X → ℝ) (m n : X → ℝ) : ℝ :=
  ∑ j, (m j - n j) * (F m j - F n j)

def squared (m n : X → ℝ) : ℝ := ∑ j, (m j - n j)^2

def Monotonicity (F : (X → ℝ) → X → ℝ) : Prop :=
  ∀ m n, Population m → Population n → 0 ≤ interaction F m n

def Strong (F : (X → ℝ) → X → ℝ) (μ : ℝ) : Prop :=
  ∀ m n, Population m → Population n → μ * squared m n ≤ interaction F m n

/-!
**Four-bill identity.** The pairing is a sum of two savings from switching between $`m` and $`n`.

$$`I_F(m,n)=B(m,F(m))-B(n,F(m))+B(n,F(n))-B(m,F(n)).`

**Proof.** Expand the two differences inside each product of the defining sum. Group terms by their common frozen field. Terms involving the same population as the field have positive signs. The crossed terms have negative signs.
-/

theorem interaction_expand (F : (X → ℝ) → X → ℝ) (m n : X → ℝ) :
    interaction F m n =
      (bill m (F m) - bill n (F m)) + (bill n (F n) - bill m (F n)) := by
  simp only [interaction, bill, sub_mul, mul_sub, sum_sub_distrib]
  ring

/-!
**Comparison theorem.** If $`m` and $`n` have equilibrium tolerances $`\varepsilon` and $`\delta` for the same field, then $`I_F(m,n)\leq\varepsilon+\delta`.

**Proof.** Test the first population against deviation $`n` and the second population against deviation $`m`. Add the inequalities after moving the crossed bills to the left. The four-bill identity gives the assertion.
-/

theorem interaction_bound (h : Approx F m ε) (k : Approx F n δ) :
    interaction F m n ≤ ε + δ := by
  rw [interaction_expand]
  linarith [h.2 n k.1, k.2 m h.1]

/-!
**Consequence.** The pairing vanishes between any two exact equilibria of a monotone field.

**Proof.** The comparison theorem gives an upper bound of zero. Monotonicity supplies the opposite inequality.
-/

theorem monotone_exact (hF : Monotonicity F) (h : Equilibrium F m)
    (k : Equilibrium F n) : interaction F m n = 0 := by
  have hu := interaction_bound h k
  exact le_antisymm (by simpa using hu) (hF m n h.1 k.1)

/-!
## Turning savings into distances

**Lemma.** The squared difference $`S` is nonnegative. It is zero exactly for equal vectors.

**Proof.** Every real square is nonnegative. Their sum is zero only when every square vanishes. Each difference then vanishes, giving equality as functions. Conversely, equal vectors yield a sum of zeros.
-/

theorem squared_nonneg (m n : X → ℝ) : 0 ≤ squared m n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem squared_zero : squared m n = 0 ↔ m = n := by
  rw [squared, sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (m j - n j))]
  constructor
  · intro h
    funext j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h j (mem_univ j)))
  · rintro rfl j _
    simp

/-!
**Lemma.** A strong inequality with nonnegative coefficient implies monotonicity.

**Proof.** Its lower bound is the product of two nonnegative quantities.
-/

theorem strong_monotone (hF : Strong F μ) (hμ : 0 ≤ μ) :
    Monotonicity F :=
  fun m n hm hn => (mul_nonneg hμ (squared_nonneg m n)).trans (hF m n hm hn)

/-!
**Stability theorem.** Under strong monotonicity with $`\mu>0`,

$$`S(m,n)\leq(\varepsilon+\delta)/\mu.`

**Proof.** Place $`\mu S(m,n)` below the interaction and the sum of tolerances above it. Divide by $`\mu`. In particular the estimate is on a squared distance.
-/

theorem population_error (hF : Strong F μ) (hμ : 0 < μ)
    (h : Approx F m ε) (k : Approx F n δ) :
    squared m n ≤ (ε + δ) / μ := by
  rw [le_div_iff₀ hμ, mul_comm]
  exact (hF m n h.1 k.1).trans (interaction_bound h k)

/-!
**Uniqueness.** A strongly monotone field has at most one equilibrium.

**Proof.** Apply stability with both tolerances zero. The squared difference is then zero, so the two vectors agree. An existence proof is still required before concluding that there is exactly one equilibrium.
-/

theorem strong_unique (hF : Strong F μ) (hμ : 0 < μ)
    (h : Equilibrium F m) (k : Equilibrium F n) : m = n := by
  apply squared_zero.mp
  exact le_antisymm (by simpa using population_error hF hμ h k) (squared_nonneg m n)

/-!
**Exercise.** A fitted model $`G` has an approximate equilibrium $`n` with tolerance $`\varepsilon`. The true model $`F` is strongly monotone and has an equilibrium $`m`. At which populations must we bound the fitting error to certify the distance between these two vectors?

**Solution.** It suffices to have $`|G_j(n)-F_j(n)|\leq\delta` for every $`j` at $`n` alone. The perturbation theorem then gives tolerance $`\varepsilon+2\delta` for $`n` under $`F`. Compare with the exact equilibrium under $`F` to obtain $`S(m,n)\leq(\varepsilon+2\delta)/\mu`. Estimating the error at the fitted population can still require statistical work if that population was selected using data.
-/

theorem model_error (hF : Strong F μ) (hμ : 0 < μ)
    (h : Equilibrium F m) (k : Approx G n ε)
    (hc : ∀ j, |G n j - F n j| ≤ δ) :
    squared m n ≤ (ε + 2 * δ) / μ := by
  simpa using population_error hF hμ h (perturb_equilibrium k hc)

/-!
# 4. A policy may have many consequences

## Turning policies into loads

Suppose $`Y` is a finite set of facilities and $`K_{iy}` is the amount of facility $`y` used by policy $`i`. The load vector is $`A(m)_y=\sum_i m_iK_{iy}`. Given facility prices $`u`, policy $`i` faces usage charges $`(K u)_i=\sum_y K_{iy}u_y`. The functions are called occupancy and expected in Lean. The latter name reflects the case where $`K` is a transition probability table.

Let $`b_i` be the private cost of policy $`i` and let $`H` assign prices to facility loads. The induced cost field is

$$`F_i(m)=b_i+\sum_y K_{iy}H_y(A(m)).`

An observer might measure the facility loads with high accuracy while knowing little about the route choices. We will see precisely why the former can be unique even when the latter are ambiguous.
-/

def occupancy (K : X → Y → ℝ) (m : X → ℝ) (y : Y) : ℝ :=
  ∑ j, m j * K j y

def expected (K : X → Y → ℝ) (u : Y → ℝ) (j : X) : ℝ :=
  ∑ y, K j y * u y

def network (K : X → Y → ℝ) (b : X → ℝ)
    (H : (Y → ℝ) → Y → ℝ) (m : X → ℝ) (j : X) : ℝ :=
  b j + expected K (H (occupancy K m)) j

variable {K : X → Y → ℝ} {b : X → ℝ} {H : (Y → ℝ) → Y → ℝ}

/-!
**Probability lemma.** If each row of $`K` is a population, then $`A(m)` is a population whenever $`m` is.

**Proof.** Each contribution to a facility load is nonnegative. Exchange the sums in the total load. Each policy share is multiplied by its row sum of one, leaving total mass one.
-/

theorem occupancy_population (hK : ∀ j, Population (K j)) (hm : Population m) :
    Population (occupancy K m) := by
  refine ⟨fun y => sum_nonneg fun j _ => mul_nonneg (hm.1 j) ((hK j).1 y), ?_⟩
  unfold occupancy
  rw [sum_comm]
  simpa only [← mul_sum, fun j => (hK j).2, mul_one] using hm.2

/-!
**Mixture identity.** Averaging policies before applying $`A` gives the same result as averaging their load vectors.

**Proof.** For a fixed facility, read its column as a cost vector on the policy set. The load at that facility is a bill. Apply the blend identity to that bill and then use equality of functions at all facilities.
-/

theorem occupancy_blend {A : Type*} (K : X → A → ℝ) (m n : X → ℝ) (t : ℝ) :
    occupancy K (blend m n t) = blend (occupancy K m) (occupancy K n) t := by
  funext y
  exact blend_bill m n (fun j => K j y) t

/-!
## Moving the summation to the facilities

**Adjoint identity.** $`B(m,K u)=B(A(m),u)`.

**Proof.** Expand the inner sum over facilities in the policy bill. Exchange the summations and factor out the facility price $`u_y`. Its coefficient is exactly the load at $`y`.
-/

theorem occupancy_adjoint (K : X → Y → ℝ) (m : X → ℝ) (u : Y → ℝ) :
    bill m (expected K u) = bill (occupancy K m) u := by
  simp only [bill, expected, occupancy, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-!
**Deviation formula.** In a population $`m`, a deviation using policy law $`p` costs

$$`B(p,F(m))=B(p,b)+B(A(p),H(A(m))).`

**Proof.** Separate the private and usage parts of the bill. Apply the adjoint identity to the usage part while holding $`H(A(m))` fixed. The deviating law controls the weights $`A(p)` and leaves the price vector unchanged.
-/

theorem network_bill (K : X → Y → ℝ) (b p m : X → ℝ)
    (H : (Y → ℝ) → Y → ℝ) :
    bill p (network K b H m) =
      bill p b + bill (occupancy K p) (H (occupancy K m)) := by
  unfold network
  rw [bill_add, occupancy_adjoint]

/-!
**Interaction theorem.** The policy interaction is exactly the interaction of the facility prices at the induced loads.

$$`I_F(m,n)=I_H(A(m),A(n)).`

**Proof.** Expand the policy interaction into four bills. Expand each bill by the deviation formula. Each of $`B(m,b)` and $`B(n,b)` occurs once with each sign and cancels. The four facility bills remaining are the expansion of the right side.
-/

theorem network_interaction (K : X → Y → ℝ) (b m n : X → ℝ)
    (H : (Y → ℝ) → Y → ℝ) :
    interaction (network K b H) m n =
      interaction H (occupancy K m) (occupancy K n) := by
  rw [interaction_expand, interaction_expand H]
  simp only [network_bill]
  ring

/-!
## Uniqueness at the observable level

**Corollary.** If the rows of $`K` are probability laws and $`H` is monotone on populations, the induced policy field is monotone.

**Proof.** The two loads are populations by the probability lemma. Apply the monotonicity inequality to them and use the interaction theorem.
-/

theorem network_monotone (hK : ∀ j, Population (K j)) (hH : Monotonicity H)
    (b : X → ℝ) : Monotonicity (network K b H) := by
  intro m n hm hn
  rw [network_interaction]
  exact hH _ _ (occupancy_population hK hm) (occupancy_population hK hn)

/-!
**Stability theorem.** With probability rows and a strongly monotone $`H`, approximate equilibria of the policy field satisfy

$$`S(A(m),A(n))\leq(\varepsilon+\delta)/\mu.`

**Proof.** Use the strong inequality on the load vectors. Its right side equals the policy interaction and is bounded above by the sum of the tolerances. Divide by the positive constant. No inverse of $`K` appears in this estimate.
-/

theorem occupancy_error (hK : ∀ j, Population (K j)) (hH : Strong H μ)
    (hμ : 0 < μ) (h : Approx (network K b H) m ε)
    (k : Approx (network K b H) n δ) :
    squared (occupancy K m) (occupancy K n) ≤ (ε + δ) / μ := by
  rw [le_div_iff₀ hμ, mul_comm]
  apply (hH _ _ (occupancy_population hK h.1) (occupancy_population hK k.1)).trans
  rw [← network_interaction K b]
  exact interaction_bound h k

/-!
**Exercise.** What does this give when both equilibria are exact?

**Solution.** The upper bound becomes zero. Nonnegativity and separation of the squared difference imply equality of the load vectors. Whether the two policy laws themselves agree depends on information that may be lost when passing through $`A`. A worked example with duplicate policies will exhibit the loss.
-/

theorem occupancy_unique (hK : ∀ j, Population (K j)) (hH : Strong H μ)
    (hμ : 0 < μ) (h : Equilibrium (network K b H) m)
    (k : Equilibrium (network K b H) n) :
    occupancy K m = occupancy K n := by
  apply squared_zero.mp
  exact le_antisymm (by simpa using occupancy_error hK hH hμ h k) (squared_nonneg _ _)

/-!
# 5. A potential for affine congestion

## From experienced prices to a scalar objective

Take $`H_y(a)=u_y+s_y a_y` for real intercepts and slopes. The variable $`a` now denotes a facility load. Define a quadratic remainder and a facility energy by

$$`R(a,d)=\tfrac12\sum_y s_y(a_y-d_y)^2,`

$$`U(a)=\sum_y\left(u_y a_y+\tfrac12s_y a_y^2\right).`

The policy potential is $`\Phi(m)=B(m,b)+U(A(m))`. The coefficient one half matters. We want the term linear in a small change of load to reproduce the cost faced by a single player. Multiplying the whole load by the current price would count the quadratic part at full strength.
-/

def affine (s u : Y → ℝ) (a : Y → ℝ) (y : Y) : ℝ :=
  u y + s y * a y

def curvature (s a d : Y → ℝ) : ℝ :=
  ∑ y, s y * (a y - d y)^2 / 2

def energy (s u a : Y → ℝ) : ℝ :=
  ∑ y, (u y * a y + s y * (a y)^2 / 2)

def potential (K : X → Y → ℝ) (b : X → ℝ) (s u : Y → ℝ) (m : X → ℝ) : ℝ :=
  bill m b + energy s u (occupancy K m)

variable {s u : Y → ℝ}

/-!
**Identity.** For affine facility prices, $`I_H(a,d)=2R(a,d)`.

**Proof.** The intercepts cancel when subtracting the prices at $`a` and $`d`. The remaining difference at each facility is $`s_y(a_y-d_y)`. Multiply by its load difference and sum.
-/

theorem affine_interaction (s u a d : Y → ℝ) :
    interaction (affine s u) a d = 2 * curvature s a d := by
  unfold interaction curvature affine
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

/-!
**Proposition.** A common lower bound $`\mu` on the slopes gives $`I_H(a,d)\geq\mu S(a,d)`.

**Proof.** Multiply each inequality $`\mu\leq s_y` by the corresponding nonnegative square. Sum and use the identity just proved.
-/

theorem affine_strong (hs : ∀ y, μ ≤ s y) (u : Y → ℝ) :
    Strong (affine s u) μ := by
  intro a d _ _
  rw [affine_interaction, squared, curvature, mul_sum, mul_sum]
  refine sum_le_sum fun y _ => ?_
  calc
    _ ≤ s y * (a y - d y)^2 := mul_le_mul_of_nonneg_right (hs y) (sq_nonneg _)
    _ = _ := by ring

/-!
**Lemma.** If all slopes are nonnegative then $`R(a,d)\geq0`.

**Proof.** The terms are products of nonnegative numbers divided by two.
-/

theorem curvature_nonneg (hs : ∀ y, 0 ≤ s y) (a d : Y → ℝ) :
    0 ≤ curvature s a d :=
  sum_nonneg fun y _ => div_nonneg (mul_nonneg (hs y) (sq_nonneg _)) (by norm_num)

/-!
## The exact change along a segment

**Energy formula.** Set $`a_t=(1-t)a+td`. Then

$$`U(a_t)=U(a)+t[B(d,H(a))-B(a,H(a))]+t^2R(a,d).`

**Proof.** Write $`a_{t,y}=a_y+t(d_y-a_y)`. Expand its square. The constant term in the energy summand is the old summand. The coefficient of $`t` is $`(d_y-a_y)(u_y+s_ya_y)`. The coefficient of $`t^2` is $`s_y(d_y-a_y)^2/2`. Sum and identify the two bills in the linear part.
-/

theorem energy_blend (s u a d : Y → ℝ) (t : ℝ) :
    energy s u (blend a d t) = energy s u a +
      t * (bill d (affine s u a) - bill a (affine s u a)) +
      t^2 * curvature s a d := by
  unfold energy bill affine curvature blend
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  ring

/-!
**Potential formula.** With $`F` the induced policy field and $`m_t=(1-t)m+tn`,

$$`\Phi(m_t)=\Phi(m)+t[B(n,F(m))-B(m,F(m))]+t^2R(A(m),A(n)).`

**Proof.** The private bill is linear along the mixture. Occupancy carries the mixture into the corresponding mixture of loads. Apply the energy formula to those loads. Combine the linear facility term with the linear private term using the deviation formula. The remainder is unchanged.
-/

theorem potential_blend (K : X → Y → ℝ) (b m n : X → ℝ)
    (s u : Y → ℝ) (t : ℝ) :
    potential K b s u (blend m n t) = potential K b s u m +
      t * (bill n (network K b (affine s u) m) -
        bill m (network K b (affine s u) m)) +
      t^2 * curvature s (occupancy K m) (occupancy K n) := by
  rw [potential, potential, blend_bill, occupancy_blend, energy_blend,
    network_bill, network_bill]
  ring

/-!
**Endpoint formula.** Setting $`t=1` gives

$$`\Phi(n)-\Phi(m)=B(n,F(m))-B(m,F(m))+R(A(m),A(n)).`

**Proof.** The blend at one equals $`n` coordinate by coordinate. Substitute that equality in the potential formula and subtract $`\Phi(m)`.
-/

theorem potential_difference (K : X → Y → ℝ) (b m n : X → ℝ) (s u : Y → ℝ) :
    potential K b s u n - potential K b s u m =
      bill n (network K b (affine s u) m) - bill m (network K b (affine s u) m) +
      curvature s (occupancy K m) (occupancy K n) := by
  have hb : blend m n 1 = n := by
    funext j
    simp [blend]
  have h := potential_blend K b m n s u 1
  rw [hb, one_mul, one_pow, one_mul] at h
  linarith

/-!
**Exercise.** Suppose slopes are nonnegative. How close is the potential of an $`\varepsilon`-equilibrium to the best achievable potential?

**Solution.** For every feasible $`n`, the difference of frozen bills in the endpoint formula is at least $`-\varepsilon`. The remainder is nonnegative, so $`\Phi(m)\leq\Phi(n)+\varepsilon`. This comparison applies in particular to any minimizer.
-/

theorem potential_error (hs : ∀ y, 0 ≤ s y)
    (h : Approx (network K b (affine s u)) m ε) (hn : Population n) :
    potential K b s u m ≤ potential K b s u n + ε := by
  linarith [potential_difference K b m n s u, h.2 n hn,
    curvature_nonneg hs (occupancy K m) (occupancy K n)]

/-!
# 6. Existence without an iteration

## A one-dimensional argument

The previous comparison uses the sign of the slopes. For existence we can start at the other end, with a minimizer of $`\Phi`. To see why that strategy works even with negative slopes, consider the following scalar problem.

**Small step lemma.** Suppose $`g\leq tB` for every $`0<t\leq1`, with $`B` a fixed real number. Then $`g\leq0`.

**Proof.** If $`g>0`, taking $`t=1` yields $`0<g\leq B`. In particular $`B` is positive, and $`t=g/(2B)` is positive and at most one. The original inequality now gives $`g\leq g/2`, a contradiction. No sign assumption on $`B` was needed before the contradiction argument.
-/

theorem small_step {g B : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → g ≤ t * B) :
    g ≤ 0 := by
  by_contra! hg
  have hgB : g ≤ B := by simpa using h 1 (by norm_num) le_rfl
  have hB := hg.trans_le hgB
  have h₂ : 0 < 2 * B := mul_pos (by norm_num) hB
  have ht := h (g / (2 * B)) (div_pos hg h₂)
    ((div_le_iff₀ h₂).mpr (by linarith))
  have he : g / (2 * B) * B = g / 2 := by
    field_simp
  rw [he] at ht
  linarith

/-!
## Why a minimum passes the deviation test

**Theorem.** Every population minimizing the affine network potential is an equilibrium, with arbitrary real slopes and usage coefficients.

**Proof.** Let $`n` be any deviation. For $`0<t\leq1`, its mixture with the minimizing population $`m` is feasible. Subtract $`\Phi(m)` from the minimum comparison and expand the mixture using the potential formula. Divide by $`t>0` and rearrange to obtain

$$`B(m,F(m))-B(n,F(m))\leq t R(A(m),A(n)).`

For fixed $`n` the remainder on the right is independent of $`t`. Apply the small step lemma to the saving on the left. It is nonpositive. Since $`n` was arbitrary, this proves equilibrium.
-/

theorem potential_min_equilibrium (hm : Population m)
    (h : ∀ n, Population n → potential K b s u m ≤ potential K b s u n) :
    Equilibrium (network K b (affine s u)) m := by
  refine ⟨hm, fun n hn => ?_⟩
  rw [add_zero, ← sub_nonpos]
  apply small_step (B := curvature s (occupancy K m) (occupancy K n))
  intro t ht hu
  have h' := h _ (blend_population hm hn ht.le hu)
  rw [potential_blend] at h'
  apply le_of_mul_le_mul_left _ ht
  linarith

/-!
**Variational principle.** For nonnegative slopes, a population is an equilibrium if and only if it minimizes $`\Phi` over populations.

**Proof.** Set the tolerance to zero in the potential error estimate for the forward implication. Use the preceding minimum theorem for the converse. Only the first direction invokes the sign hypothesis.
-/

theorem variational_principle (hm : Population m) (hs : ∀ y, 0 ≤ s y) :
    Equilibrium (network K b (affine s u)) m ↔
      ∀ n, Population n → potential K b s u m ≤ potential K b s u n := by
  constructor
  · intro h n hn
    simpa using potential_error hs h hn
  · exact potential_min_equilibrium hm

/-!
## Compactness and a first existence theorem

**Lemma.** The set of populations on $`X` is compact.

**Proof.** Coordinate evaluation is continuous. The constraints $`m_i\geq0` and $`\sum_i m_i=1` are closed conditions, by continuity of finite sums. Each entry lies below one because it is at most the sum of all nonnegative entries. The population set is thus a closed subset of the compact product of the intervals $`[0,1]`.
-/

theorem population_compact (X : Type*) [Fintype X] :
    IsCompact {m : X → ℝ | Population m} := by
  have hc : IsClosed {m : X → ℝ | Population m} := by
    unfold Population
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
        continuous_const
  have hb : IsCompact (Set.Icc (0 : X → ℝ) (fun _ => 1)) := isCompact_Icc
  apply hb.of_isClosed_subset hc
  intro m hm
  refine ⟨hm.1, fun i => ?_⟩
  exact (single_le_sum (f := m) (fun j _ => hm.1 j) (mem_univ i)).trans_eq hm.2

/-!
**Lemma.** Every occupancy coordinate is continuous in the population.

**Proof.** Multiply each continuous policy coordinate by its fixed usage coefficient and add the finitely many products.
-/

theorem occupancy_continuous {A : Type*} (K : X → A → ℝ) (y : A) :
    Continuous (fun m => occupancy K m y) := by
  unfold occupancy
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const

/-!
**Lemma.** The potential is continuous.

**Proof.** The private bill is a finite sum of scalar multiples of coordinates. The facility energy is a finite sum of polynomials of continuous occupancy coordinates. Adding the two continuous terms preserves continuity.
-/

theorem potential_continuous (K : X → Y → ℝ) (b : X → ℝ) (s u : Y → ℝ) :
    Continuous (potential K b s u) := by
  have h : Continuous (fun m => bill m b) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  unfold potential energy
  refine h.add (continuous_finsetSum _ fun y _ => ?_)
  have hy := occupancy_continuous K y
  exact (continuous_const.mul hy).add ((continuous_const.mul (hy.pow 2)).div_const 2)

/-!
**Existence theorem.** For a nonempty finite policy set, every affine facility network defined above has an equilibrium.

**Proof.** Choose any policy. Its pure population witnesses that the compact feasible set is nonempty. Apply the extreme value theorem to the continuous potential. Its minimizer is an equilibrium by the small step argument. This proof establishes existence for the stated network form. It makes no assertion for an arbitrary discontinuous response field.
-/

theorem affine_network_exists [Nonempty X] (K : X → Y → ℝ) (b : X → ℝ)
    (s u : Y → ℝ) : ∃ m, Equilibrium (network K b (affine s u)) m := by
  classical
  obtain ⟨i⟩ := ‹Nonempty X›
  obtain ⟨m, hm, h⟩ := (population_compact X).exists_isMinOn
    ⟨_, pure_population i⟩ (potential_continuous K b s u).continuousOn
  exact ⟨m, potential_min_equilibrium hm (fun _ hn => h hn)⟩

/-!
An attractive facility can have a negative slope. Even then the minimum construction works, although the monotonicity estimates may disappear. Existence and identification therefore rest on different hypotheses.

# 7. Dynamic games on a finite state space

## Reinterpreting the finite set

From here $`X` denotes a state space. At time $`k` an agent at $`i` selects a distribution over next states. A Markov policy $`P` gives one such row $`P_k(i,\cdot)` at each time and state. We require a probability row everywhere, including states that the population never visits. This makes the policy meaningful for a deviating player who may reach an unexpected state.

For an initial law $`a`, write $`m^P_0=a` and define the forward evolution by

$$`m^P_{k+1}(j)=\sum_i m^P_k(i)P_k(i,j).`

Policies are defined for every natural time. A game of horizon $`T` only uses the first $`T` transitions. The construction therefore includes a game with no transitions when $`T=0`.
-/

def Stochastic (P : ℕ → X → X → ℝ) : Prop :=
  ∀ k i, Population (P k i)

def flow (a : X → ℝ) (P : ℕ → X → X → ℝ) : ℕ → X → ℝ
  | 0 => a
  | k + 1 => occupancy (P k) (flow a P k)

/-!
## The frozen flow

Suppose a move from $`i` to $`j` costs $`C_k(i,j)`. An additional state charge is $`L_k(z_k)_i` for a given population flow $`z`. The terminal charge is the vector $`G(z_T)`. Let

$$`D^P_k(i)=\sum_jP_k(i,j)C_k(i,j),`

$$`A_k(z,P)=B(m^P_k,D^P_k)+B(m^P_k,L_k(z_k)).`

The complete bill is

$$`J(z,P)=\sum_{k=0}^{T-1}A_k(z,P)+B(m^P_T,G(z_T)).`

The flow $`m^P` gives the law of the player under the test policy. The separate flow $`z` determines the field. All comparisons in this model use the same initial population $`a`.
-/

def expenses (C : ℕ → X → X → ℝ) (P : ℕ → X → X → ℝ) (k : ℕ) (i : X) : ℝ :=
  bill (P k i) (C k i)

def stage (C : ℕ → X → X → ℝ) (L : ℕ → (X → ℝ) → X → ℝ)
    (z : ℕ → X → ℝ) (a : X → ℝ) (P : ℕ → X → X → ℝ) (k : ℕ) : ℝ :=
  bill (flow a P k) (expenses C P k) + bill (flow a P k) (L k (z k))

def journey (C : ℕ → X → X → ℝ) (L : ℕ → (X → ℝ) → X → ℝ)
    (G : (X → ℝ) → X → ℝ) (T : ℕ) (z : ℕ → X → ℝ) (a : X → ℝ)
    (P : ℕ → X → X → ℝ) : ℝ :=
  (∑ k ∈ range T, stage C L z a P k) + bill (flow a P T) (G (z T))

/-!
A dynamic $`\varepsilon`-equilibrium is a stochastic policy $`P` such that

$$`J(m^P,P)\leq J(m^P,Q)+\varepsilon`

for every stochastic Markov policy $`Q`. The charge flow is consistent with the crowd policy on the left and remains frozen at that same flow on the right. The condition concerns expected cost from the specified initial law. It allows arbitrary behavior at states unreachable from that law whenever this leaves the comparison unchanged.
-/

def Dynamic (C : ℕ → X → X → ℝ) (L : ℕ → (X → ℝ) → X → ℝ)
    (G : (X → ℝ) → X → ℝ) (T : ℕ) (a : X → ℝ)
    (P : ℕ → X → X → ℝ) (ε : ℝ) : Prop :=
  Stochastic P ∧ ∀ Q, Stochastic Q →
    journey C L G T (flow a P) a P ≤ journey C L G T (flow a P) a Q + ε

variable {a : X → ℝ} {C P Q : ℕ → X → X → ℝ}
variable {L : ℕ → (X → ℝ) → X → ℝ} {z v : ℕ → X → ℝ} {T : ℕ}

/-!
## Two elementary propagation laws

**Forward law.** Starting at a population and following a stochastic policy gives a population at every time.

**Proof.** At zero this is the initial law assumption. In the induction step the next population is the occupancy obtained from a probability table and the previous population. Apply the occupancy lemma.
-/

theorem flow_population (ha : Population a) (hP : Stochastic P) (k : ℕ) :
    Population (flow a P k) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact occupancy_population (hP k) ih

/-!
**Backward averaging.** For any next-state vector $`u`,

$$`B(m^P_k,P_k u)=B(m^P_{k+1},u).`

**Proof.** Apply the adjoint identity to the table $`P_k` and the law at time $`k`. Its induced occupancy is the next law by definition of the recursion.
-/

theorem forward_backward (a : X → ℝ) (P : ℕ → X → X → ℝ) (k : ℕ) (v : X → ℝ) :
    bill (flow a P k) (expected (P k) v) = bill (flow a P (k+1)) v :=
  occupancy_adjoint _ _ _

/-!
# 8. Bellman inequalities as certificates

## A lower bound for every possible deviation

Imagine an auditor who has access to a candidate policy and a vector of quoted continuation costs $`v_k` at every date. Fix a charge flow $`z`. The audit starts from inequalities that can be checked one move at a time.

$$`v_k(i)\leq C_k(i,j)+L_k(z_k)_i+v_{k+1}(j),\qquad k<T.`

**One-state bound.** For each current state $`i`, $`v_k(i)` is no larger than the sum of the expected move cost, the state charge and the expected next value under any stochastic row at $`i`.

**Proof.** Average the move inequalities over $`j` with the policy probabilities in that row. Separate the next value and the move cost by additivity of bills. The state charge is constant in $`j` and the row sums to one.
-/

theorem continuation_bound (hP : Stochastic P) {k : ℕ}
    (hv : ∀ i j, v k i ≤ C k i j + L k (z k) i + v (k+1) j) (i : X) :
    v k i ≤ expenses C P k i + L k (z k) i + expected (P k) (v (k+1)) i := by
  have h := bill_lower (hP k i) (hv i)
  rw [bill_add, bill_shift (hP k i)] at h
  exact h

/-!
**One-stage bound.** Under the same inequalities,

$$`B(m^P_k,v_k)\leq A_k(z,P)+B(m^P_{k+1},v_{k+1}).`

**Proof.** Average the one-state inequalities with respect to the law $`m^P_k`. The first two terms give the stage bill. Move the last term forward by the backward averaging identity. Stochasticity guarantees the nonnegative averaging weights.
-/

theorem stage_bound (ha : Population a) (hP : Stochastic P) {k : ℕ}
    (hv : ∀ i j, v k i ≤ C k i j + L k (z k) i + v (k+1) j) :
    bill (flow a P k) (v k) ≤ stage C L z a P k + bill (flow a P (k+1)) (v (k+1)) := by
  have h := bill_mono (flow_population ha hP k) (continuation_bound hP hv)
  rw [bill_add, bill_add, forward_backward] at h
  exact h

/-!
## Telescoping with a terminal condition

**Path bound.** The initial quote $`B(a,v_0)` is bounded above by the sum of all stage bills plus the expected final quote $`B(m^P_T,v_T)`.

**Proof.** Induct on the horizon. At horizon zero both expressions are $`B(a,v_0)`. At the next horizon use the induction hypothesis up to the preceding date. Replace the expected quote on that date by the one-stage upper bound. The new stage appends to the sum and the final quote advances one date.
-/

theorem path_lower (ha : Population a) (hP : Stochastic P)
    (hv : ∀ k < T, ∀ i j, v k i ≤ C k i j + L k (z k) i + v (k+1) j) :
    bill a (v 0) ≤ (∑ k ∈ range T, stage C L z a P k) +
      bill (flow a P T) (v T) := by
  induction T with
  | zero => simp [flow]
  | succ T ih =>
    have h := ih (fun k hk => hv k (Nat.lt_succ_of_lt hk))
    have h' := stage_bound ha hP (hv T (Nat.lt_succ_self T))
    rw [sum_range_succ]
    linarith

/-!
**Bellman lower bound.** If also $`v_T(i)\leq G(z_T)_i` for all states, then $`B(a,v_0)\leq J(z,P)` for every stochastic $`P`.

**Proof.** Apply the path bound. The terminal law is a population, so the coordinate inequality between terminal quotes and charges remains valid upon averaging. Replace the final quote by that larger bill.
-/

theorem bellman_bound (ha : Population a) (hP : Stochastic P)
    (hv : ∀ k < T, ∀ i j, v k i ≤ C k i j + L k (z k) i + v (k+1) j)
    (hT : ∀ i, v T i ≤ G (z T) i) :
    bill a (v 0) ≤ journey C L G T z a P := by
  unfold journey
  exact (path_lower ha hP hv).trans (by
    linarith [bill_mono (flow_population ha hP T) hT])

/-!
**Verification theorem.** Take $`z=m^P`. Suppose the move and terminal inequalities hold at this flow, and the actual bill satisfies $`J(m^P,P)-B(a,v_0)\leq\varepsilon`. Then $`P` is a dynamic $`\varepsilon`-equilibrium.

**Proof.** Let $`Q` be any stochastic deviation. Apply the Bellman lower bound to $`Q` while retaining the charges determined by $`m^P`. Thus $`B(a,v_0)\leq J(m^P,Q)`. Combining this with the audit gap gives the dynamic comparison for $`Q`.
-/

theorem verify_dynamic (ha : Population a) (hP : Stochastic P)
    (hv : ∀ k < T, ∀ i j, v k i ≤ C k i j + L k (flow a P k) i + v (k+1) j)
    (hT : ∀ i, v T i ≤ G (flow a P T) i)
    (hg : journey C L G T (flow a P) a P - bill a (v 0) ≤ ε) :
    Dynamic C L G T a P ε := by
  refine ⟨hP, fun Q hQ => ?_⟩
  linarith [bellman_bound ha hQ (z := flow a P) hv hT]

/-!
**Audit exercise.** Which initial distribution enters the certified lower bound if a deviation changes every transition from the first date onward?

**Solution.** It remains $`a`. The induction in the path bound begins before any transition. The policy changes subsequent test laws, and the move inequalities already allow every possible next state. The verification theorem therefore compares policies with a common initial law, including a completely different transition rule at time zero.

# 9. Identifying the terminal distribution

## Cancelling the transport costs

Fix the initial law and compare policies $`P,Q`. Write $`m=m^P` and $`n=m^Q`. The dynamic model above permits a separate argument for identifying the distribution at the final date. It avoids requiring that every pair of state laws be separated by the running charges.

**Stage identity.** At each time $`k`,

$$`A_k(m,P)-A_k(m,Q)+A_k(n,Q)-A_k(n,P)=I_{L_k}(m_k,n_k).`

**Proof.** The expected private move bill of $`P` appears with each sign. The same holds for $`Q`. What remains is a difference of state bills under $`m_k` plus the reversed difference under $`n_k`. The four-bill identity recognizes their sum. The cancellation uses the specific assumption that the move table itself is independent of the charge flow.
-/

theorem stage_interaction (C P Q : ℕ → X → X → ℝ)
    (L : ℕ → (X → ℝ) → X → ℝ) (a : X → ℝ) (k : ℕ) :
    stage C L (flow a P) a P k - stage C L (flow a P) a Q k +
      (stage C L (flow a Q) a Q k - stage C L (flow a Q) a P k) =
        interaction (L k) (flow a P k) (flow a Q k) := by
  unfold stage
  rw [interaction_expand]
  ring

/-!
## Comparing two dynamic policies

**Theorem.** If $`P` and $`Q` are dynamic approximate equilibria with tolerances $`\varepsilon` and $`\delta`, then

$$`\sum_{k=0}^{T-1} I_{L_k}(m_k,n_k)+I_G(m_T,n_T)\leq\varepsilon+\delta.`

**Proof.** Test $`P` against $`Q` in the environment generated by $`P`. Test $`Q` against $`P` in the environment generated by $`Q`. Add both comparisons. Expand the complete bills into stage and terminal parts and collect the terms by date. The stage identity treats every running contribution and the four-bill identity treats the terminal one.
-/

theorem dynamic_comparison (hP : Dynamic C L G T a P ε)
    (hQ : Dynamic C L G T a Q δ) :
    (∑ k ∈ range T, interaction (L k) (flow a P k) (flow a Q k)) +
      interaction G (flow a P T) (flow a Q T) ≤ ε + δ := by
  have hp := hP.2 _ hQ.1
  have hq := hQ.2 _ hP.1
  unfold journey at hp hq
  simp only [← stage_interaction C P Q L a, sum_add_distrib, sum_sub_distrib,
    interaction_expand G]
  linarith

/-!
**Terminal stability theorem.** Assume every running field before $`T` is monotone and the terminal field is strongly monotone with $`\mu>0`. Then

$$`S(m_T,n_T)\leq(\varepsilon+\delta)/\mu.`

**Proof.** The forward laws show that all the arguments of the fields are populations. Running monotonicity makes every term of the sum nonnegative. Discard the sum from the left side of the dynamic comparison. Bound the remaining interaction below by $`\mu S(m_T,n_T)` and divide by $`\mu`.
-/

theorem terminal_error (ha : Population a) (hP : Dynamic C L G T a P ε)
    (hQ : Dynamic C L G T a Q δ) (hL : ∀ k < T, Monotonicity (L k))
    (hG : Strong G μ) (hμ : 0 < μ) :
    squared (flow a P T) (flow a Q T) ≤ (ε + δ) / μ := by
  have h : 0 ≤ ∑ k ∈ range T, interaction (L k) (flow a P k) (flow a Q k) :=
    sum_nonneg fun k hk => hL k (mem_range.mp hk) _ _
      (flow_population ha hP.1 k) (flow_population ha hQ.1 k)
  rw [le_div_iff₀ hμ, mul_comm]
  apply (hG _ _ (flow_population ha hP.1 T) (flow_population ha hQ.1 T)).trans
  linarith [dynamic_comparison hP hQ]

/-!
**Exercise.** Under these assumptions, does agreement of the terminal distribution require specifying an optimal feedback rule at every state?

**Solution.** Take any two exact equilibria. The terminal stability theorem gives zero squared distance between their terminal laws. Hence they agree regardless of how their policies were selected. This argument identifies only the terminal law. The estimates have discarded all running contributions and therefore supply no positive coefficient controlling earlier distances.
-/

theorem terminal_unique (ha : Population a) (hP : Dynamic C L G T a P 0)
    (hQ : Dynamic C L G T a Q 0) (hL : ∀ k < T, Monotonicity (L k))
    (hG : Strong G μ) (hμ : 0 < μ) :
    flow a P T = flow a Q T := by
  apply squared_zero.mp
  exact le_antisymm (by simpa using terminal_error ha hP hQ hL hG hμ)
    (squared_nonneg _ _)

/-!
# 10. Two policies and a toll

## An equilibrium that moves to the boundary

Use two policies labeled true and false. Write $`p(r)` for shares $`r` at true and $`1-r` at false. Players pay their own policy's share as a congestion charge. The true policy carries an extra toll $`x`, which may be negative. Thus the cost vector at $`p(r)` has entries $`r+x` and $`1-r`.
-/

def pair (r : ℝ) (i : Bool) : ℝ := if i then r else 1 - r

def binaryField (x : ℝ) (m : Bool → ℝ) (i : Bool) : ℝ :=
  m i + if i then x else 0

/-!
**Lemma.** For $`r\in[0,1]`, $`p(r)` is a population.

**Proof.** The two shares are nonnegative under the interval assumptions, and their sum is one.
-/

theorem pair_population {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) : Population (pair r) := by
  constructor
  · intro i
    cases i <;> simp [pair, hr, hu]
  · simp [pair]

/-!
**Lemma.** The two-policy field satisfies the strong inequality with coefficient one for every toll.

**Proof.** In the difference of two costs at the same policy the toll disappears. The cost difference is the share difference, so each product in the interaction is precisely the squared difference. Summing gives equality in the strong inequality.
-/

theorem binary_strong (x : ℝ) : Strong (binaryField x) 1 := by
  intro m n _ _
  rw [one_mul]
  apply le_of_eq
  unfold squared interaction
  apply sum_congr rfl
  intro i _
  unfold binaryField
  ring

/-!
**Equal cost test.** For any finite field, if all costs at a population equal the same real number, that population is an equilibrium.

**Proof.** The average cost equals the common number. Each pure deviation has that same cost, so all the zero tolerance tests hold.
-/

theorem constant_response (hm : Population m) {r : ℝ} (h : ∀ i, F m i = r) :
    Equilibrium F m := by
  apply (approx_pure hm).mpr
  rw [show F m = (fun _ => r) from funext h, bill_constant hm]
  simp

/-!
## Solving the three regimes

**Interior formula.** When $`-1\leq x\leq 1`, the population with true share $`r=(1-x)/2` is an equilibrium.

**Proof.** The toll bounds ensure that the share is in the unit interval. Substitution gives $`r+x=(1+x)/2` and $`1-r=(1+x)/2`. Invoke the equal cost test. This computation includes the endpoints where one policy becomes empty.
-/

theorem binary_interior {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    Equilibrium (binaryField x) (pair ((1 - x)/2)) := by
  apply constant_response (pair_population (by linarith) (by linarith))
    (r := (1 + x)/2)
  intro i
  cases i <;> simp [binaryField, pair] <;> ring

/-!
**Left regime.** If $`x\leq-1`, all mass at true is an equilibrium.

**Proof.** The occupied policy costs $`1+x\leq0` while the vacant policy costs zero. The bill equals the occupied cost and passes both pure comparisons.
-/

theorem binary_left {x : ℝ} (hx : x ≤ -1) :
    Equilibrium (binaryField x) (pair 1) := by
  apply (approx_pure (pair_population (by norm_num) le_rfl)).mpr
  intro i
  cases i <;> simp [bill, pair, binaryField]
  linarith

/-!
**Right regime.** If $`x\geq1`, all mass at false is an equilibrium.

**Proof.** The occupied policy costs one while the vacant policy costs $`x\geq1`. Again the occupied bill passes both pure comparisons.
-/

theorem binary_right {x : ℝ} (hx : 1 ≤ x) :
    Equilibrium (binaryField x) (pair 0) := by
  apply (approx_pure (pair_population le_rfl (by norm_num))).mpr
  intro i
  cases i <;> simp [bill, pair, binaryField]
  linarith

/-!
**Theorem.** For every real toll this game has exactly one equilibrium population.

**Proof.** Split the real line at $`-1` and $`1`. The three constructions cover all cases and hence give existence. Apply the uniqueness result to the strong inequality with coefficient one. This also resolves the overlap of the formulas at the two thresholds.
-/

theorem binary_exact (x : ℝ) :
    ∃! m, Equilibrium (binaryField x) m := by
  have h : ∃ m, Equilibrium (binaryField x) m := by
    rcases le_total x (-1) with hl | hl
    · exact ⟨_, binary_left hl⟩
    rcases le_total 1 x with hu | hu
    · exact ⟨_, binary_right hu⟩
    exact ⟨_, binary_interior hl hu⟩
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm, fun _ hn => strong_unique (binary_strong x) zero_lt_one hn hm⟩

/-!
## A warning about best responses

**Worked calculation.** Remove the toll. For a population with true share $`r\geq1/2` the false policy is best and exploitability is $`r(2r-1)`.

**Proof.** Its cost $`1-r` is at most $`r`. The average cost is $`r^2+(1-r)^2`. Subtract $`1-r` and collect terms to obtain $`2r^2-r`. For interpretation as a population, take $`r\leq1` as well.
-/

theorem binary_exploit {r : ℝ} (hl : 1/2 ≤ r) :
    Best (binaryField 0 (pair r)) false ∧
    exploit (binaryField 0) (pair r) false = r * (2 * r - 1) := by
  constructor
  · intro i
    cases i <;> simp [binaryField, pair]
    linarith
  · simp [exploit, bill, binaryField, pair]
    ring

/-!
**Counterexample.** A rule that sends the entire population to a current best policy can oscillate despite strong monotonicity and uniqueness.

**Proof.** Beginning with all mass at true, false costs zero while true costs one, so moving the crowd to false is a best response to the frozen environment. At the resulting population the costs reverse. Sending the crowd to true now returns to the original state. Each endpoint fails one pure deviation test. These two comparisons exhibit a cycle of valid full responses.
-/

theorem oscillation :
    Best (binaryField 0 (pair 1)) false ∧ Best (binaryField 0 (pair 0)) true ∧
    ¬ Equilibrium (binaryField 0) (pair 1) ∧ ¬ Equilibrium (binaryField 0) (pair 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> norm_num [binaryField, pair]
  · intro i
    cases i <;> norm_num [binaryField, pair]
  · intro h
    have hu := (approx_pure h.1).mp h false
    norm_num [bill, binaryField, pair] at hu
  · intro h
    have hu := (approx_pure h.1).mp h true
    norm_num [bill, binaryField, pair] at hu

/-!
**Exercise.** Mix the initial population and its first best response with equal weights. Is the result stationary in the equilibrium sense?

**Solution.** The mixture has half the mass at each policy. This is the interior formula at toll zero, hence an equilibrium. The exercise certifies that particular step. Convergence of a general sequence of partial updates would require an argument about every subsequent step.
-/

theorem half_response :
    Equilibrium (binaryField 0) (blend (pair 1) (pair 0) (1/2)) := by
  have he : blend (pair 1) (pair 0) (1/2) = pair ((1 - 0)/2) := by
    funext i
    cases i <;> norm_num [blend, pair]
  rw [he]
  exact binary_interior (by norm_num) (by norm_num)

/-!
## Why observing loads can be easier

**Counterexample.** Suppose two policies have identical facility rows in a two-facility model, private costs are zero and the facility field is the zero-toll congestion field. There are distinct equilibrium populations with equal loads.

**Proof.** At every population the identical rows assign the same usage charge to the two policies. Apply the equal cost test to both pure populations. They differ at true, yet their load vectors are the two identical rows. Thus even a strongly monotone field on facilities may be unable to distinguish the policy populations. The construction allows probability rows and in fact needs only equality of the two rows.
-/

theorem clone_equilibria (K : Bool → Bool → ℝ) (hK : K true = K false) :
    ∃ m n, m ≠ n ∧ Equilibrium (network K (fun _ => 0) (binaryField 0)) m ∧
      Equilibrium (network K (fun _ => 0) (binaryField 0)) n ∧
      occupancy K m = occupancy K n := by
  have he : ∀ m, Population m →
      Equilibrium (network K (fun _ => 0) (binaryField 0)) m := by
    intro m hm
    apply constant_response hm (r := expected K (binaryField 0 (occupancy K m)) false)
    intro i
    cases i <;> simp [network, expected, hK]
  refine ⟨pair 0, pair 1, ?_, he _ (pair_population le_rfl (by norm_num)),
    he _ (pair_population (by norm_num) le_rfl), ?_⟩
  · intro h
    have hu := congrFun h true
    norm_num [pair] at hu
  · funext i
    simp [occupancy, pair, hK]

/-!
# 11. A dynamic example at every horizon

## A policy that resets the distribution

Return to the dynamic game and take two states. The initial law $`a` assigns each state one half. A policy called reset uses this same law as the next-state distribution regardless of the current state or date. Each move has zero private cost. Running and terminal charges equal the current state shares, using the zero-toll field of the preceding chapter.
-/

def fair : Bool → ℝ := fun _ => 1/2

def reset : ℕ → Bool → Bool → ℝ := fun _ _ => fair

/-!
**Lemma.** The fair law is a population and reset is stochastic.

**Proof.** Each coordinate equals the nonnegative number one half. Their sum is one. Every transition row is exactly that population.
-/

theorem fair_population : Population fair := by
  constructor
  · intro i
    norm_num [fair]
  · norm_num [fair]

theorem reset_valid : Stochastic reset :=
  fun _ _ => fair_population

/-!
**Flow lemma.** The reset policy produces the fair law at every time.

**Proof.** This is the initial law. If the previous law is fair, either destination receives one half of each of the two masses of size one half. Its new mass is therefore $`1/4+1/4=1/2`. Induct on the date.
-/

theorem reset_flow (k : ℕ) : flow fair reset k = fair := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [flow, ih]
    funext i
    norm_num [occupancy, reset, fair]

/-!
## Computing the bill and its certificate

**Proposition.** At horizon $`T`, the bill of reset in its own environment is $`(T+1)/2`.

**Proof.** Every running state charge is one half at both states by the flow lemma. Its expected cost is one half, and the private move charge vanishes. Sum these $`T` identical stage costs and include one further half for the terminal charge. In particular a zero horizon still incurs the terminal amount.
-/

theorem fair_journey (T : ℕ) :
    journey (fun _ _ _ => 0) (fun _ => binaryField 0) (binaryField 0)
      T (flow fair reset) fair reset = (T + 1 : ℝ)/2 := by
  have hs : ∀ k, stage (fun _ _ _ => 0) (fun _ => binaryField 0)
      (flow fair reset) fair reset k = 1/2 := by
    intro k
    unfold stage
    rw [reset_flow]
    norm_num [bill, expenses, binaryField, fair]
  unfold journey
  simp only [hs, reset_flow]
  norm_num [bill, binaryField, fair]
  ring

/-!
**Theorem.** Reset is an exact dynamic equilibrium for every finite horizon.

**Proof.** Use the quotes $`v_k(i)=(T-k+1)/2` at either state. At each date before $`T`, a zero move cost plus a state charge of one half plus the next quote equals the current quote. Each terminal quote equals the actual terminal charge. Finally the initial average quote is $`(T+1)/2`, exactly the actual bill. The Bellman verification theorem applies with gap zero.
-/

theorem fair_dynamic (T : ℕ) :
    Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0)
      (binaryField 0) T fair reset 0 := by
  let v : ℕ → Bool → ℝ := fun k _ => ((T : ℝ) - k + 1)/2
  apply verify_dynamic fair_population reset_valid (v := v)
  · intro k _ i j
    rw [reset_flow]
    simp [v, binaryField, fair]
    linarith
  · intro i
    rw [reset_flow]
    simp [v, binaryField, fair]
  · rw [fair_journey, bill_constant fair_population]
    simp

/-!
**Exercise.** Another programmer reports an exact equilibrium with a different transition rule. Can that equilibrium end with an unequal distribution between the two states?

**Solution.** All running fields satisfy the strong inequality with coefficient one and hence are monotone. The terminal field also has coefficient one. Apply terminal uniqueness to compare the reported equilibrium with reset. The latter ends at the fair law, so the former must end there too.
-/

theorem fair_terminal {Q : ℕ → Bool → Bool → ℝ}
    (hQ : Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0)
      (binaryField 0) T fair Q 0) :
    flow fair Q T = fair := by
  have h := terminal_unique fair_population hQ (fair_dynamic T)
    (fun _ _ => strong_monotone (binary_strong 0) zero_le_one)
    (binary_strong 0) zero_lt_one
  exact h.trans (reset_flow T)

/-!
## Research directions and reading

The terminal estimate deliberately keeps only one coercive term. A natural research question is how much information about earlier laws survives if one measures congestion only through selected facilities. Can observations over several dates jointly distinguish trajectories that no single occupancy map can distinguish?

For the forward and backward formulation compare Gomes, Mohr and Souza, [Discrete mean field games](https://arxiv.org/abs/0903.1620). List the initial data, terminal data and policy constraints in each model before transferring a theorem between them.

For the computational role of the saving from deviation, see [Fictitious Play for Mean Field Games](https://proceedings.neurips.cc/paper/2020/hash/995ca733e3657ff9f5f3c823d73371e1-Abstract.html). Compare the algorithm studied there with a simultaneous full response. Which additional hypotheses or estimates would rule out the cycle demonstrated in the two-policy model?

-/

/-!
# 12. Which part of a trajectory is identified?

## Information lost by dropping the running terms

Two different notions of agreement can be measured in a dynamic game. One compares where players finish. Another compares the whole sequence of laws. If congestion is felt during the journey, two trajectories with identical terminal populations can still face very different charges. The four-bill comparison retains a term for each date. We can now exploit those terms.

**Running estimate.** Assume every running field before the horizon has strong monotonicity constant $`\mu>0` and the terminal field is monotone. For policies with tolerances $`\varepsilon` and $`\delta` from the same initial law, write $`m,n` for their flows. Then

$$`\sum_{k=0}^{T-1}S(m_k,n_k)\leq(\varepsilon+\delta)/\mu.`

**Proof.** Both flows are populations at every date. Apply the strong lower bound to the interaction at each running date and sum. The terminal interaction is nonnegative, so the full interaction bounds this running sum from above. The dynamic comparison bounds that full interaction by the sum of tolerances. Divide by $`\mu`. No assumption about separation of terminal charges was used.
-/

theorem running_error (ha : Population a) (hP : Dynamic C L G T a P ε)
    (hQ : Dynamic C L G T a Q δ) (hL : ∀ k < T, Strong (L k) μ)
    (hG : Monotonicity G) (hμ : 0 < μ) :
    (∑ k ∈ range T, squared (flow a P k) (flow a Q k)) ≤ (ε + δ) / μ := by
  rw [le_div_iff₀ hμ, mul_comm, mul_sum]
  have hr := hG _ _ (flow_population ha hP.1 T) (flow_population ha hQ.1 T)
  apply le_trans (b := ∑ k ∈ range T, interaction (L k) (flow a P k) (flow a Q k))
  · exact sum_le_sum fun k hk => hL k (mem_range.mp hk) _ _
      (flow_population ha hP.1 k) (flow_population ha hQ.1 k)
  · linarith [dynamic_comparison hP hQ]

/-!
## Keeping the last date

**Trajectory estimate.** If the terminal field has the same positive lower bound, then

$$`\sum_{k=0}^{T}S(m_k,n_k)\leq(\varepsilon+\delta)/\mu.`

**Proof.** Split the sum into running dates and the last date. Multiply by $`\mu`. Each resulting summand is bounded by the matching interaction, including the terminal summand. Use the dynamic comparison once for the combined sum. Applying two independent estimates instead would spend the error budget twice.
-/

theorem flow_error (ha : Population a) (hP : Dynamic C L G T a P ε)
    (hQ : Dynamic C L G T a Q δ) (hL : ∀ k < T, Strong (L k) μ)
    (hG : Strong G μ) (hμ : 0 < μ) :
    (∑ k ∈ range (T+1), squared (flow a P k) (flow a Q k)) ≤ (ε + δ) / μ := by
  rw [sum_range_succ, le_div_iff₀ hμ, mul_comm, mul_add, mul_sum]
  apply le_trans _ (dynamic_comparison hP hQ)
  apply add_le_add
  · exact sum_le_sum fun k hk => hL k (mem_range.mp hk) _ _
      (flow_population ha hP.1 k) (flow_population ha hQ.1 k)
  · exact hG _ _ (flow_population ha hP.1 T) (flow_population ha hQ.1 T)

/-!
**Uniqueness theorem.** Under these strong bounds any two exact equilibria produce the same state law at every date through $`T`.

**Proof.** The trajectory estimate has zero right side. The squared difference at any specified date is nonnegative and bounded above by the sum of all these nonnegative terms. Hence it vanishes, giving equality of the two state laws. The horizon restriction matters since transitions after the terminal date are absent from the objective.
-/

theorem flow_unique (ha : Population a) (hP : Dynamic C L G T a P 0)
    (hQ : Dynamic C L G T a Q 0) (hL : ∀ k < T, Strong (L k) μ)
    (hG : Strong G μ) (hμ : 0 < μ) (k : ℕ) (hk : k ≤ T) :
    flow a P k = flow a Q k := by
  have hu := flow_error ha hP hQ hL hG hμ
  simp only [add_zero, zero_div] at hu
  have h := single_le_sum
    (f := fun j => squared (flow a P j) (flow a Q j))
    (fun j _ => squared_nonneg _ _) (mem_range.mpr (Nat.lt_succ_of_le hk))
  exact squared_zero.mp (le_antisymm (h.trans hu) (squared_nonneg _ _))

/-!
**Exercise.** In the fair two-state game could an exact equilibrium concentrate the crowd in one state temporarily and restore balance just before the terminal date?

**Solution.** Every running and terminal field has coefficient one. Compare any equilibrium with reset using the uniqueness theorem. Reset gives the fair law at each date. Hence every exact equilibrium does so too, including at intermediate dates.
-/

theorem fair_all_dates {Q : ℕ → Bool → Bool → ℝ}
    (hQ : Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0)
      (binaryField 0) T fair Q 0) (k : ℕ) (hk : k ≤ T) :
    flow fair Q k = fair :=
  (flow_unique fair_population hQ (fair_dynamic T) (fun _ _ => binary_strong 0)
    (binary_strong 0) zero_lt_one k hk).trans (reset_flow k)

/-!
# 13. Observationally identical policies

## Comparing transitions instead of marginals

The uniqueness theorem concerns single-date distributions. Can the transition policy be reconstructed from the complete sequence of those distributions? Consider a second policy called stay. From either state it puts all next-state probability on that same state. Reset, in contrast, discards the current state before drawing again.
-/

def stay : ℕ → Bool → Bool → ℝ := fun _ i => purePolicy i

/-!
**Lemma.** Stay is stochastic.

**Proof.** Every transition row is the pure probability at the present state.
-/

theorem stay_valid : Stochastic stay := fun _ i => pure_population i

/-!
**Lemma.** The fair initial law remains fair under stay.

**Proof.** At time zero the assertion is the initial condition. If the two states have equal mass at time $`k`, each receives exactly its own mass and no mass from the other state. The two masses at time $`k+1` are again one half. Induction gives the claim at every date.
-/

theorem stay_flow (k : ℕ) : flow fair stay k = fair := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [flow, ih]
    funext i
    cases i <;> simp [occupancy, stay, purePolicy, fair]

/-!
## Cost of an arbitrary deviation

**Frozen environment lemma.** In the constant fair environment, every stochastic policy from the fair law costs $`(T+1)/2`.

**Proof.** Both state charges equal one half at every running date. The deviating player's actual law at that date may differ from the fair law, but it has unit mass by forward propagation. Its average charge is therefore one half. Every private move costs zero. Add the $`T` running halves and one further half for the terminal charge. The distinction between the test law and the frozen environment is essential to this computation.
-/

theorem fair_cost_invariant {P : ℕ → Bool → Bool → ℝ} (hP : Stochastic P)
    (T : ℕ) :
    journey (fun _ _ _ => 0) (fun _ => binaryField 0) (binaryField 0)
      T (fun _ => fair) fair P = (T + 1 : ℝ)/2 := by
  have he : binaryField 0 fair = (fun _ => (1/2 : ℝ)) := by
    funext i
    simp [binaryField, fair]
  have hs : ∀ k, stage (fun _ _ _ => 0) (fun _ => binaryField 0)
      (fun _ => fair) fair P k = 1/2 := by
    intro k
    unfold stage
    simp only [he, bill_constant (flow_population fair_population hP k)]
    simp [expenses, bill]
  unfold journey
  simp only [hs, he, bill_constant (flow_population fair_population hP T)]
  norm_num
  ring

/-!
**Sufficient condition.** Every stochastic policy generating the fair law at every date is an equilibrium for any finite horizon in this game.

**Proof.** Replace its charge flow by the constant fair environment. The frozen environment lemma gives exactly the same bill for the proposed policy and each deviation. Thus the zero tolerance comparison holds.
-/

theorem fair_criterion {P : ℕ → Bool → Bool → ℝ} (hP : Stochastic P)
    (hf : ∀ k, flow fair P k = fair) (T : ℕ) :
    Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0)
      (binaryField 0) T fair P 0 := by
  refine ⟨hP, fun Q hQ => ?_⟩
  rw [show flow fair P = (fun _ => fair) from funext hf,
    fair_cost_invariant hP, fair_cost_invariant hQ, add_zero]

/-!
**Exercise.** Give two equilibrium policies with identical flows but different transition probabilities at a state carrying positive mass. Explain why this can happen despite strong monotonicity.

**Solution.** Stay satisfies the preceding sufficient condition, and reset is already known to be an equilibrium. Their flows agree at every date. At true, the probability of returning to true is one under stay and one half under reset. The state itself has mass one half. This distinction occurs on an occupied state whenever the horizon permits a transition. Strong monotonicity separates the distributions entering the charges. The two policies produce identical arguments for every charge, so there is no contradiction.
-/

theorem distinct_dynamic (T : ℕ) :
    Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0) (binaryField 0)
      T fair stay 0 ∧
    Dynamic (fun _ _ _ => 0) (fun _ => binaryField 0) (binaryField 0)
      T fair reset 0 ∧
    (∀ k, flow fair stay k = flow fair reset k) ∧
    (∀ k, stay k true true ≠ reset k true true) := by
  refine ⟨fair_criterion stay_valid stay_flow T, fair_dynamic T,
    fun k => (stay_flow k).trans (reset_flow k).symm, ?_⟩
  intro k
  norm_num [stay, reset, fair, purePolicy]

/-!
## Research seminar and further reading

Read [Probabilistic approach to finite state mean field games](https://arxiv.org/abs/1704.00984). Contrast a best response to a frozen population flow with consistency of the flow that the responses generate. Which estimates would still be needed to justify a limit of many interacting players?
-/

end MeanFieldGames
end
