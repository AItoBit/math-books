import Mathlib.Basic.Real.Basic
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

namespace RoughModels

/-!
# Model Uncertainty and Rough Volatility

**Memory kernels and robust price bounds**

Which part of an observed discrepancy comes from the law of the shocks and which part comes from memory? We analyze this question on a grid, starting with deterministic records. A model can match a short history and miss a longer lag. The closing problem asks how much a market constraint can tell us on its own.

## A route through the proofs

The catalogue preparation is C22, N21. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. A path with memory

A desk calibrates a model on daily observations and then uses it at five-minute resolution. Two calibrations agree on the variance of the daily innovation. Why might they disagree on the size of revisions to tomorrow's forecast? Begin by separating uncertainty about the shape of a memory kernel from uncertainty about the law of the driving shocks.

Let $`z_0,z_1,\ldots` be a record of shocks, newest first. The observed quantity is a linear driver for log volatility. A kernel $`K_j` assigns weight to lag $`j`. Our finite Volterra sum is
$$`X_n(K,z)=\sum_{j=0}^{n-1} K_j z_j.`
It is important to specify the grid. For a fractional kernel behaving like $`t^{H-1/2}` with $`0<H<1/2`, sampling right at lag zero would encounter a singularity. Lag zero in our sum represents the newest cell and its weight must be supplied by the discretization. We assume no stochastic integration theorem.
-/

noncomputable def driver (n : ℕ) (K z : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range n, K j * z j

/-!
## The uncertainty set on a fixed record

**Identity.** Changing kernels is the same as applying the difference kernel. Subtract term by term and factor out the common shock. This relies on using the same path for the two runs.
-/

theorem subtract_kernel (n : ℕ) (K L z : ℕ → ℝ) :
    driver n K z - driver n L z = driver n (fun j => K j - L j) z := by
  simp only [driver, sub_mul, sum_sub_distrib]

/-!
**Pathwise estimate.** If every shock on the window has magnitude at most $`M`, the output discrepancy is bounded by $`M` times the sum of the absolute kernel errors. Apply the triangle inequality to the difference sum and use the bound on each factor. No independence assumption enters.
-/

theorem path_bound (n : ℕ) (K L z : ℕ → ℝ) (M : ℝ)
    (hz : ∀ j < n, |z j| ≤ M) :
    |driver n K z - driver n L z| ≤
      (∑ j ∈ range n, |K j - L j|) * M := by
  rw [subtract_kernel, driver, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hz i (mem_range.mp hi)) (abs_nonneg _)

/-!
**Exercise.** Find a witness for sharpness in the unit box, including the case of zero kernel error.

**Solution.** At each lag take a positive shock if the difference is nonnegative and a negative one otherwise. Then every product equals its magnitude, and all shocks lie on the boundary. This adversarial construction is allowed for the pathwise box. It gives no reason for such a path to be typical under a probabilistic model.
-/

noncomputable def witness (K L : ℕ → ℝ) (i : ℕ) : ℝ :=
  if 0 ≤ K i - L i then 1 else -1

theorem witness_unit (K L : ℕ → ℝ) (i : ℕ) : |witness K L i| = 1 := by
  unfold witness
  split <;> norm_num

theorem attain (n : ℕ) (K L : ℕ → ℝ) :
    driver n K (witness K L) - driver n L (witness K L) =
    ∑ j ∈ range n, |K j - L j| := by
  rw [subtract_kernel, driver]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ K i - L i
  · simp [witness, h, abs_of_nonneg h]
  · simp [witness, h, abs_of_neg (lt_of_not_ge h)]

/-!
# 2. Compressing the past

The full record grows each day. Consider a kernel $`K_j=r^j`. A new shock enters with coefficient one and all previous coefficients acquire a common multiplier. Define the shifted record by placing the new shock at the head and copying the old record one position to the right.
-/

noncomputable def push (x : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | j + 1 => z j

/-!
**Update theorem.** For any real multiplier the new response equals the latest shock plus the multiplier times the old response. Split the sum at zero. On the remaining range use $`r^{j+1}=r^j r` and take $`r` outside. Stability of this recursion over long runs would require further restrictions on the multiplier.
-/

theorem state_step (n : ℕ) (x r : ℝ) (z : ℕ → ℝ) :
    driver (n + 1) (fun j => r ^ j) (push x z) =
    x + r * driver n (fun j => r ^ j) z := by
  unfold driver
  rw [sum_range_succ', mul_sum]
  simp only [push, pow_zero, one_mul, pow_succ]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-!
## A bank of factors

Approximate the kernel by a finite mixture $`\sum_i a_i r_i^j`. Each decay parameter gets its own state. The weights may be signed. In the next chapter positivity will have a different role.
-/

noncomputable def bank {I : Type} [Fintype I] (a r : I → ℝ) (j : ℕ) : ℝ :=
  ∑ i, a i * r i ^ j

/-!
**Realization theorem.** The output is the weighted sum of the individual factor responses. Expand the kernel, exchange the two finite sums and move each factor weight outside the lag sum. Applying the previous update to each summand yields a recursive formula for the bank.
-/

theorem realize {I : Type} [Fintype I] (n : ℕ) (a r : I → ℝ) (z : ℕ → ℝ) :
    driver n (bank a r) z =
    ∑ i, a i * driver n (fun j => r i ^ j) z := by
  simp only [driver, bank, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_assoc]

theorem lift_step {I : Type} [Fintype I] (n : ℕ) (a r : I → ℝ)
    (x : ℝ) (z : ℕ → ℝ) :
    driver (n + 1) (bank a r) (push x z) =
      ∑ i, a i * (x + r i * driver n (fun j => r i ^ j) z) := by
  rw [realize]
  exact sum_congr rfl fun i _ => by rw [state_step]

/-!
# 3. What the first three lags reveal

Suppose the first three kernel samples are $`m_0,m_1,m_2`. The determinant $`m_0m_2-m_1^2` tests whether a single geometric sequence could explain them.

**One-factor restriction.** For $`m_j=ar^j` the determinant is zero. Both terms are $`a^2r^2`. With two factors it becomes $`ab(r-s)^2`. Expand both products. The two pure terms disappear, leaving only the interaction. Thus strict positivity with two positive weights and distinct rates is an obstruction to exact one-factor compression.
-/

theorem one_factor (a r : ℝ) : a * (a * r^2) - (a*r)^2 = 0 := by ring

theorem two_factor (a b r s : ℝ) :
    (a+b) * (a*r^2 + b*s^2) - (a*r+b*s)^2 = a*b*(r-s)^2 := by ring

theorem detect {a b r s : ℝ} (ha : 0 < a) (hb : 0 < b) (h : r ≠ s) :
    0 < (a+b) * (a*r^2 + b*s^2) - (a*r+b*s)^2 := by
  rw [two_factor]
  exact mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-!
**Exercise.** Construct two positive-weight histories with the same first two samples but different third samples.

**Solution.** Use a single rate one half with unit weight. Compare equal weights on one quarter and three quarters. The mean rates coincide. Their second moments differ by one sixteenth. In a model with those exact kernels, a pulse at lag two distinguishes the drivers.
-/

theorem match_two :
    (1/2 : ℝ) + 1/2 = 1 ∧
    (1/2 : ℝ)*(1/4) + (1/2)*(3/4) = 1/2 ∧
    (1/2 : ℝ)*(1/4)^2 + (1/2)*(3/4)^2 - (1/2)^2 = 1/16 := by
  norm_num

/-!
# 4. Mean square on a finite scenario space

A box bound discards the cancellation available under a stochastic model. Let the finite scenarios carry weights $`p_\omega` and let $`Z_j(\omega)` be shocks. Assume unit second moments and vanishing cross moments on the window. For probabilistic language one also requires nonnegative weights summing to one. The identities below need only the second-moment equations.

**Projection lemma.** The cross moment of a response with shock $`j` is the coefficient $`K_j` when $`j<n`.

**Proof.** Expand the response and interchange the scenario and lag sums. The inner sum is the weighted cross moment multiplied by $`K_i`. Every off-diagonal term vanishes. The one surviving term lies in the lag range by hypothesis.
-/

def White {Ω : Type} [Fintype Ω] (n : ℕ) (p : Ω → ℝ) (Z : Ω → ℕ → ℝ) :=
  ∀ i < n, ∀ j < n, (∑ w, p w * Z w i * Z w j) = if i = j then 1 else 0

theorem project {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {Z : Ω → ℕ → ℝ}
    (h : White n p Z) (K : ℕ → ℝ) (j : ℕ) (hj : j < n) :
    ∑ w, p w * driver n K (Z w) * Z w j = K j := by
  simp only [driver, mul_sum, sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ range n, K i * (∑ w, p w * Z w i * Z w j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by ring
    _ = ∑ i ∈ range n, K i * (if i = j then 1 else 0) :=
      sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi) j hj]
    _ = K j := by simp [hj]

/-!
**Isometry.** The second moment of the response is the sum of squared coefficients. Expand just one copy of the response. The other copy remains available for the projection lemma. Substitution gives one square per lag. Applied to the difference kernel, the same calculation gives an exact mean-square approximation error.
-/

theorem energy {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {Z : Ω → ℕ → ℝ}
    (h : White n p Z) (K : ℕ → ℝ) :
    ∑ w, p w * (driver n K (Z w))^2 = ∑ i ∈ range n, (K i)^2 := by
  calc
    _ = ∑ w, ∑ i ∈ range n, K i * (p w * driver n K (Z w) * Z w i) := by
      refine sum_congr rfl fun w _ => ?_
      rw [sq, ← mul_assoc]
      conv_lhs => rhs; unfold driver
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, project h K i (mem_range.mp hi), sq]

theorem mse {Ω : Type} [Fintype Ω] {n : ℕ} {p : Ω → ℝ} {Z : Ω → ℕ → ℝ}
    (h : White n p Z) (K L : ℕ → ℝ) :
    ∑ w, p w * (driver n K (Z w) - driver n L (Z w))^2 =
      ∑ i ∈ range n, (K i - L i)^2 := by
  simp_rw [subtract_kernel]
  exact energy h _

/-!
# 5. Reading roughness across scales

A useful diagnostic is the energy of the newest cell. Under a self-similar specification its ratio on halving the time step is often modeled by $`q=2^{-2H}`. Treat $`q` as an input. A rough regime corresponds here to $`1/2<q<1`. This is a model for the innovation energy at a hierarchy of resolutions. It does not identify the path regularity of an observed process.

At level $`m` there are $`2^m` cells and each has energy $`a q^m`. The proxy below sums their energies. Historical changes to the driver are excluded from its definition.
-/

noncomputable def activity (a q : ℝ) (m : ℕ) : ℝ := 2 ^ m * (a * q ^ m)

/-!
**Scale theorem.** Halving the mesh multiplies total activity by $`2q`. Thus the Brownian benchmark $`q=1/2` gives constant activity. Above that benchmark, with positive initial energy, every step strictly increases total activity. The per-cell energy may nevertheless be shrinking.

**Proof.** Expand both powers at the successor index. At the benchmark the multiplier is one, and induction propagates the initial value. In the strict case multiply the positive previous activity by the positive excess $`2q-1`.
-/

theorem scale_step (a q : ℝ) (m : ℕ) :
    activity a q (m + 1) = 2*q * activity a q m := by
  simp only [activity, pow_succ]
  ring

theorem benchmark (a : ℝ) (m : ℕ) : activity a (1/2) m = a := by
  induction m with
  | zero => simp [activity]
  | succ m ih => rw [scale_step, ih]; ring

theorem rough_growth {a q : ℝ} (ha : 0 < a) (hq : 1/2 < q) (m : ℕ) :
    activity a q m < activity a q (m + 1) := by
  have hp : 0 < q := by linarith
  have hz : 0 < activity a q m :=
    mul_pos (pow_pos (by norm_num) _) (mul_pos ha (pow_pos hp _))
  rw [scale_step]
  exact lt_mul_of_one_lt_left hz (by linarith)

/-!
**Exercise.** At a single scale the ratio is reported as three quarters. If held fixed, how much does total activity grow in two refinements?

**Solution.** The multiplier is three halves at each step. The two-step factor is nine quarters. A single observation cannot establish the persistence of this ratio outside the observed range.
-/

theorem two_scales (a : ℝ) (m : ℕ) :
    activity a (3/4) (m+2) = 9/4 * activity a (3/4) m := by
  rw [scale_step, scale_step]
  ring

/-!
# 6. Prices with a model set

Let a finite scenario carry a discounted price increment $`S` and claim value $`F`. The model set consists of probability vectors satisfying the martingale moment $`\sum pS=0`. A static cash amount $`c` and predictable position $`d` superhedge the claim if $`F\le c+dS` in every scenario. Only a single trading interval is used here.

**Robust bound.** Every admissible model values a superhedged claim at most at the cash outlay. Multiply the pathwise inequality by the nonnegative masses. On summation the constant uses normalization, while the trading gain disappears by the moment restriction.
-/

theorem superhedge {Ω : Type} [Fintype Ω] (p S F : Ω → ℝ) (c d : ℝ)
    (hp : ∀ w, 0 ≤ p w) (norm : ∑ w, p w = 1) (fair : ∑ w, p w * S w = 0)
    (dom : ∀ w, F w ≤ c + d * S w) : ∑ w, p w * F w ≤ c := by
  calc
    _ ≤ ∑ w, p w * (c + d * S w) :=
      sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (dom w) (hp w)
    _ = (∑ w, p w) * c + d * ∑ w, p w * S w := by
      rw [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun w _ => by ring
    _ = c := by rw [norm, fair]; ring

/-!
## Ambiguity that survives calibration

**Exercise.** Price the squared return on the three-point grid $`-1,0,1` subject only to zero mean. Describe every admissible price and construct a witness for each.

**Solution.** Write the probabilities as $`u,v,w`. The payoff vector is $`(1,0,1)`, hence the price $`u+w` is between zero and one. To attain $`t` put $`t/2` on each tail and $`1-t` in the middle. The tails cancel in the mean while their sum determines the second moment. A model for conditional variance therefore carries information beyond a martingale restriction.
-/

theorem price_range (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (total : u + v + w = 1) :
    0 ≤ u + w ∧ u + w ≤ 1 := by constructor <;> linarith

theorem price_witness (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      -u + w = 0 ∧ u + w = t := by
  exact ⟨t/2, 1-t, t/2, by linarith, by linarith, by linarith,
    by ring, by ring, by ring⟩

/-!
# 7. Coupling two calibrated price laws

## More data can still leave the dynamics uncertain

The preceding three-point experiment fixes an initial level and allows the terminal law to vary. Reverse the emphasis. Suppose two laws of discounted prices are already specified, one for each of two observation dates. The question is which earlier state leads to which later state. An option paying only at the later date may be priced directly from its marginal law. A claim on the change between dates sees a different object.

Let $`I` and $`J` be finite state sets. At the earlier date the price in state $`i` is $`x_i`, with mass $`p_i`. At the later date the price in state $`j` is $`y_j`, with mass $`q_j`. Assume both marginals have unit mass for the probability interpretation. A matrix $`\pi` puts mass $`\pi_{ij}` on each two-date path. For a path claim $`F` its model value is

$$`V_\pi(F)=\sum_i\sum_j\pi_{ij}F_{ij}.`
-/

noncomputable def value {I J : Type*} [Fintype I] [Fintype J]
    (π F : I → J → ℝ) : ℝ := ∑ i, ∑ j, π i j * F i j

/-!
We require nonnegative entries, row sums $`p_i`, column sums $`q_j` and the row restrictions

$$`\sum_j \pi_{ij}(y_j-x_i)=0.`
-/

def calibrated {I J : Type*} [Fintype I] [Fintype J]
    (p x : I → ℝ) (q y : J → ℝ) (π : I → J → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, ∑ j, π i j = p i) ∧
  (∀ j, ∑ i, π i j = q j) ∧ (∀ i, ∑ j, π i j * (y j - x i) = 0)

/-!
For a positive-mass row the last condition says the conditional mean of the increment is zero. The mass-weighted version avoids conditioning on a row with zero probability. The formal definition records exactly these four restrictions. We discuss consequences for a feasible matrix and make no presumption that a matrix exists for arbitrary input marginals.

## Which claims have predetermined values?

For a payoff $`a_i` depending only on the earlier state, factor $`a_i` out of the inner sum. Its remaining coefficient is the row mass $`p_i`. The value is therefore $`\sum_i p_i a_i` for every coupling with the specified rows.
-/

theorem row_claim {I J : Type*} [Fintype I] [Fintype J]
    (p a : I → ℝ) (π : I → J → ℝ) (h : ∀ i, ∑ j, π i j = p i) :
    value π (fun i _ => a i) = ∑ i, p i * a i := by
  unfold value
  simp only [← sum_mul, h]

/-!
For a payoff $`b_j` depending only on the later state, first exchange the finite sums. Pull $`b_j` through the sum over earlier states. Now the column masses give $`\sum_j q_j b_j`. The two proofs show why learning more about the joint law can leave all single-date prices unchanged.
-/

theorem column_claim {I J : Type*} [Fintype I] [Fintype J]
    (q b : J → ℝ) (π : I → J → ℝ) (h : ∀ j, ∑ i, π i j = q j) :
    value π (fun _ j => b j) = ∑ j, q j * b j := by
  unfold value
  rw [sum_comm]
  simp only [← sum_mul, h]

/-!
## Solved problem on the timing of a trade

A trader sees $`i` and takes position $`d_i` for the next price move. Does the ability to vary the position by row allow a nonzero expected gain? The path gain is $`d_i(y_j-x_i)`. Its value equals the sum over rows of the position times that row's mass-weighted drift. To see this, commute the position with the path mass and pull it out of the sum over $`j`.
-/

theorem row_gain {I J : Type*} [Fintype I] [Fintype J]
    (x d : I → ℝ) (y : J → ℝ) (π : I → J → ℝ) :
    value π (fun i j => d i * (y j - x i)) =
      ∑ i, d i * ∑ j, π i j * (y j - x i) := by
  unfold value
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

/-!
Under calibration each row drift vanishes, so every term in the outer sum is zero. The argument hinges on the position being chosen before seeing $`j`. A coefficient depending on the future state would remain inside the inner sum and the drift restriction could no longer be invoked in this way.
-/

theorem fair_trading {I J : Type*} [Fintype I] [Fintype J]
    (p x d : I → ℝ) (q y : J → ℝ) (π : I → J → ℝ)
    (h : calibrated p x q y π) :
    value π (fun i j => d i * (y j - x i)) = 0 := by
  rw [row_gain]
  simp only [h.2.2.2, mul_zero, sum_const_zero]

/-!
# 8. Semi-static hedging and the cost of model error

## Combining marginal information with a trading strategy

Consider a portfolio paying $`a_i` at the first date and $`b_j` at the second. In discounted units, retain the first payment as cash. After observing $`i`, choose a position $`d_i` in the underlying. Its combined payoff on path $`(i,j)` is

$$`H_{ij}=a_i+b_j+d_i(y_j-x_i).`
-/

noncomputable def hedgeBook {I J : Type*}
    (x a d : I → ℝ) (y b : J → ℝ) (i : I) (j : J) : ℝ :=
  a i + b j + d i * (y j - x i)

/-!
Here we treat the two single-date payoffs as available at their marginal values. In a market with only a limited set of traded options, a proposed choice of $`a,b` requires a separate replication or quotation argument. This distinction matters when interpreting a mathematical price bound.

For every calibrated coupling, the portfolio value is the same number

$$`C=\sum_i p_i a_i+\sum_j q_j b_j.`

Expand the two-date sum into three terms. Apply the row and column formulas to the first two terms. The trading term vanishes by the martingale restriction. Neither of the two static terms depends on the choice of coupling.
-/

theorem hedge_cost {I J : Type*} [Fintype I] [Fintype J]
    (p x a d : I → ℝ) (q y b : J → ℝ) (π : I → J → ℝ)
    (h : calibrated p x q y π) :
    value π (hedgeBook x a d y b) = (∑ i, p i*a i) + ∑ j, q j*b j := by
  calc
    _ = value π (fun i _ => a i) + value π (fun _ j => b j) +
          value π (fun i j => d i * (y j - x i)) := by
      simp only [value, hedgeBook, mul_add, sum_add_distrib]
    _ = _ := by
      rw [row_claim p a π h.2.1, column_claim q b π h.2.2.1,
        fair_trading p x d q y π h, add_zero]

/-!
## A certificate that can be checked path by path

Let $`F` be a path-dependent claim. Subtract its value from the portfolio cost and use the preceding identity to put both terms under the same sum. This yields the exact gap formula

$$`C-V_\pi(F)=\sum_{i,j}\pi_{ij}(H_{ij}-F_{ij}).`
-/

theorem dual_gap {I J : Type*} [Fintype I] [Fintype J]
    (p x a d : I → ℝ) (q y b : J → ℝ) (π F : I → J → ℝ)
    (h : calibrated p x q y π) :
    (∑ i, p i*a i) + (∑ j, q j*b j) - value π F =
      value π (fun i j => hedgeBook x a d y b i j - F i j) := by
  rw [← hedge_cost p x a d q y b π h]
  simp only [value, mul_sub, sum_sub_distrib]

/-!
If the proposed hedge dominates the claim on every path, then each summand on the right is nonnegative because path masses are nonnegative. Thus $`C` bounds the model value from above simultaneously for every calibrated coupling. The argument does not require first solving an optimization problem over all couplings.
-/

theorem robust_price {I J : Type*} [Fintype I] [Fintype J]
    (p x a d : I → ℝ) (q y b : J → ℝ) (π F : I → J → ℝ)
    (h : calibrated p x q y π)
    (hu : ∀ i j, F i j ≤ hedgeBook x a d y b i j) :
    value π F ≤ (∑ i, p i*a i) + ∑ j, q j*b j := by
  rw [← sub_nonneg, dual_gap p x a d q y b π F h]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (h.1 i j) (sub_nonneg.mpr (hu i j))

/-!
A candidate maximizing model can certify sharpness. Require equality of $`F` and $`H` on every path to which the candidate gives nonzero mass. Each gap term vanishes either because the mass is zero or because the portfolios agree. Thus the candidate prices the claim at exactly $`C`. Combined with domination, this establishes optimality for both the hedge and the model.
-/

theorem contact_price {I J : Type*} [Fintype I] [Fintype J]
    (p x a d : I → ℝ) (q y b : J → ℝ) (π F : I → J → ℝ)
    (h : calibrated p x q y π)
    (hc : ∀ i j, π i j ≠ 0 → F i j = hedgeBook x a d y b i j) :
    value π F = (∑ i, p i*a i) + ∑ j, q j*b j := by
  symm
  rw [← sub_eq_zero, dual_gap p x a d q y b π F h]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases hij : π i j = 0
  · simp [hij]
  · simp [hc i j hij]

/-!
## Solved problem on calibration tolerances

A numerical routine reports small residuals instead of exact row martingale constraints. Let $`\rho_i=\sum_j\pi_{ij}(y_j-x_i)`. Suppose the absolute position size never exceeds $`D`. How large can the neglected trading contribution be?

The row decomposition gives the exact sum $`\sum_i d_i\rho_i`. Take its absolute value, apply the triangle inequality and use $`|d_i|\le D` in each term. The result is

$$`|V_\pi(d_i(y_j-x_i))|\le D\sum_i|\rho_i|.`
-/

theorem drift_bound {I J : Type*} [Fintype I] [Fintype J]
    (x d : I → ℝ) (y : J → ℝ) (π : I → J → ℝ) (D : ℝ)
    (hd : ∀ i, |d i| ≤ D) :
    |value π (fun i j => d i * (y j - x i))| ≤
      D * ∑ i, |∑ j, π i j * (y j - x i)| := by
  rw [row_gain, mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg _)

/-!
The marginal constraints play no role in this estimate. If the routine also violates those constraints, errors in the static claims must be budgeted separately. A small unscaled tolerance can be misleading for a large hedge. The bound explains which norm of the drift residuals multiplies a cap on the position.

# 9. A squared increment that the marginals determine

## From a path claim to a portfolio

It is tempting to conclude that knowing both price laws tells little about an increment claim. The square provides a striking exception. Work in discounted price units and consider the squared difference between the two levels. This is a simple quadratic payoff. A swap written on squared logarithmic returns has a different contract definition.

Expand the square, then add and subtract the first level's square in a way that isolates a trading gain.

$$`(y-x)^2=-x^2+y^2-2x(y-x).`
-/

theorem square_identity (x y : ℝ) :
    (y-x)^2 = -x^2 + y^2 + (-2*x)*(y-x) := by ring

/-!
The first two terms are single-date claims. The last uses a position of negative twice the observed first level. Since the identity holds on every path, the payoff is replicated for all couplings at once.

## The second-moment test

Use the portfolio formula with $`a_i=-x_i^2`, $`b_j=y_j^2` and $`d_i=-2x_i`. This gives

$$`V_\pi((y-x)^2)=\sum_j q_j y_j^2-\sum_i p_i x_i^2.`
-/

theorem variance_leg {I J : Type*} [Fintype I] [Fintype J]
    (p x : I → ℝ) (q y : J → ℝ) (π : I → J → ℝ)
    (h : calibrated p x q y π) :
    value π (fun i j => (y j - x i)^2) =
      (∑ j, q j*(y j)^2) - (∑ i, p i*(x i)^2) := by
  have he : (fun i j => (y j - x i)^2) =
      hedgeBook x (fun i => -(x i)^2) (fun i => -2*x i) y (fun j => (y j)^2) := by
    funext i j
    exact square_identity _ _
  rw [he, hedge_cost p _ _ _ q _ _ π h]
  simp only [mul_neg, sum_neg_distrib]
  ring

/-!
The left side is a weighted sum of nonnegative squares. For any calibrated matrix its entries are nonnegative, so the second moment of the later marginal must be at least the second moment of the earlier one. A violation rules out the entire model set. Passing this check alone supplies no candidate coupling.
-/

theorem moment_test {I J : Type*} [Fintype I] [Fintype J]
    (p x : I → ℝ) (q y : J → ℝ) (π : I → J → ℝ)
    (h : calibrated p x q y π) :
    (∑ i, p i*(x i)^2) ≤ ∑ j, q j*(y j)^2 := by
  rw [← sub_nonneg, ← variance_leg p x q y π h]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (h.1 i j) (sq_nonneg _)

/-!
## Solved problem on a sequence of observation dates

Let $`m_k` be the marginal second moment at date $`k`. A calibration assigns martingale transitions between neighboring dates. What is the sum of the model values of all consecutive squared price increments? The preceding formula makes the contribution of interval $`i` equal to $`m_{i+1}-m_i`. Summing from zero through $`n-1` produces $`m_n-m_0`.

The induction is explicit. With zero intervals the sum is empty and the endpoints coincide. Appending one interval adds $`m_{n+1}-m_n` to the old difference. The interior endpoint cancels, leaving the new difference.
-/

theorem multiple_steps (m : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (m (i+1) - m i)) = m n - m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-!
This argument identifies an average of a sum of squares. It gives no distributional information about that sum. In particular, thresholds and options on realized activity involve nonlinear payoffs that may respond to how increments are coupled across dates.

# 10. A sharp price interval with fixed marginals

## The smallest useful rectangular example

Let the earlier discounted levels be $`-1,1` with masses one half each. Let the later levels be $`-2,0,2` with masses $`3/8,1/4,3/8`. These can be interpreted as deviations from a reference level. Write the first row of the coupling as $`(a,b,c)` and the second as $`(d,e,f)`.

The first row increments are $`1` in the middle and $`3` at the right, with $`-1` at the left. The second row increments are $`-3,-1,1`. Thus the two drift equations are $`-a+b+3c=0` and $`-3d-e+f=0`. The predicate below also includes the six nonnegativity restrictions and the five marginal equations.
-/

def twoByThree (a b c d e f : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
  a+b+c = 1/2 ∧ d+e+f = 1/2 ∧
  a+d = 3/8 ∧ b+e = 1/4 ∧ c+f = 3/8 ∧
  -a+b+3*c = 0 ∧ -3*d-e+f = 0

/-!
Consider a digital claim paying one only on the upward move from $`-1` to $`2`. Its value is $`c`. Although both price marginals are already known, this is a question about the direction of the largest move.

## An upper hedge and the unused state

Subtract the first drift equation from the first row sum. This yields $`2a-2c=1/2`, so $`a-c=1/4`. The first column has mass $`3/8`. It follows that $`c+d=1/8`. The two nonnegative tail masses then force $`0\le c\le1/8`.
-/

theorem jump_hedge (a b c d e f : ℝ) (h : twoByThree a b c d e f) :
    c + d = 1/8 ∧ 0 ≤ c ∧ c ≤ 1/8 := by
  obtain ⟨ha, hb, hc, hd, he, hf, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  exact ⟨by linarith, hc, by linarith⟩

/-!
The identity has a hedging interpretation. Cover the upward digital by a claim paying on either move of magnitude three. Its additional payoff occurs only at the downward corner of mass $`d`. The gap from this cover is exactly the probability of that unused corner. To attain the upper price, seek a model giving it zero mass.

## Solved problem on attainment throughout the interval

Given any proposed price $`t` between zero and one eighth, choose the first row as

$$`(1/4+t,\quad 1/4-2t,\quad t)`

and the second row as

$$`(1/8-t,\quad 2t,\quad 3/8-t).`

The bounds on $`t` guarantee all entries are nonnegative. Within each row the terms involving $`t` sum to zero, and the constants sum to one half. Column addition cancels $`t` and returns the specified terminal masses. Substituting in the two drift equations cancels both the constant and the variable terms. This constructs every price in the interval, with $`d=0` at the upper endpoint.
-/

theorem jump_interval (t : ℝ) :
    (∃ a b d e f, twoByThree a b t d e f) ↔ 0 ≤ t ∧ t ≤ 1/8 := by
  constructor
  · rintro ⟨a, b, d, e, f, h⟩
    exact (jump_hedge _ _ _ _ _ _ h).2
  · rintro ⟨hl, hu⟩
    refine ⟨1/4+t, 1/4-2*t, 1/8-t, 2*t, 3/8-t, ?_⟩
    unfold twoByThree
    repeat' apply And.intro
    all_goals linarith

/-!
## The square sees none of this ambiguity

The squared move pays nine on the two far corners and one everywhere else. Its value equals the total mass plus eight times $`c+d`. The total is one and the far corners sum to one eighth, so the quadratic claim always costs two. The upward digital still ranges across its entire interval.
-/

theorem same_activity (a b c d e f : ℝ) (h : twoByThree a b c d e f) :
    a + b + 9*c + 9*d + e + f = 2 := by
  have hg := (jump_hedge _ _ _ _ _ _ h).1
  obtain ⟨_, _, _, _, _, _, h₁, h₂, _⟩ := h
  linarith

/-!
This is a caution for the interpretation of a calibrated memory model. Matching an average measure of activity can leave the direction of large moves unresolved. A useful next experiment would preserve these marginal and martingale constraints while adding a statistic linked to the history of the volatility driver. Which paths would then be excluded, and could a new upper hedge be certified by contact on those that remain?

## Research seminar

What would be required to transport an error bound on the driver to a nonlinear price? Identify which variables would need a common coupling and where an exponential transformation could amplify a rare error. For the analytical approximation problem see [Markovian approximations of stochastic Volterra equations with the fractional kernel](https://arxiv.org/abs/2108.05048). For a changing family of calibrated laws see [Stability of martingale optimal transport and weak optimal transport](https://arxiv.org/abs/1904.04171). Neither the finite isometry nor the one-step hedge establishes a continuous-time pricing theorem.
-/

end RoughModels
