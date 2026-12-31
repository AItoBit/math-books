module

public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.DataAnalysis

noncomputable section

/-!
# Data Analysis · Models, Losses, and Validation

December 2026 · AItoBit Mathematics Series · Undergraduate

Data analysis begins with explicit representations of observations,
decisions about what counts as an error, and a way to evaluate a chosen
model. We develop exact finite and low-dimensional examples across
twelve topics. Every exercise has a written solution and a Lean proof.

Prerequisites are probability at the level of finite weighted averages,
matrices, and elementary optimization. Chapters 1–4 establish how
representations and losses determine fitted models. Chapters 5–9 cover
prediction, validation and clusters. Chapters 10–12 examine when data
compression and incomplete observation preserve mathematical information.
-/

/-!
## 1. Data matrices and centering

A row records an observation and a column records a variable. Centering
a column means subtracting its mean from each entry. With two observations
x and y, the mean is (x+y)/2. The centered deviations add to zero.
Translation by a constant before centering shifts the mean by that
same constant, leaving the deviations unchanged.
-/
theorem two_centered_sum (x y : ℝ) :
    (x-(x+y)/2)+(y-(x+y)/2)=0 := by ring

/-!
**Exercise 1A.** Center the shifted pair x+c and y+c. Solution.
Its mean is (x+y)/2+c, which cancels the shift in either component.
-/
theorem centering_translation (x y c : ℝ) :
    (x+c)-((x+c)+(y+c))/2=x-(x+y)/2 := by ring

/-!
**Exercise 1B.** Compute the sum of the squares of the centered pair.
Solution. The two deviations are ±(x−y)/2. Their squared sum is
(x−y)²/2.
-/
theorem two_centered_energy (x y : ℝ) :
    (x-(x+y)/2)^2+(y-(x+y)/2)^2=(x-y)^2/2 := by ring

/-!
## 2. Linear models and least squares

Least squares compares a predicted value to a recorded outcome by
squaring the residual. In a constant model with two observations,
the sample mean minimizes the total squared loss. The key identity
decomposes every trial loss into the loss at the mean and twice
a squared displacement from that mean.
-/
def squaredError (prediction observed : ℚ) : ℚ :=
  (prediction-observed)*(prediction-observed)

def loss (x y₁ y₂ : ℚ) : ℚ := squaredError x y₁ + squaredError x y₂

theorem centered_loss (x m y₁ y₂ : ℚ) (mean : 2*m=y₁+y₂) :
    loss x y₁ y₂=loss m y₁ y₂+2*squaredError x m := by
  unfold loss squaredError
  have last : y₂=2*m-y₁ := by linarith
  rw [last]
  ring

/-!
**Exercise 2A.** Prove uniqueness of the constant fit. Solution.
Equal losses make the squared displacement zero by the decomposition.
A square is zero only when its base is zero.
-/
theorem same_loss_iff_mean (x m y₁ y₂ : ℚ) (mean : 2*m=y₁+y₂) :
    loss x y₁ y₂=loss m y₁ y₂ ↔ x=m := by
  constructor
  · intro equal
    have d := centered_loss x m y₁ y₂ mean
    unfold squaredError at d
    have sq : (x-m)*(x-m)=0 := by linarith
    rcases mul_eq_zero.mp sq with h | h <;> exact sub_eq_zero.mp h
  · rintro rfl
    rfl

/-!
**Exercise 2B.** Write the loss for observations 2 and 8 in centered
form. Solution. The mean is 5, where the residuals are 3 and −3.
The resulting loss is 18 plus twice the squared distance from 5.
-/
theorem two_observations (x : ℚ) : loss x 2 8=18+2*squaredError x 5 := by
  rw [centered_loss x 5 2 8 (by norm_num)]
  norm_num [loss, squaredError]

/-!
## 3. Principal components and reconstruction

Principal component analysis searches for directions of greatest
variation. For diagonal covariance with axes of variance a and b,
the variance along a unit direction (x,y) is ax²+by². If a≥b,
it is at most a. The first coordinate direction attains this bound.
A projection's reconstruction error can also be found by subtracting
the retained energy from the total.
-/
theorem diagonal_pca_bound (a b x y : ℝ) (ordered : b≤a) (unit : x^2+y^2=1) :
    a*x^2+b*y^2≤a := by
  have bound := mul_le_mul_of_nonneg_right ordered (sq_nonneg y)
  nlinarith only [bound, congrArg (a * ·) unit]

/-!
**Exercise 3A.** Check the variance along the first coordinate direction.
Solution. Its squared weights are one and zero, so the resulting
variance is a.
-/
theorem diagonal_pca_attained (a b : ℝ) : a*1^2+b*0^2=a := by ring

/-!
**Exercise 3B.** Project (x,y) onto the first coordinate direction and
calculate the reconstruction loss. Solution. The first coordinate
is unchanged and the second is replaced by zero. The squared error is y².
-/
theorem coordinate_reconstruction (x y : ℝ) : (x-x)^2+(y-0)^2=y^2 := by ring

/-!
## 4. Ridge and lasso penalties

Two common penalties are a squared coefficient and its absolute value.
For a scalar ridge problem (x−y)²+λx², its positive quadratic coefficient
is 1+λ when λ≥0. Completing the square gives the fitted value
y/(1+λ). For an absolute-value penalty, a zero solution can be
certified when the residual slope at zero lies within the interval of
allowed subgradients.
-/
theorem ridge_square_gap (x y lambda : ℝ) (h : 1+lambda≠0) :
    (x-y)^2+lambda*x^2-(y^2-y^2/(1+lambda))=(1+lambda)*(x-y/(1+lambda))^2 := by
  field_simp
  ring

/-!
**Exercise 4A.** Check that a nonnegative ridge weight shrinks the
magnitude of the coefficient. Solution. The denominator is positive
and at least one, so multiplication by it cannot reduce a nonnegative
numerator.
-/
theorem ridge_shrinkage (y lambda : ℝ) (nonnegative : 0≤lambda) :
    |y/(1+lambda)|≤|y| := by
  have positive : 0<1+lambda := by linarith
  rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
  nlinarith only [mul_nonneg (abs_nonneg y) nonnegative]

/-!
**Exercise 4B.** Show that zero minimizes the scalar absolute-value
penalty example (x−y)²+λ|x| if 2|y|≤λ. Solution.
Expand the loss around zero. Bound 2xy by 2|x||y|, which is at
most λ|x|. The remaining difference is at least x².
-/
theorem lasso_zero_certificate (x y lambda : ℝ) (threshold : 2*|y|≤lambda) :
    y^2≤(x-y)^2+lambda*|x| := by
  have cross := le_abs_self (x*y)
  rw [abs_mul] at cross
  have pen := mul_le_mul_of_nonneg_left threshold (abs_nonneg x)
  nlinarith only [cross, pen, sq_nonneg x]

/-!
## 5. Classification and margins

A binary classifier with label y equal to +1 or −1 assigns a sign
using a real score s. The signed margin is y s. A positive margin
means the score has the correct sign. The hinge loss is the greater
of zero and 1 − y s. It is zero at margins of at least one and at
least one at nonpositive margins. These properties make it a useful
surrogate in margin-based learning.
-/
def hinge (margin : ℝ) : ℝ := max 0 (1-margin)

theorem hinge_controls_error (margin : ℝ) (misclassified : margin≤0) : 1≤hinge margin :=
  (show 1≤1-margin by linarith).trans (le_max_right _ _)

/-!
**Exercise 5A.** Show that the hinge loss vanishes when the margin
is at least one. Solution. Then 1−margin is nonpositive, and the maximum
with zero is zero.
-/
theorem hinge_zero (margin : ℝ) (separated : 1≤margin) : hinge margin=0 := by
  exact max_eq_left (sub_nonpos.mpr separated)

/-!
**Exercise 5B.** Take a margin of −2. Compute the hinge loss.
Solution. The second input of the maximum is 3, which exceeds zero.
-/
theorem hinge_negative_example : hinge (-2)=3 := by norm_num [hinge]

/-!
## 6. Model selection and validation aggregation

After a model is fitted, evaluation should use observations kept out of
that fit. Given disjoint batches and a fixed set of recorded losses,
the pooled mean weights each batch mean by its sample count. Averaging
batch means with equal weights is a different statistic unless the
sample counts are equal or the batch means happen to agree.
-/
def pooledMean (countA countB meanA meanB : ℚ) : ℚ :=
  (countA*meanA+countB*meanB)/(countA+countB)

theorem pooledMean_swap (a b x y : ℚ) : pooledMean a b x y=pooledMean b a y x := by
  unfold pooledMean
  rw [add_comm a b, add_comm (a*x) (b*y)]

/-!
**Exercise 6A.** One observation has loss two and three others
have mean loss zero. Compute the pooled loss. Solution. The total
loss is two and the total count is four, so the mean is 1/2.
-/
theorem unequal_batches : pooledMean 1 3 2 0=(1:ℚ)/2 := by norm_num [pooledMean]

/-!
**Exercise 6B.** For two equal nonzero batch sizes, derive the
unweighted mean formula. Solution. Factor the common size in the
numerator and denominator and cancel.
-/
theorem equal_batches (a x y : ℚ) (nonzero : a≠0) :
    pooledMean a a x y=(x+y)/2 := by
  unfold pooledMean
  have denom : a+a≠0 := by intro h; exact nonzero (by linarith)
  field_simp
  ring

/-!
## 7. Clustering by squared distance

A Lloyd iteration first assigns each point to a nearest center, then
replaces each center by the mean of its assigned points. Each part
has a nonincrease guarantee when the other coordinates of the problem
are held fixed. This does not imply a globally optimal clustering.
The estimates below isolate the reassignment and update certificates.
-/
theorem nearest_center_nonincrease (x center rival : ℝ)
    (nearest : (x-center)^2≤(x-rival)^2) :
    (x-center)^2+(x-rival)^2≤2*(x-rival)^2 := by linarith

/-!
**Exercise 7A.** Compute the dividing point between centers a < b on
the line. Solution. The difference of squared distances is
(b−a)(2x−a−b). Its sign is therefore the sign of 2x−a−b.
At the midpoint the two distances are equal.
-/
theorem distance_difference (a b x : ℝ) :
    (x-a)^2-(x-b)^2=(b-a)*(2*x-a-b) := by ring

/-!
**Exercise 7B.** Refit one cluster containing observations u and v.
Show that their mean cannot increase total squared error relative to
the old center r. Solution. Subtract the losses and expand around the
mean. The difference is 2(r−mean)², which is nonnegative.
-/
theorem two_member_cluster_update (u v r : ℝ) :
    (u-(u+v)/2)^2+(v-(u+v)/2)^2≤(u-r)^2+(v-r)^2 := by
  nlinarith [sq_nonneg (r-(u+v)/2)]

/-!
## 8. Mixtures and soft assignments

A mixture model describes a distribution using weighted components.
A responsibility w between zero and one assigns a fractional
contribution to one component. Updating a scalar component mean
then minimizes a weighted sum of squared residuals. The two-point
calculation is a prototype of a weighted mean update appearing in
expectation-maximization. It does not assert an observed likelihood
increase for arbitrary mixture models.
-/
theorem weighted_center_identity (u v x w : ℝ) :
    let m := w*u+(1-w)*v
    w*(x-u)^2+(1-w)*(x-v)^2 =
      w*(m-u)^2+(1-w)*(m-v)^2+(x-m)^2 := by
  dsimp
  ring

/-!
**Exercise 8A.** Prove optimality of the weighted mean in that
objective. Solution. Its loss is no larger than the loss at any x
because the difference in the identity is a square.
-/
theorem weighted_center_minimum (u v x w : ℝ) :
    let m := w*u+(1-w)*v
    w*(m-u)^2+(1-w)*(m-v)^2≤w*(x-u)^2+(1-w)*(x-v)^2 := by
  have identity := weighted_center_identity u v x w
  dsimp at identity ⊢
  linarith [sq_nonneg (x-(w*u+(1-w)*v))]

/-!
**Exercise 8B.** Check the two hard-assignment limits. Solution.
Weight one gives only u, and weight zero gives only v.
-/
theorem hard_assignment_limits (u v : ℝ) :
    1*u+(1-1)*v=u ∧ 0*u+(1-0)*v=v := by constructor <;> ring

/-!
## 9. Graph connectivity and Laplacian energy

A weighted graph can encode similarity between observations. For
one undirected edge with nonnegative weight w and an embedding
coordinate at each endpoint, the Laplacian's energy is w times the
squared difference of the endpoint values. Summed over the graph,
this rewards coordinates that vary little across heavy edges.
The two-vertex case shows the role of constants and edge weights.
-/
def edgeEnergy (w x y : ℝ) : ℝ := w*(x-y)^2

theorem edge_energy_nonneg (w x y : ℝ) (nonnegative : 0≤w) :
    0≤edgeEnergy w x y := mul_nonneg nonnegative (sq_nonneg _)

/-!
**Exercise 9A.** Check that equal endpoint coordinates have zero
energy. Solution. Their difference vanishes. The weight is immaterial.
-/
theorem constant_edge (w x : ℝ) : edgeEnergy w x x=0 := by simp [edgeEnergy]

/-!
**Exercise 9B.** Conversely, let the edge weight be nonzero.
Show that zero energy forces equal coordinates. Solution. Cancel
the weight, then use that a square can only vanish at zero.
-/
theorem positive_edge_detects_equality (w x y : ℝ) (positive : 0<w)
    (energy : edgeEnergy w x y=0) : x=y := by
  unfold edgeEnergy at energy
  have h := (mul_eq_zero.mp energy).resolve_left (ne_of_gt positive)
  rw [pow_two] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)

/-!
## 10. Compression and distance preservation

A projection discards information. For a known subspace it may preserve
the distances relevant to a problem. In two dimensions the map
(x,y) ↦ (x+y,x−y) preserves distances up to a single uniform factor.
It is an elementary model of a change of coordinates, distinct from
a dimension-reducing probabilistic guarantee. The next exercise shows
what can go wrong if one coordinate is simply dropped.
-/
theorem sum_difference_distance (x y u v : ℝ) :
    (x+y-(u+v))^2+(x-y-(u-v))^2=2*((x-u)^2+(y-v)^2) := by ring

/-!
**Exercise 10A.** Show that first-coordinate projection can collapse
two different points. Solution. The points (0,0) and (0,1) have
identical first coordinates and have squared distance one.
-/
theorem projected_points_collide :
    (0:ℝ)=0 ∧ ((0:ℝ)-0)^2+(0-1)^2=1 := by norm_num

/-!
**Exercise 10B.** On the horizontal axis, show that dropping the
second coordinate preserves distance exactly. Solution. The second
difference is zero, so both squared lengths use just the first coordinate.
-/
theorem horizontal_projection_exact (x u : ℝ) : (x-u)^2+(0-0)^2=(x-u)^2 := by ring

/-!
## 11. Kernel methods and feature maps

A feature map associates a vector with every data point. The kernel
between two points is their feature dot product. For the map
x ↦ (1,x), the kernel is 1+xy. The Gram quadratic form of any weighted
combination of two points is the squared length of the combined
feature vector, hence nonnegative. Kernel algorithms can access these
inner products without recovering a separate feature representation.
-/
def affineKernel (x y : ℝ) : ℝ := 1+x*y

theorem kernel_gram_identity (x y a b : ℝ) :
    a^2*affineKernel x x+2*a*b*affineKernel x y+b^2*affineKernel y y =
      (a+b)^2+(a*x+b*y)^2 := by
  unfold affineKernel
  ring

/-!
**Exercise 11A.** Prove that the two-point Gram quadratic form is
nonnegative. Solution. Replace it by the sum of two squares from the
feature identity.
-/
theorem kernel_gram_nonnegative (x y a b : ℝ) :
    0≤a^2*affineKernel x x+2*a*b*affineKernel x y+b^2*affineKernel y y := by
  rw [kernel_gram_identity]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-!
**Exercise 11B.** Show that the affine kernel is symmetric.
Solution. Swap the factors in xy.
-/
theorem kernel_symmetry (x y : ℝ) : affineKernel x y=affineKernel y x := by
  unfold affineKernel
  ring

/-!
## 12. Matrix completion and identifiability

A rank-one two-by-two matrix can be described as the product of a
column and a row. Its determinant vanishes. With nonzero upper-left
entry and three known entries, the determinant equation fixes the
fourth. If the pivot entry is zero, the equation may fail to determine
the missing value. This is a small example of the dependence of
identifiability on both the model constraint and the observed pattern.
-/
theorem rank_one_completion (a b c d : ℝ) (nonzero : a≠0) (rank_constraint : a*d=b*c) :
    d=b*c/a := by rw [eq_div_iff nonzero, mul_comm, rank_constraint]

/-!
**Exercise 12A.** Fill the lower-right entry given a = 2,
b = 3 and c = 4 under the determinant constraint. Solution.
The equation is 2d = 12, hence d = 6.
-/
theorem completion_example (d : ℝ) (rank_constraint : 2*d=3*4) : d=6 := by linarith

/-!
**Exercise 12B.** Show that zero observed entries do not determine
the fourth entry under the same rank bound. Solution. The equation
0d = 0·0 holds for every d, including zero and one.
-/
theorem zero_pivot_nonidentifiability :
    ∃ d e : ℝ, d≠e ∧ 0*d=0*0 ∧ 0*e=0*0 := by
  refine ⟨0, 1, ?_⟩
  norm_num

/-!
## References and further study

- Trevor Hastie, Robert Tibshirani, and Jerome Friedman, *The Elements
  of Statistical Learning*, second edition. See linear methods,
  model assessment, clustering, and regularization.
- Christopher M. Bishop, *Pattern Recognition and Machine Learning*.
  See kernel methods and mixture models.

The checked material treats exact models, not estimation guarantees
for arbitrary datasets. The general low-rank approximation theorem,
probabilistic dimension reduction, likelihood convergence, and
high-dimensional matrix completion are subjects for further chapters.
-/

end
end MathBooks.DataAnalysis
