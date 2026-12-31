import MathBooks.RationalApproximation

set_option warningAsError true

namespace DiophantineMethods

open RationalApproximation

/-!
# Diophantine Methods

**## 1. Linear forms and independent constraints**

A system of linear forms sends a vector to its measured coordinates.
When the coefficients and inputs are integers, each coordinate is an
integer. Small values of all forms can therefore contradict a nonzero
integer determinant. We begin with two forms in two variables, where
the determinant calculation can be seen directly.-/

/-- A linear form on a pair of integers. -/
def form (a b x y : ℤ) : ℤ := a*x + b*y

theorem eliminate_x (a b c d x y : ℤ) :
    a * form c d x y - c * form a b x y = (a*d-c*b)*y := by
  unfold form
  ring

theorem eliminate_y (a b c d x y : ℤ) :
    d * form a b x y - b * form c d x y = (a*d-c*b)*x := by
  unfold form
  ring

theorem independent_forms (a b c d x y : ℤ) (h : a*d-c*b ≠ 0)
    (h₁ : form a b x y = 0) (h₂ : form c d x y = 0) : x = 0 ∧ y = 0 := by
  have hx := eliminate_y a b c d x y
  have hy := eliminate_x a b c d x y
  rw [h₁, h₂] at hx hy
  simp only [mul_zero, sub_self] at hx hy
  exact ⟨(mul_eq_zero.mp hx.symm).resolve_left h,
    (mul_eq_zero.mp hy.symm).resolve_left h⟩

/-!
A nonzero determinant is enough for the homogeneous system to have
only the zero solution. If the determinant vanishes, a nonzero solution
may exist. For example, the forms x+y and 2x+2y vanish at (1,-1).

**## 2. Homogeneous equations**

A polynomial in two variables is homogeneous of degree n if rescaling
both variables by t rescales its value by t to the n. This observation
explains why rational approximation can be connected to integer
solutions of equations in two variables.-/

def binaryQuadratic (a b c x y : ℤ) : ℤ := a*x^2 + b*x*y + c*y^2

theorem quadratic_homogeneous (a b c x y t : ℤ) :
    binaryQuadratic a b c (t*x) (t*y) = t^2 * binaryQuadratic a b c x y := by
  unfold binaryQuadratic
  ring

theorem quadratic_specialize (a b c x : ℤ) :
    binaryQuadratic a b c x 1 = a*x^2 + b*x + c := by
  simp [binaryQuadratic]

theorem quadratic_swap (a b c x y : ℤ) :
    binaryQuadratic a b c x y = binaryQuadratic c b a y x := by
  unfold binaryQuadratic
  ring

/-!
The equation x² - 2y² = 1 has the solution (3,2). Scaling that pair
by 2 gives (6,4), which solves the equation with right side 4.
Scaling does not preserve the original right side.

**## 3. Bounds and finite searches**

An explicit bound on integer coordinates turns a search into a finite
problem. A bound on the number of solutions alone need not supply such
a coordinate bound. This distinction matters in the study of Thue and
S-unit equations.-/

theorem pell_example : binaryQuadratic 1 0 (-2) 3 2 = 1 := by
  norm_num [binaryQuadratic]

theorem pell_scaled : binaryQuadratic 1 0 (-2) 6 4 = 4 := by
  norm_num [binaryQuadratic]

theorem product_difference (x y : ℝ) (h : x + y = 1) :
    x*y = x*(1-x) := by rw [show y = 1-x by linarith]

theorem unit_equation_bound (x y : ℝ) (h : x+y=1) : x*y ≤ 1/4 := by
  nlinarith [sq_nonneg (x-y)]

/-!
The inequality uses (x-y)² ≥ 0. Equality occurs at x=y=1/2.
No integrality or unit assumption is used, so this is a real-variable
bound and cannot establish the S-unit theorem.

**## 4. Approximation events**

In metric approximation one studies which targets belong to infinitely
many intervals centered at rationals. For a fixed center, reducing the
radius produces a nested family. The following elementary implications
are useful when comparing approximation functions.-/

/-- Membership in an open interval of radius r about c. -/
def near (x c r : ℝ) : Prop := |x-c| < r

theorem near_mono (x c r s : ℝ) (h : near x c r) (hrs : r ≤ s) :
    near x c s := lt_of_lt_of_le h hrs

theorem near_iff (x c r : ℝ) : near x c r ↔ c-r < x ∧ x < c+r := by
  unfold near
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem infinitely_often_mono (P Q : ℕ → Prop) (h : ∀ n, P n → Q n)
    (hp : ∀ N, ∃ n ≥ N, P n) : ∀ N, ∃ n ≥ N, Q n := by
  intro N
  obtain ⟨n, hn, hpn⟩ := hp N
  exact ⟨n, hn, h n hpn⟩

/-!
The quantifier order in the last statement is important. For each
threshold N a witness beyond N is required. A single witness does not
establish infinitely many occurrences.

**### Exercises and solutions**

1. Eliminate x from x+2y and 3x+7y. The combination of the
   second form minus three times the first equals y.
2. Show that scaling a quadratic by -2 multiplies its value by 4.
   Apply quadratic\_homogeneous and evaluate the square.
3. Prove that a point in a smaller interval lies in a larger one.
   Apply near\_mono with the inequality between radii.-/

theorem exercise_eliminate (x y : ℤ) :
    form 3 7 x y - 3 * form 1 2 x y = y := by
  unfold form
  ring

theorem exercise_scale (a b c x y : ℤ) :
    binaryQuadratic a b c (-2*x) (-2*y) = 4 * binaryQuadratic a b c x y := by
  rw [quadratic_homogeneous]
  norm_num

/-!
**### Scope and references**

The proofs here establish elementary determinant, scaling and interval
facts. Roth's theorem, Schmidt's subspace theorem, general Thue and
S-unit finiteness, and the Duffin–Schaeffer theorem are not formalized
in this volume. Their statements require additional hypotheses and
substantial developments.

Subject selection draws on Duc-Tam Nguyen, *Math 3.0, Volume T8:
Diophantine Approximation*, version 0.1.93 (2026), CC BY-NC-SA 4.0.
The exposition and proofs here were newly written.-/
end DiophantineMethods

/-!
**## 5. Two forms and a determinant**

Consider L₁(x,y)=ax+by and L₂(x,y)=cx+dy. Multiplying the second
equation by a and subtracting c times the first gives
aL₂-cL₁=(ad-cb)y. Similarly dL₁-bL₂=(ad-cb)x.
If ad-cb is nonzero, both coordinates are determined by the two
values. In particular, if both values vanish, both coordinates vanish.
The Lean proofs eliminate\_x, eliminate\_y and
independent\_forms verify these statements over the integers.

If all coefficients and coordinates are integers, each form value
is an integer. A value of absolute magnitude less than one must be
zero. Thus if both forms have absolute value less than one, and their
determinant is nonzero, the only possible integer point is the origin.
This is a simple two-dimensional instance of the principle that
arithmetic discreteness restricts small values of linear forms.

**### Worked example**

Take L₁=x+2y and L₂=3x+7y. The determinant is 7-6=1.
Then L₂-3L₁=y and 7L₁-2L₂=x. At the point (2,-1),
the two values are 0 and -1. The identities recover y=-1 and x=2.

**### Problems with solutions**

1. For L₁=x+y and L₂=2x+2y, the determinant is zero.
   Every pair (t,-t) has both values zero.
2. For L₁=2x+y and L₂=x+y, the determinant is one.
   The inverse relations are x=L₁-L₂ and y=2L₂-L₁.
3. If the determinant is two, can both form values be one?
   This depends on the coefficients. For L₁=2x and L₂=y,
   L₁=1 is impossible for integer x.

**## 6. Homogeneous equations and normalization**

A binary quadratic Q(x,y)=ax²+bxy+cy² satisfies
Q(tx,ty)=t²Q(x,y). For y nonzero, division by y² yields
Q(x,y)/y²=a(x/y)²+b(x/y)+c. This transforms a relation
between integers into a relation about a rational point on a curve.

The equation Q(x,y)=m behaves differently from Q(x,y)=0 under
scaling. For nonzero m, scaling by t changes the right side to t²m.
For a homogeneous equation of degree n the multiplier becomes tⁿ.
This distinction explains why a primitive solution is often the
natural object of study for equations with zero right side.

**### Worked example**

For Q=x²-2y², the pair (3,2) has Q=1. Multiplying both coordinates
by 2 gives Q(6,4)=4. The quotient x/y stays 3/2, while the
integer value of Q changes. The proof quadratic\_homogeneous
checks the scaling identity for every choice of integer coefficients.

**### Problems with solutions**

1. Compute Q(7,5) for Q=x²-2y². The result is -1.
2. Show that swapping x and y swaps the leading and trailing
   coefficients. Expand both sides and use commutativity of products.
3. Find the value at (9,6). This is three times (3,2), so the
   value is 3²·1=9.

**## 7. Approximation events and infinite occurrence**

Fix a rational center c and a positive radius r. The condition
|x-c|<r is equivalent to c-r<x<c+r. Enlarging r can only add
points. If a family of events Pₙ is contained term by term in
Qₙ, every x in infinitely many Pₙ is also in infinitely many Qₙ.
The proof chooses a witness beyond each threshold and uses inclusion.
The declarations near\_iff, near\_mono and
infinitely\_often\_mono formalize these observations.

For a sequence of events Eₙ, the limsup is the set of points that
belong to infinitely many events. It can be written as the intersection
over N of the unions over n≥N of Eₙ. This form is useful because
each union can be estimated by a sum of measures.

For example, if the sum of the measures is finite, the measure of
the tail union tends to zero. The limsup is contained in every tail
union, so it has measure zero. This argument gives the convergence
direction of the first Borel–Cantelli lemma. The divergent case
needs additional information and is central to metric approximation.

**### Problems with solutions**

1. Show that |x-2|<1/2 describes (3/2,5/2). Apply the two
   inequalities in the definition of absolute value.
2. Does infinitely many occurrences of Q imply infinitely many
   occurrences of P when P is contained in Q? No. Let P always be
   false and Q always true.
3. Why does divergence of a sum of measures alone not prove
   full measure of the limsup? All events can equal the same
   interval of length one half. Their sum diverges, while the
   limsup remains that interval.

**## 8. The boundary of this development**

Roth's theorem controls exceptionally good rational approximations
to an algebraic irrational. Schmidt's subspace theorem gives a
higher-dimensional conclusion about solutions to inequalities for
linear forms. Thue and S-unit finiteness results use related arithmetic
ideas. The Duffin–Schaeffer theorem characterizes almost-everywhere
rational approximation through a divergent sum involving reduced
fractions.

The preceding elementary identities explain some notation used in
these results. They do not prove these deep theorems. In particular,
a two-by-two determinant identity does not supply the quantitative
estimates or hypotheses of the subspace theorem.
-/
