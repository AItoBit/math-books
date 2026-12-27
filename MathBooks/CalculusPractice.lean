import Std

namespace MathBooks.CalculusPractice

/-!
# Calculus II practice

[Open the booklet](books/CalculusPractice.pdf#page=1) · [Study method](books/CalculusPractice.pdf#page=2) · [Contents](books/CalculusPractice.pdf#page=3)

Try each of the 73 problems on paper. Use the hint only after choosing the objects and their domains. The corresponding textbook item gives the English solution and its checked Lean declaration. Each chapter closes with a short additional calculation in Lean.
-/

/-!
## 1. Vector spaces and projection

[Booklet · p. 4](books/CalculusPractice.pdf#page=4) · [Textbook](MathBooks/Calculus/?chapter=1)
-/

/-!
Exercise 1.02. Matching two function values

On a common domain $`D` with distinguished points $`0,1`, do the real functions satisfying $`f(0)=f(1)` form a vector space under pointwise operations?

Hint. The witness is an entire subspace. Its membership rule encodes the equality of the two evaluations.

[Worked solution and proof · p. 7](books/Calculus.pdf#page=7)
-/

/-!
Exercise 1.03. Odd functions

Show that the real functions on $`\mathbb R` satisfying $`f(-t)=-f(t)` for all $`t` constitute a real vector space.

Hint. Write the condition as an equality at a free variable $`t`. This lets you use the two hypotheses at the same input.

[Worked solution and proof · p. 8](books/Calculus.pdf#page=8)
-/

/-!
Exercise 1.08. A union of two planes

Is the set of real triples satisfying $`x=y` or $`x=z` a subspace of $`\mathbb R^3`?

Hint. A negative existence claim can be proved by assuming the proposed subspace exists and using only one of its closure laws.

[Worked solution and proof · p. 13](books/Calculus.pdf#page=13)
-/

/-!
Exercise 1.11. The parallelogram law

In a real or complex inner product space, show that $`\|x+y\|^2+\|x-y\|^2=2\|x\|^2+2\|y\|^2` for all $`x,y`.

Hint. The scalar field is a parameter. The resulting equality of squared norms is an equality of real numbers in either case.

[Worked solution and proof · p. 16](books/Calculus.pdf#page=16)
-/

/-!
### Workshop · A separate calculation

Exercise 1.02. Replace the distinguished points by any two elements of the domain.
Check zero first. For the closure test, write a general linear combination and compare
its values at the two points. This saves separate proofs for addition and scaling.
-/
theorem zeroMatches {D : Type} (p q : D) :
    (fun _ : D => (0 : Rat)) p = (fun _ : D => (0 : Rat)) q := rfl

theorem matchingCombination {D : Type} (p q : D) (f g : D → Rat)
    (hf : f p = f q) (hg : g p = g q) (a b : Rat) :
    a * f p + b * g p = a * f q + b * g q := by
  rw [hf, hg]

/-!
## 2. Linear maps and matrices

[Booklet · p. 5](books/CalculusPractice.pdf#page=5) · [Textbook](MathBooks/Calculus/?chapter=2)
-/

/-!
Exercise 2.05. Squaring the coordinates

Can the rule $`(x,y)\mapsto(x^2,y^2)` be a real linear transformation on the plane?

Hint. Two copies of the same input test the scalar factor $`2` through additivity alone.

[Worked solution and proof · p. 25](books/Calculus.pdf#page=25)
-/

/-!
Exercise 2.06. A fixed second coordinate

Is $`(x,y)\mapsto(x,1)` a linear map of the real plane?

Hint. A single coordinate of an equality between ordered pairs is enough to produce the contradiction.

[Worked solution and proof · p. 26](books/Calculus.pdf#page=26)
-/

/-!
Exercise 2.09. A coordinate disappears

Decide whether the real transformation $`(x,y,z)\mapsto(x,y,0)` is one-to-one.

Hint. Injectivity is a statement about pairs of inputs. One collision supplies a complete counterexample.

[Worked solution and proof · p. 29](books/Calculus.pdf#page=29)
-/

/-!
Exercise 2.10. Undoing cumulative sums

Determine injectivity, range and inverse for $`T(x,y,z)=(x,x+y,x+y+z)` on $`\mathbb R^3`.

Hint. The equivalence is a description of every fiber. For arbitrary output coordinates, the right side specifies each input uniquely.

[Worked solution and proof · p. 30](books/Calculus.pdf#page=30)
-/

/-!
Exercise 2.11. Iterating a map given on two vectors

Let $`T` be a real linear endomorphism with $`T(i)=i+j` and $`T(j)=2i-j`. Compute the images of $`3i-4j` under $`T` and $`T^2`.

Hint. When applying the operator twice, first expand the outer occurrence until its arguments are the two given vectors.

[Worked solution and proof · p. 31](books/Calculus.pdf#page=31)
-/

/-!
### Workshop · A separate calculation

Exercise 2.10. If the outputs are cumulative totals, recover each entry after the
first by subtracting adjacent totals. Inverting in the first order proves that no
information was lost. Inverting in the other order proves that every target occurs.
-/
abbrev Triple := Rat × Rat × Rat

def totals (p : Triple) : Triple :=
  let (x, y, z) := p
  (x, x + y, x + y + z)

def differences (q : Triple) : Triple :=
  let (a, b, c) := q
  (a, b - a, c - b)

theorem undoTotals (p : Triple) : differences (totals p) = p := by
  rcases p with ⟨x, y, z⟩
  simp [differences, totals]
  grind

theorem reachTotals (q : Triple) : totals (differences q) = q := by
  rcases q with ⟨a, b, c⟩
  simp [differences, totals]
  grind

/-!
## 3. Determinants and systems

[Booklet · p. 6](books/CalculusPractice.pdf#page=6) · [Textbook](MathBooks/Calculus/?chapter=3)
-/

/-!
Exercise 3.07. Does the determinant distribute over sums?

Test the proposed identity $`\det(A+B)=\det A+\det B` for square real matrices.

Hint. The counterexample uses a matrix identity of order two. Its determinant is one, whereas its trace is two.

[Worked solution and proof · p. 42](books/Calculus.pdf#page=42)
-/

/-!
Exercise 3.08. Squaring a sum

For any square matrices $`A,B` of the same size over a field, decide whether $`\det((A+B)^2)=(\det(A+B))^2`.

Hint. The power is outside a parenthesized matrix sum. Apply the product law before expanding any entries.

[Worked solution and proof · p. 43](books/Calculus.pdf#page=43)
-/

/-!
Exercise 3.09. A noncommuting pair

For square real matrices, must $`\det((A+B)^2)` equal $`\det(A^2+2AB+B^2)`?

Hint. Track the two orders of multiplication separately. The off-diagonal matrix units make the products occupy different diagonal entries.

[Worked solution and proof · p. 44](books/Calculus.pdf#page=44)
-/

/-!
Exercise 3.10. Omitting mixed terms

Can one always replace $`\det((A+B)^2)` by $`\det(A^2+B^2)` for square matrices?

Hint. The previous example isolated order. This example keeps the matrices equal and isolates the effect of deleting both mixed terms.

[Worked solution and proof · p. 45](books/Calculus.pdf#page=45)
-/

/-!
Exercise 3.11. Three diagonal blocks

Let $`A,B,C` be square matrices over a common field, possibly of different sizes. Find the determinant of the block diagonal matrix with these three blocks.

Hint. The nested block construction records the order of the three groups of indices, including their possibly different sizes.

[Worked solution and proof · p. 46](books/Calculus.pdf#page=46)
-/

/-!
### Workshop · A separate calculation

Exercise 3.07. Start with two copies of the identity matrix. Doubling a two by two
matrix doubles both rows. Its determinant therefore scales by four, whereas adding
the two original determinants gives only two.
-/
def determinant (a b c d : Int) := a * d - b * c

theorem determinantNotAdditive :
    determinant (1+1) (0+0) (0+0) (1+1) ≠
      determinant 1 0 0 1 + determinant 1 0 0 1 := by
  decide

/-!
## 4. Eigenvectors and similarity

[Booklet · p. 7](books/CalculusPractice.pdf#page=7) · [Textbook](MathBooks/Calculus/?chapter=4)
-/

/-!
Exercise 4.04. Rescaling the operator

If $`a` is an eigenvalue of $`T` over a field and $`c` is any scalar, prove that $`ca` is an eigenvalue of $`cT`.

Hint. Rescaling changes the operator and its eigenvalue but leaves the chosen vector available as a witness.

[Worked solution and proof · p. 55](books/Calculus.pdf#page=55)
-/

/-!
Exercise 4.05. A shared eigenvector

Suppose $`S,T` are endomorphisms over a field and $`v` is an eigenvector of both with respective eigenvalues $`a,b`. What does $`cS+dT` do to $`v`?

Hint. The same vector must satisfy both eigenvector equations. Two unrelated eigenvectors would give no such formula for their sum of images.

[Worked solution and proof · p. 56](books/Calculus.pdf#page=56)
-/

/-!
Exercise 4.07. Recovering a signed square root

Let $`T` be a real linear endomorphism. If $`a^2` is an eigenvalue of $`T^2`, prove that $`a` or $`-a` is an eigenvalue of $`T`.

Hint. The case split decides whether the newly constructed vector may serve as an eigenvector. The zero case already supplies the other possibility.

[Worked solution and proof · p. 58](books/Calculus.pdf#page=58)
-/

/-!
Exercise 4.12. Cyclic invariance of trace

Show that $`\operatorname{tr}(AB)=\operatorname{tr}(BA)` for square matrices of the same size over a field.

Hint. Scalar multiplication commutes inside the double sum. This allows cyclic exchange without assuming that matrices commute.

[Worked solution and proof · p. 63](books/Calculus.pdf#page=63)
-/

/-!
### Workshop · A separate calculation

Exercise 4.05. Look at a single coordinate of the proposed common eigenvector.
Each operator acts by its own scalar on that coordinate. The proof holds for every
index, so it also works for an arbitrary number of coordinates.
-/
theorem sharedDirection {ι : Type} (v s t : ι → Rat) (a b c d : Rat)
    (hs : ∀ i, s i = a * v i) (ht : ∀ i, t i = b * v i) :
    (fun i => c * s i + d * t i) = (fun i => (c * a + d * b) * v i) := by
  funext i
  rw [hs, ht]
  grind

/-!
## 5. Symmetry and quadratic forms

[Booklet · p. 8](books/CalculusPractice.pdf#page=8) · [Textbook](MathBooks/Calculus/?chapter=5)
-/

/-!
Exercise 5.02. A scalar multiple of the identity

Show that $`T(x)=cx` is symmetric for every real $`c` on a real inner product space. Symmetry means $`\langle Tx,y\rangle=\langle x,Ty\rangle` for all $`x,y`.

Hint. Symmetry is a statement about two arbitrary test vectors. Keeping both visible prevents confusing it with a norm identity.

[Worked solution and proof · p. 68](books/Calculus.pdf#page=68)
-/

/-!
Exercise 5.03. Real combinations of Hermitian maps

Take the case $`V=E`, so both Hermitian maps $`S,T` act on the whole complex inner product space. For real $`a,b` prove that $`aS+bT` is Hermitian. Here Hermitian means $`\langle Sx,y\rangle=\langle x,Sy\rangle` for every pair.

Hint. The coefficients are real even though the space is complex. The two conjugation checks express this restriction.

[Worked solution and proof · p. 69](books/Calculus.pdf#page=69)
-/

/-!
Exercise 5.04. Why the order matters

Take $`V=E` so the Hermitian endomorphisms $`S,T` on a complex inner product space can be composed. If $`ST=TS`, prove that $`ST` is Hermitian.

Hint. Check where the commutation assumption is consumed. It restores the original product order after taking the adjoint.

[Worked solution and proof · p. 70](books/Calculus.pdf#page=70)
-/

/-!
Exercise 5.11. Sharp bounds on a circle

On $`x^2+y^2=1` bound $`Q=3x^2+4xy+3y^2` between $`1` and $`5`. Characterize equality at both ends.

Hint. Each extremal value has its own equality condition. Compare those directions with the two coordinates in the preceding diagonalization.

[Worked solution and proof · p. 77](books/Calculus.pdf#page=77)
-/

/-!
Exercise 5.12. Real eigenvalues of an isometry

A real orthogonal matrix acts as a norm-preserving linear map. Show that any real eigenvalue $`a` of such a map is $`1` or $`-1`.

Hint. Cancel the norm of the eigenvector only after using its nonzero hypothesis. The conclusion concerns real eigenvalues.

[Worked solution and proof · p. 78](books/Calculus.pdf#page=78)
-/

/-!
### Workshop · A separate calculation

Exercise 5.04. Moving two maps across a pairing reverses their order. The
commutation hypothesis restores it in the last step. This argument uses only
equalities, so the pairing can take values in any type, including complex numbers.
-/
theorem symmetricProduct {V K : Type} (pair : V → V → K) (S T : V → V)
    (symS : ∀ x y, pair (S x) y = pair x (S y))
    (symT : ∀ x y, pair (T x) y = pair x (T y))
    (commute : ∀ x, T (S x) = S (T x)) (x y : V) :
    pair (S (T x)) y = pair x (S (T y)) := by
  rw [symS, symT, commute]

/-!
## 6. Linear differential equations

[Booklet · p. 9](books/CalculusPractice.pdf#page=9) · [Textbook](MathBooks/Calculus/?chapter=6)
-/

/-!
Exercise 6.05. Doubling twice

Use the model defined for every real time, with initial time zero. A quantity $`y` grows at a constant proportional rate, $`y'=ay`. Its value at time $`1` is twice its initial value. Find its value and net increase at time $`2`.

Hint. Using the model twice at equal time increments avoids solving for the growth constant.

[Worked solution and proof · p. 84](books/Calculus.pdf#page=84)
-/

/-!
Exercise 6.07. A forced initial value problem

Find the unique real solution on $`\mathbb R` of $`y'-3y=e^{2t}` with $`y(0)=0`.

Hint. The last quantified clause compares an arbitrary competitor with the candidate. It is the uniqueness part of the initial value problem.

[Worked solution and proof · p. 86](books/Calculus.pdf#page=86)
-/

/-!
Exercise 6.10. Independence of two modes

For distinct real $`r,s`, show that the Wronskian $`uv'-u'v` of $`u(t)=e^{rt}` and $`v(t)=e^{st}` never vanishes.

Hint. The Wronskian is a two-by-two determinant. Its factorization isolates the difference of the exponents.

[Worked solution and proof · p. 89](books/Calculus.pdf#page=89)
-/

/-!
Exercise 6.12. A Legendre polynomial of degree two

Verify that $`P(t)=(3t^2-1)/2` satisfies $`(1-t^2)P''-2tP'+6P=0` on $`\mathbb R` and $`P(1)=1`.

Hint. The equation is kept in polynomial form, so the verification also covers the two points where the leading coefficient vanishes.

[Worked solution and proof · p. 91](books/Calculus.pdf#page=91)
-/

/-!
### Workshop · A separate calculation

Exercise 6.12. Differentiate $`P(t)=(3t^2-1)/2` twice to obtain $`3t` and $`3`.
The substitution below tests the differential equation for every rational argument.
The value at one fixes the normalization, which the homogeneous equation alone
cannot determine.
-/
def legendreTwo (t : Rat) := (3 * t^2 - 1) / 2

theorem legendreSubstitution (t : Rat) :
    (1 - t^2) * 3 - 2 * t * (3 * t) + 6 * legendreTwo t = 0 ∧ legendreTwo 1 = 1 := by
  unfold legendreTwo
  grind

/-!
## 7. Linear systems and fixed points

[Booklet · p. 10](books/CalculusPractice.pdf#page=10) · [Textbook](MathBooks/Calculus/?chapter=7)
-/

/-!
Exercise 7.01. Changing a time parameter

Suppose $`P` takes values in a real normed vector space, for instance a space of real matrices. If $`g'(t)=a` and $`P'(g(t))=B`, prove that $`(P\circ g)'(t)=aB`.

Hint. A scalar derivative multiplies the derivative vector. The order of the two maps is reflected in the point where each derivative is required.

[Worked solution and proof · p. 93](books/Calculus.pdf#page=93)
-/

/-!
Exercise 7.02. A constant matrix curve

Suppose $`P` is a curve in a real normed vector space, including a finite matrix space. If $`P'=0` everywhere on $`(a,b)`, prove that $`P(x)=P(y)` for every $`x,y` in this interval.

Hint. The points lie strictly inside the given interval. The argument never calls for a derivative at either excluded endpoint.

[Worked solution and proof · p. 94](books/Calculus.pdf#page=94)
-/

/-!
Exercise 7.03. The entrywise sum norm

In this real case of the exercise, for finite real matrices define $`N(A)=\sum_i\sum_j|A_{ij}|`. Prove $`N(A+B)\le N(A)+N(B)` and $`N(cA)=|c|N(A)`.

Hint. The inner sum runs over a row. Pulling a constant out twice accounts for the two nested finite sums.

[Worked solution and proof · p. 95](books/Calculus.pdf#page=95)
-/

/-!
Exercise 7.08. Composition of square-zero flows

For a linear endomorphism $`A` of a real vector space with $`A^2=0`, let $`F_t(v)=v+tAv`. Prove $`F_t(F_s(v))=F_{s+t}(v)` for all real $`s,t`.

Hint. The two compositions introduce a mixed term with coefficient $`st`. The square-zero condition removes that term.

[Worked solution and proof · p. 100](books/Calculus.pdf#page=100)
-/

/-!
Exercise 7.09. An exponential input

Let $`A` be a linear endomorphism of a real normed space and $`B,C` fixed vectors. Show that $`Z(t)=e^{at}B` solves $`Z'=AZ+e^{at}C` everywhere exactly when $`aB-AB=C`.

Hint. Substituting time zero isolates the required algebraic condition. The other direction uses it at every time.

[Worked solution and proof · p. 101](books/Calculus.pdf#page=101)
-/

/-!
### Workshop · A separate calculation

Exercise 7.09. In one dimension let the linear map be multiplication by $`k`.
After differentiating the exponential ansatz, replace its common exponential
factor by $`e`. Only the reverse implication needs the fact that this factor
never vanishes.
-/
theorem exponentialInput (e a k b c : Rat) (positiveFactor : e ≠ 0) :
    a * e * b = k * (e * b) + e * c ↔ a * b - k * b = c := by
  constructor
  · intro h
    have product : e * (a * b - k * b - c) = 0 := by grind
    have := (Rat.mul_eq_zero.mp product).resolve_left positiveFactor
    grind
  · intro h
    rw [← h]
    grind

/-!
## 8. Differentiation in several variables

[Booklet · p. 11](books/CalculusPractice.pdf#page=11) · [Textbook](MathBooks/Calculus/?chapter=8)
-/

/-!
Exercise 8.01. Unions of open sets

Let $`(U_i)_{i\in I}` be any family of open subsets of a metric space. Prove that their union is open, including when $`I` is empty.

Hint. Membership in a union provides one index. That single witness suffices to find a neighborhood.

[Worked solution and proof · p. 106](books/Calculus.pdf#page=106)
-/

/-!
Exercise 8.02. Finite intersections

Let $`I` be finite and $`U_i` open subsets of a metric space for $`i\in I`. Prove that $`\bigcap_{i\in I}U_i` is open.

Hint. A minimum of finitely many positive radii stays positive. The formal theorem asks explicitly for a finite index type.

[Worked solution and proof · p. 107](books/Calculus.pdf#page=107)
-/

/-!
Exercise 8.03. A continuous quartic field

Determine where $`f(x,y)=x^4+y^4-4x^2y^2` is continuous in the real plane.

Hint. The proof builds a continuous function from coordinate projections and algebraic operations.

[Worked solution and proof · p. 108](books/Calculus.pdf#page=108)
-/

/-!
Exercise 8.05. The gradient of a quadratic field

Find the gradient of $`f(x,y,z)=x^2-y^2+2z^2` at every real point.

Hint. Each derivative is taken along a coordinate line. The unchanged variables appear as constants in that calculation.

[Worked solution and proof · p. 110](books/Calculus.pdf#page=110)
-/

/-!
Exercise 8.09. A curve of constant product

Let real functions $`x,y` satisfy $`x(s)y(s)=c` for all $`s` and have derivatives $`a,b` respectively at $`t`. Show that their velocity at $`t` obeys $`ay(t)+x(t)b=0`.

Hint. Uniqueness of the derivative compares two descriptions of the same product function.

[Worked solution and proof · p. 114](books/Calculus.pdf#page=114)
-/

/-!
### Workshop · A separate calculation

Exercise 8.05. For a displacement $`(h,k,l)`, expand the change of the quadratic
field. The coefficients of the terms linear in the displacement give the gradient
$`(2x,-2y,4z)`. Every remaining term contains two factors of the displacement.
-/
def fieldValue (x y z : Rat) := x^2 - y^2 + 2 * z^2

theorem fieldIncrement (x y z h k l : Rat) :
    fieldValue (x+h) (y+k) (z+l) - fieldValue x y z =
      (2*x*h - 2*y*k + 4*z*l) + fieldValue h k l := by
  unfold fieldValue
  grind

/-!
## 9. Waves, constraints and extrema

[Booklet · p. 12](books/CalculusPractice.pdf#page=12) · [Textbook](MathBooks/Calculus/?chapter=9)
-/

/-!
Exercise 9.03. A product as invariant

For $`u(x,y)=f(xy)` with $`f` differentiable on $`\mathbb R`, prove $`xu_x-yu_y=0`. Find such a solution with $`u(x,x)=x^4 e^{x^2}`.

Hint. There are two tasks. First verify the differential equation for arbitrary profiles, then supply a profile matching the diagonal data.

[Worked solution and proof · p. 121](books/Calculus.pdf#page=121)
-/

/-!
Exercise 9.08. An unconstrained minimum

Locate and classify all stationary points of $`f(x,y)=x^2+(y-1)^2`.

Hint. The coordinates of a stationary point come from the two first derivatives. The global bound comes from the original squares.

[Worked solution and proof · p. 126](books/Calculus.pdf#page=126)
-/

/-!
Exercise 9.09. A maximum without a lower bound

Determine the global extrema of $`xy` on the entire real line $`x+y=1`.

Hint. The proof of unboundedness needs a feasible point depending on the proposed lower bound.

[Worked solution and proof · p. 127](books/Calculus.pdf#page=127)
-/

/-!
Exercise 9.10. Distances on a tilted ellipse

Find the least and greatest distances from the origin to $`5x^2+6xy+5y^2=8`. Certify them using squared distances.

Hint. Use the squared distance to avoid differentiating a square root. Points of equality certify that the bounds are sharp.

[Worked solution and proof · p. 128](books/Calculus.pdf#page=128)
-/

/-!
### Workshop · A separate calculation

Exercise 9.09. On the line $`x+y=1`, completing the square gives an upper bound
of one quarter. The midpoint attains it. To see the opposite behavior, prescribe a
positive depth $`d` and take $`x=1+d`, $`y=-d`. Their product lies below $`-d`.
-/
theorem nonnegativeSquare (r : Rat) : 0 ≤ r^2 := by
  rcases (Rat.le_total : 0 ≤ r ∨ r ≤ 0) with h | h
  · have := Rat.mul_nonneg h h
    grind
  · have hn : 0 ≤ -r := by grind
    have := Rat.mul_nonneg hn hn
    grind

theorem productMaximum (x y : Rat) (line : x + y = 1) :
    4 * (x * y) ≤ 1 ∧ (4 * (x * y) = 1 ↔ x = y) := by
  have sq := nonnegativeSquare (x - y)
  have identity : 4 * (x * y) + (x - y)^2 = 1 := by
    calc
      _ = (x + y)^2 := by grind
      _ = 1 := by rw [line]; decide
  have only : (x - y)^2 = 0 → x = y := by grind
  grind

theorem productBelow (d : Rat) (hd : 0 < d) :
    ∃ x y : Rat, x + y = 1 ∧ x * y < -d := by
  refine ⟨1 + d, -d, ?_, ?_⟩
  · grind
  · have pos := Rat.mul_pos hd hd
    have identity : (1 + d) * (-d) = -d - d*d := by grind
    rw [identity]
    grind

/-!
## 10. Line integrals and potentials

[Booklet · p. 13](books/CalculusPractice.pdf#page=13) · [Textbook](MathBooks/Calculus/?chapter=10)
-/

/-!
Exercise 10.04. A segment in a conservative field

Calculate the work of $`F=(2xy,x^2+z,y)` along the segment from $`(1,0,2)` to $`(3,4,1)`.

Hint. The integrand is already the scalar product of force and velocity. Keep the negative last velocity component when expanding it.

[Worked solution and proof · p. 135](books/Calculus.pdf#page=135)
-/

/-!
Exercise 10.05. Work along a straight path

For $`F=(x,y,xz-y)`, calculate the work from $`(0,0,0)` to $`(1,2,4)` along the straight segment.

Hint. Each force component has a separate velocity multiplier. Dropping the third multiplier would change the integral.

[Worked solution and proof · p. 136](books/Calculus.pdf#page=136)
-/

/-!
Exercise 10.06. The same endpoints on a curved path

For $`F=(x,y,xz-y)` calculate the work along $`r(t)=(t^2,2t,4t^3)` for $`0\le t\le1`.

Hint. The endpoints match those of the preceding path. It is the work integrand along the interior that changes.

[Worked solution and proof · p. 137](books/Calculus.pdf#page=137)
-/

/-!
Exercise 10.11. A radial potential

Decide whether $`F(x,y)=(x,y)` is a gradient on $`\mathbb R^2`. Exhibit a potential if it is.

Hint. A potential is determined only up to an additive constant. The displayed choice is convenient for checking the two derivatives.

[Worked solution and proof · p. 142](books/Calculus.pdf#page=142)
-/

/-!
Exercise 10.12. A mixed polynomial potential

Determine whether the field $`(3x^2y,x^3)` on $`\mathbb R^2` is a gradient. Find a potential when possible.

Hint. After integrating in one coordinate, the constant of integration may still depend on the other coordinate.

[Worked solution and proof · p. 143](books/Calculus.pdf#page=143)
-/

/-!
### Workshop · A separate calculation

Exercise 10.04. Integrate the first component in $`x` to get $`x^2y` plus a
function of $`y,z`. The other components determine the missing term $`yz`.
The endpoint formula reduces the work to two evaluations and one subtraction.
-/
def potential (x y z : Rat) := x^2 * y + y * z

theorem segmentWork : potential 3 4 1 - potential 1 0 2 = 40 := by
  unfold potential
  grind

/-!
## 11. Multiple integrals and area

[Booklet · p. 14](books/CalculusPractice.pdf#page=14) · [Textbook](MathBooks/Calculus/?chapter=11)
-/

/-!
Exercise 11.02. Separation of variables

On $`[a,b]\times[c,d]` suppose $`f,g` are continuous real functions of one variable. Factor the repeated integral of $`f(x)g(y)` into two ordinary integrals.

Hint. For each fixed $`x`, the factor $`f(x)` is constant with respect to $`y`. The next step treats the entire inner integral as a scalar.

[Worked solution and proof · p. 146](books/Calculus.pdf#page=146)
-/

/-!
Exercise 11.04. A symmetric polynomial on the square

Evaluate the repeated integral of $`xy(x+y)` for $`0\le x,y\le1`.

Hint. Expand the polynomial into two products of powers. Exchanging the coordinates interchanges those products.

[Worked solution and proof · p. 148](books/Calculus.pdf#page=148)
-/

/-!
Exercise 11.05. A shifted sine

Over the square $`[0,\pi/2]^2`, calculate the integral of $`\sin(x+y)`.

Hint. The sum inside the sine does not separate as a product. Integrate with one argument fixed.

[Worked solution and proof · p. 149](books/Calculus.pdf#page=149)
-/

/-!
Exercise 11.07. A first moment of the triangle

Compute the first moment about the $`x` axis of the uniform triangle $`0\le y\le x\le1` with unit density.

Hint. For a moment about the horizontal axis, the distance factor is the vertical coordinate.

[Worked solution and proof · p. 151](books/Calculus.pdf#page=151)
-/

/-!
Exercise 11.12. A nested solid

Evaluate the volume of $`0\le z\le y\le x\le h` for $`h\ge0`.

Hint. Read the nesting from inside out. The innermost interval has length $`y`, and the next integral has upper limit $`x`.

[Worked solution and proof · p. 156](books/Calculus.pdf#page=156)
-/

/-!
### Workshop · A separate calculation

Exercise 11.04. Split the integrand into two products of one-variable functions.
On the unit interval the first and second moments of length are one half and
one third. Substitution gives two equal contributions of one sixth.
-/
theorem symmetricSplit (x y : Rat) : x * y * (x + y) = x^2 * y + x * y^2 := by
  grind

theorem symmetricMoment :
    (1/3 : Rat) * (1/2) + (1/2) * (1/3) = 1/3 := by grind

/-!
## 12. Surface area, flux and orientation

[Booklet · p. 15](books/CalculusPractice.pdf#page=15) · [Textbook](MathBooks/Calculus/?chapter=12)
-/

/-!
Exercise 12.03. A parabolic patch

For $`r(u,v)=(u+v,u-v,4v^2)` compute $`\|r_u\times r_v\|`.

Hint. The formal calculation begins with the two tangent vectors. Check that the factor $`8v` occurs only in the second one.

[Worked solution and proof · p. 160](books/Calculus.pdf#page=160)
-/

/-!
Exercise 12.04. A cylinder along the first axis

For $`r(u,v)=(u,a\sin v,a\cos v)`, find the Cartesian equation and the oriented vector $`r_u\times r_v`.

Hint. The sign of the third component of the second tangent vector controls the orientation of the resulting normal.

[Worked solution and proof · p. 161](books/Calculus.pdf#page=161)
-/

/-!
Exercise 12.08. Flux through a triangle by projection

Calculate the upward flux of $`F=(x,y,z)` through the triangle with intercepts $`1` on all three positive coordinate axes, using a graph over the $`xy` plane.

Hint. The upward graph normal already contains the area scaling. Multiplying by its length again would count that factor twice.

[Worked solution and proof · p. 165](books/Calculus.pdf#page=165)
-/

/-!
Exercise 12.09. The triangle in oblique parameters

Recompute the upward flux of $`F=(x,y,z)` through the positive coordinate intercept triangle using $`r=(u+v,u-v,1-2u)`.

Hint. Track the orientation before integrating over the triangular parameter region. Reversing the cross product corrects the sign.

[Worked solution and proof · p. 166](books/Calculus.pdf#page=166)
-/

/-!
Exercise 12.11. Curl of a rigid rotation

For constant $`A=(a,b,c)` and position $`r=(x,y,z)` prove $`\operatorname{curl}(A\times r)=2A`.

Hint. Each component subtracts two first derivatives. Read the signs in cyclic order.

[Worked solution and proof · p. 168](books/Calculus.pdf#page=168)
-/

/-!
### Workshop · A separate calculation

Exercise 12.03. The parameter derivatives are $`(1,1,0)` and $`(1,-1,8v)`.
Find the oriented normal first. Its squared length is $`4+128v^2`, so the area
factor is the positive square root of this expression. Interchanging the tangents
changes the sign of the normal and preserves this area.
-/
def cross (u v : Triple) : Triple :=
  let (a,b,c) := u
  let (x,y,z) := v
  (b*z - c*y, c*x - a*z, a*y - b*x)

def lengthSquared (u : Triple) : Rat :=
  let (x,y,z) := u
  x^2 + y^2 + z^2

theorem patchNormal (v : Rat) :
    cross (1,1,0) (1,-1,8*v) = (8*v, -8*v, -2) := by
  simp [cross]
  grind

theorem patchScale (v : Rat) :
    lengthSquared (cross (1,1,0) (1,-1,8*v)) = 4 + 128*v^2 := by
  rw [patchNormal]
  unfold lengthSquared
  grind

/-!
## 13. Events and probability

[Booklet · p. 16](books/CalculusPractice.pdf#page=16) · [Textbook](MathBooks/Calculus/?chapter=13)
-/

/-!
Exercise 13.01. Take the overlap out first

For events $`A,B\subseteq\Omega`, show that $`A\setminus B` and $`B` partition $`A\cup B` into disjoint pieces, and that $`A\cap B` and $`A\setminus B` do the same for $`A`. Empty pieces are allowed.

Hint. The disjointness and union properties are separate claims. Both are needed to invoke finite additivity.

[Worked solution and proof · p. 171](books/Calculus.pdf#page=171)
-/

/-!
Exercise 13.06. Bracket a union

Establish the entire chain $`P(A\cap B)\le P(A)\le P(A\cup B)\le P(A)+P(B)`.

Hint. The last inequality is the only one that uses inclusion and exclusion. The other two follow from set containment.

[Worked solution and proof · p. 176](books/Calculus.pdf#page=176)
-/

/-!
Exercise 13.07. Six probabilities from three

Write $`a=P(A)`, $`b=P(B)` and $`c=P(A\cap B)`. Determine the masses of $`A^c,B^c,A\cup B,A^c\cup B^c,A^c\cup B,A\cap B^c` in this order.

Hint. The local complement equation is proved once for an arbitrary event and reused for several different sets.

[Worked solution and proof · p. 177](books/Calculus.pdf#page=177)
-/

/-!
Exercise 13.09. The two orders of conditioning

For events with positive probabilities define $`P(A\mid B)=P(A\cap B)/P(B)`. Recover the joint probability from either conditional probability and its conditioning mass.

Hint. Each direction cancels a different denominator. This accounts for the two nonzero assumptions.

[Worked solution and proof · p. 179](books/Calculus.pdf#page=179)
-/

/-!
Exercise 13.12. A first success at a finite time

Let $`0<p\le1`. In independent trials with success probability $`p`, show that the masses $`p(1-p)^n`, indexed by the number $`n\ge0` of preceding failures, sum to one.

Hint. The formal conclusion states convergence to one. The index zero corresponds to success on the first attempt.

[Worked solution and proof · p. 182](books/Calculus.pdf#page=182)
-/

/-!
Exercise 13.14. Stopping on the third toss

For $`0\le p\le1`, find the minimum and maximum of $`(1-p)^2p+p^2(1-p)` and give points of attainment.

Hint. The lower bound uses the product form. The upper bound and equality at the midpoint use the completed square.

[Worked solution and proof · p. 184](books/Calculus.pdf#page=184)
-/

/-!
### Workshop · A separate calculation

Exercise 13.12. Stop after a finite number of trials. Split the first trial into
success and failure. On a failure, the remaining trials repeat the same problem.
The residual mass is exactly the chance of failing every time. The infinite case
then uses convergence of the geometric tail for positive success probability.
-/
def successBy (p : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => p + (1-p) * successBy p n

theorem remainingMass (p : Rat) (n : Nat) :
    successBy p n + (1-p)^n = 1 := by
  induction n with
  | zero => simp [successBy]; grind
  | succ n ih =>
    rw [successBy, Rat.pow_succ]
    have prev : successBy p n = 1 - (1-p)^n := by grind
    rw [prev]
    grind

/-!
## 14. Distributions and variability

[Booklet · p. 17](books/CalculusPractice.pdf#page=17) · [Textbook](MathBooks/Calculus/?chapter=14)
-/

/-!
Exercise 14.01. Which endpoint belongs to the interval?

Let $`X:\Omega\to\mathbb R` and let $`P` be a law from Chapter 13. For $`a<b` prove that $`a<X\le b` and $`X\le a` are disjoint, find their union, and compute the mass of the first event.

Hint. The event at the lower endpoint belongs to the lower piece. That convention determines the subtracted probability.

[Worked solution and proof · p. 186](books/Calculus.pdf#page=186)
-/

/-!
Exercise 14.06. A fair die

Find the expectation and variance of the score on one fair six-sided die. Use the definition of variance as a mean squared deviation.

Hint. The formal mean is a finite sum over six indices. Index zero labels the face with value one.

[Worked solution and proof · p. 191](books/Calculus.pdf#page=191)
-/

/-!
Exercise 14.08. A second formula for variance

Assume finite weights sum to one. Write $`m=E_p(X)` and $`V_p(X)=E_p((X-m)^2)`. Prove $`V_p(X)=E_p(X^2)-m^2`.

Hint. Total mass one is needed when averaging a constant. This is the normalization step in the expansion.

[Worked solution and proof · p. 193](books/Calculus.pdf#page=193)
-/

/-!
Exercise 14.09. Rescale the observations

Show $`E_p(cX)=cE_p(X)` and $`V_p(cX)=c^2 V_p(X)` for finite real data and any real $`c`, using the definitions of weighted mean and variance.

Hint. The first identity rescales the center. Only then can the common factor be pulled out of the squared deviations.

[Worked solution and proof · p. 194](books/Calculus.pdf#page=194)
-/

/-!
Exercise 14.12. Chebyshev for a countable law

Let nonnegative masses $`p_i` indexed by $`\mathbb N` sum to one. Suppose $`\sum_i p_i X_i=m` and $`\sum_i p_i(X_i-m)^2=v` converge. Prove $`\sum_{|X_i-m|>c}p_i\le v/c^2` for every $`c>0`.

Hint. The mean assumption identifies the variance interpretation. The pointwise estimate also works around an arbitrary center.

[Worked solution and proof · p. 197](books/Calculus.pdf#page=197)
-/

/-!
### Workshop · A separate calculation

Exercise 14.06. Pair opposite faces of a fair die. Each pair sums to seven, so
the mean is seven halves. For the variance, square the six distances from this
mean before averaging. Rational arithmetic preserves the exact denominator.
-/
def dieAverage (f : Rat → Rat) : Rat :=
  (f 1 + f 2 + f 3 + f 4 + f 5 + f 6) / 6

theorem fairDie :
    dieAverage id = 7/2 ∧ dieAverage (fun x => (x - 7/2)^2) = 35/12 := by
  dsimp [dieAverage]
  grind

/-!
## 15. Interpolation and quadrature

[Booklet · p. 18](books/CalculusPractice.pdf#page=18) · [Textbook](MathBooks/Calculus/?chapter=15)
-/

/-!
Exercise 15.03. Three samples force a quadratic

Find a polynomial of least degree with values $`0,2,7` at $`-1,0,2` respectively.

Hint. The existence calculation tests the candidate at all three nodes. Minimality is a separate contradiction for an arbitrary affine function.

[Worked solution and proof · p. 201](books/Calculus.pdf#page=201)
-/

/-!
Exercise 15.04. A quadratic hidden in four samples

Interpolate $`(1,1),(2,0),(3,0),(4,1)` at the lowest possible degree.

Hint. Three of the data already exclude every affine fit. All four must still be checked for the quadratic candidate.

[Worked solution and proof · p. 202](books/Calculus.pdf#page=202)
-/

/-!
Exercise 15.05. Invisible changes at all nodes

Given real nodes $`x_0,\ldots,x_n`, show that $`P(t)+B(t)\prod_{i=0}^n(t-x_i)` agrees with $`P` at every node. Here $`P` and $`B` may even be arbitrary real functions.

Hint. The finite product contains a zero factor at the sampled index. No bounds on the degrees are needed for that step.

[Worked solution and proof · p. 203](books/Calculus.pdf#page=203)
-/

/-!
Exercise 15.09. All differences of an exponential

Define $`\Delta_h f(x)=f(x+h)-f(x)`. For $`a>0`, show that the $`n`th iterate applied to $`f(x)=a^x` gives $`(a^h-1)^n a^x` for every nonnegative integer $`n`.

Hint. The induction must allow the input to change. Otherwise the induction hypothesis cannot be used at the shifted point.

[Worked solution and proof · p. 207](books/Calculus.pdf#page=207)
-/

/-!
Exercise 15.14. One degree beyond exactness

Apply Simpson's three-node formula to $`x^4` on $`[-1,1]`. Compute its signed error as estimate minus integral.

Hint. One failed polynomial suffices to rule out exactness through degree four. It does not contradict the preceding cubic result.

[Worked solution and proof · p. 212](books/Calculus.pdf#page=212)
-/

/-!
Exercise 15.15. A two-node rule with cubic exactness

Find $`0<r\le1` so that $`\int_{-1}^1 f(t)\,dt=f(-r)+f(r)` for every polynomial of degree at most three.

Hint. The node is chosen before the polynomial coefficients. This quantifier order is what makes the formula a quadrature rule.

[Worked solution and proof · p. 213](books/Calculus.pdf#page=213)
-/

/-!
### Workshop · A separate calculation

Exercise 15.04. The two middle nodes are roots, suggesting a polynomial with
factors $`x-2` and $`x-3`. The outside nodes both give the product two.
Halve the product and check the four values. An affine function with the two
prescribed roots would vanish everywhere, proving minimality.
-/
def interpolant (x : Rat) := (x - 2) * (x - 3) / 2

theorem fourSamples :
    interpolant 1 = 1 ∧ interpolant 2 = 0 ∧ interpolant 3 = 0 ∧ interpolant 4 = 1 := by
  unfold interpolant
  grind

theorem noAffineFit (a b : Rat) (left : 2*a + b = 0) (right : 3*a + b = 0) :
    a + b ≠ 1 := by
  grind

end MathBooks.CalculusPractice
