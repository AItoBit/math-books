import Std

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# History of Modern Mathematics

## How to read a proof from the past

A zero in the denominator of a seventeenth-century argument and a zero in a modern identity can look exactly alike. One may stand for a quantity about to disappear and the other for a value already substituted. The difference is the subject of the second laboratory. Begin with the author's question and follow it through a small calculation. Only then compare the calculation with the formal statement.

This companion contains thirty-three solved laboratories. The sourcebook pairs each with the historical reading named at its beginning. Cajori follows people and problems, Smith organizes subjects, Poincaré examines mathematical invention and Hilbert sets questions for the coming century. The mathematics here tests specific modern reconstructions. Establishing priority and dating a discovery require historical evidence.

An integer may be positive, negative or zero. A natural number starts at zero. The symbol ↔ asks for both implications. Lean's word theorem introduces a proposition with its proof. The word by starts a sequence of proof steps. The tactic intro takes an assumption, rw replaces equals by equals and rfl checks whether both sides reduce to the same expression. The procedures grind and omega construct proof terms for the kernel to check.
-/

namespace History

/-!
## 1. A line hidden in two circles

Florian Cajori · Descartes to Newton

Cajori moves between a geometric condition and an equation. Follow the direction of that move. When does he explain how to get back from the algebra to every point of the original locus?

**Problem.** Find all integer points equidistant from (-2,0) and (2,0). Can a squared-distance equation accidentally enlarge this locus?

**Solution.** Both distances are nonnegative, so squaring preserves and reflects equality. The two squared distances have the same quadratic part. Subtracting leaves 8x=0, hence x=0. Conversely the two squares agree for every y on this line. The theorem records both directions after the conversion to squared distances.
-/

theorem locus (x y : Int) :
    (x - 2)^2 + y^2 = (x + 2)^2 + y^2 ↔ x = 0 := by
  constructor <;> intro h <;> grind

/-!
**What follows.** Using only the implication toward x=0 would also be consistent with an empty locus. The reverse implication certifies that every point on the proposed line works.
-/

/-!
## 2. An increment survives cancellation

Florian Cajori · Newton to Euler

Find the place where the text divides by a symbol printed as zero. Separate the exact polynomial identity from the claim about what happens as the increment vanishes.

**Problem.** Expand the change in x³ under translation by h. Keep the remainder and show exactly where division would enter a calculus argument.

**Solution.** Distributivity produces three terms containing one h, three containing two, and one containing three. The constant term cancels. Factoring one copy of h proves the statement even at h=0. Over the reals the quotient for h≠0 is 3x²+3xh+h². Its limit at zero is 3x² by continuity.
-/

theorem increment (x h : Int) :
    (x+h)^3 - x^3 = h * (3*x^2 + 3*x*h + h^2) := by
  grind

/-!
**What follows.** The Lean proof treats the polynomial identity over the integers. The limit uses a topology and an additional argument. Replacing h by zero before cancellation loses the coefficient we seek.
-/

/-!
## 3. Summing before taking a limit

Florian Cajori · Euler, Lagrange, and Laplace

Watch the switches between calculation with finitely many terms and claims about infinite expansions. Find a passage where an extra justification would be needed to take a limit.

**Problem.** If Tₙ=1+⋯+n, prove 2Tₙ=n(n+1) without dividing by two.

**Solution.** Start with T₀=0. Adding the next term to each of two copies contributes 2(n+1). Thus the induction hypothesis transforms the new total into n(n+1)+2(n+1)=(n+1)(n+2). The recursive definition tells Lean exactly which sum to unfold.
-/

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem twiceTri (n : Nat) : 2 * tri n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, ih]
    grind

/-!
**What follows.** Pairing an increasing row with a decreasing row gives a second proof. All n columns have sum n+1. This explains the factor two geometrically and also handles the empty row.
-/

/-!
## 4. Two drawings of one point

Florian Cajori · The Origin of Modern Geometry

Descriptive geometry has an inverse problem. Ask which measurements survive a projection, then ask which of the surviving data can be matched across drawings.

**Problem.** A front view records (x,y) and a side view records (y,z). Can two different triples produce the same ordered pair of views?

**Solution.** Equality of the front pairs gives equality of the first two coordinates. The side pairs give the last two. Coordinatewise equality reconstructs the triples. The proof works even for three different coordinate types, since no metric information is involved.
-/

theorem twoViews {A B C : Type} (p q : A × B × C)
    (front : (p.1, p.2.1) = (q.1, q.2.1))
    (side : (p.2.1, p.2.2) = (q.2.1, q.2.2)) :
    p = q := by
  rcases p with ⟨a,b,c⟩; rcases q with ⟨d,e,f⟩
  simp_all

/-!
**What follows.** For existence, the copies of y must agree. The views (2,3) and (4,5) cannot come from any point. The theorem proves uniqueness given the points, leaving that compatibility question separate.
-/

/-!
## 5. A potential on a grid

Florian Cajori · Applied Mathematics

Look for the occurrence of the potential equation. What kind of measurement would be sufficient to test a proposed solution locally if all observations lay on an integer grid?

**Problem.** For f(x,y)=x²-y², show that the sum at the four axial neighbours equals four times the central value.

**Solution.** A symmetric pair in the horizontal direction contributes 2f(x,y)+2. The vertical pair contributes 2f(x,y)-2. Their offsets cancel. This is a discrete analogue of the cancellation of the two pure second derivatives.
-/

theorem saddle (x y : Int) :
    let f := fun a b : Int => a^2 - b^2
    f (x+1) y + f (x-1) y + f x (y+1) +
      f x (y-1) = 4 * f x y := by
  dsimp
  grind

/-!
**What follows.** Replace the minus sign with a plus sign. The offsets now add to four. A plot with circular symmetry can therefore fail the mean-value test, while a saddle passes.
-/

/-!
## 6. Dating a beginning

David Eugene Smith · Introduction

Smith deliberately chooses the boundaries of his subject. Read his opening definition twice, once as a reader of pure mathematics and once as a historian of instruments.

**Problem.** A catalogue includes events on or after its opening year. If a≤ e<b, what changes when the opening year moves from a to b?

**Solution.** Membership in the first list follows from the left inequality. Membership in the second would put b at or before e, contradicting the right inequality. The result formalizes the selection rule alone. It cannot choose the historically useful boundary.
-/

theorem twoStarts (event a b : Nat)
    (ha : a ≤ event) (hb : event < b) :
    a ≤ event ∧ ¬ b ≤ event := by
  omega

/-!
**What follows.** Try a=1600, e=1637 and b=1700, using the publication of Descartes's La Géométrie. A work can disappear from a catalogue even though the evidence about its date is unchanged.
-/

/-!
## 7. A residue obstruction

David Eugene Smith · Theory of Numbers

Smith arranges many results by author. Rearrange a paragraph by proof technique, beginning with the information that is lost when an integer is replaced by its remainder.

**Problem.** Determine the possible residues of natural-number squares modulo four.

**Solution.** Write n=2q+r where r is zero or one. Expansion gives n²=4(q²+qr)+r². The first term vanishes modulo four. Both answers occur, at zero and at one.
-/

theorem squaresModFour (n : Nat) :
    n^2 % 4 = 0 ∨ n^2 % 4 = 1 := by
  have h : n^2 = (n%2)^2 + 4*((n/2)^2 + n/2*(n%2)) := by
    have e : n = n%2 + 2*(n/2) := by omega
    conv => lhs; rw [e]
    grind
  rw [h, Nat.add_mul_mod_self_left]
  have h' : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h' with h0 | h1
  · left; rw [h0]
  · right; rw [h1]

/-!
**What follows.** In the code the equality from division is rewritten only on the left. A global rewrite would also replace the occurrences inside q and r, creating a harder expression for no mathematical gain.
-/

/-!
## 8. A rational candidate for a radical

David Eugene Smith · Irrational and Transcendent Numbers

Smith groups several constructions of the real numbers around 1872. Compare the question of constructing a number system with that of ruling out one representation inside a smaller system.

**Problem.** Show that m²=2n² is impossible if at least one of m,n is odd.

**Solution.** An odd m gives an odd square, impossible on the right. For odd n the right side is two modulo four, excluded by the previous laboratory. A positive rational representation of √2 in lowest terms would supply just such a pair.
-/

theorem noReducedRoot (m n : Nat)
    (reduced : m%2 = 1 ∨ n%2 = 1) :
    m^2 ≠ 2*n^2 := by
  intro he
  have hm := squaresModFour m
  have hn := squaresModFour n
  have odd (k : Nat) (hk : k%2 = 1) : k^2%2 = 1 := by
    rw [Nat.pow_two, Nat.mul_mod, hk]
  rcases reduced with h | h
  · have := odd m h
    omega
  · have := odd n h
    omega

/-!
**What follows.** The premise is weaker than coprimality. For example (3,9) satisfies the premise. Lean uses the obstruction for every pair in that larger class. The passage from an arbitrary rational to a reduced fraction is separate.
-/

/-!
## 9. Multiplication turns into length

David Eugene Smith · Complex Numbers

When Smith introduces modulus and direction, try to recover their algebraic content without choosing a branch for an angle. Which part survives over the integers?

**Problem.** Prove the product of two sums of two squares is again a sum of two squares. Supply the two new coordinates.

**Solution.** Take ac-bd and ad+bc, the real and imaginary parts of a product. The cross terms in their squares are opposite. The four remaining terms group into the claimed product. Squared length avoids any need for square roots in the code.
-/

theorem complexNorm (a b c d : Int) :
    (a*c-b*d)^2 + (a*d+b*c)^2 =
    (a^2+b^2)*(c^2+d^2) := by
  grind

/-!
**What follows.** With (a,b)=(1,2) and (c,d)=(2,3) the answer is (-4,7). Its squared length is 65=5·13. Changing the sign convention in just one coordinate would spoil the cancellation.
-/

/-!
## 10. The order of two turns

David Eugene Smith · Quaternions and Ausdehnungslehre

Read the discussion of abandoned algebraic laws with a specific question in mind. What operation could retain an inverse and an identity while failing to commute?

**Problem.** Let I rotate the first two coordinates by a quarter turn and J rotate the last two. Find a vector on which their two compositions differ.

**Solution.** At (1,0,0) the map J acts trivially, so applying I second yields (0,1,0). Applying I first gives that same intermediate vector, which J takes to (0,0,1). Equality of functions would imply equality on this input.
-/

def I (p : Int × Int × Int) :=
  (-p.2.1, p.1, p.2.2)
def J (p : Int × Int × Int) :=
  (p.1, -p.2.2, p.2.1)

theorem turnsDoNotCommute :
    (fun p => I (J p)) ≠ (fun p => J (I p)) := by
  intro h
  have h' := congrFun h (1,0,0)
  revert h'
  decide

/-!
**What follows.** This is an example in the rotation group. It illustrates the order issue behind quaternion multiplication without identifying rotations with individual quaternions.
-/

/-!
## 11. Coefficients forget the ordering

David Eugene Smith · Theory of Equations

At which point in Smith's account does the question change from locating roots to describing what can be known about them without solving the equation?

**Problem.** Show that the sum and product of two integers determine the coefficients of the monic quadratic they generate.

**Solution.** Multiplying (x-r)(x-s) gives x²-rx-sx+rs. Group the middle terms. Interchanging r and s fixes both coefficients. Substituting either value for x gives a zero directly from the factored form.
-/

theorem splitQuadratic (r s x : Int) :
    x^2 - (r+s)*x + r*s = (x-r)*(x-s) := by
  grind

/-!
**What follows.** With r=s the same identity produces a repeated root. A method that divides by r-s along the way would require a separate argument for that case.
-/

/-!
## 12. One inverse or two

David Eugene Smith · Substitutions and Groups

In a permutation calculation the order of composition matters. Write a letter beside each of Smith's operations indicating which input it acts on first.

**Problem.** Suppose g undoes f on the left and h undoes f on the right. Prove the two inverse candidates agree everywhere.

**Solution.** Fix x. The right inverse law lets us replace x in g(x) by f(h(x)). The left inverse law at h(x) then simplifies the result to h(x). Function extensionality assembles the pointwise equalities.
-/

theorem inverseUnique {A : Type} (f g h : A → A)
    (left : ∀ x, g (f x) = x)
    (right : ∀ x, f (h x) = x) : g = h := by
  funext x
  calc
    g x = g (f (h x)) := congrArg g (right x).symm
    _ = h x := left (h x)

/-!
**What follows.** No finiteness assumption is used. On natural numbers the successor has a left inverse given by truncated predecessor, yet it has no right inverse since zero is missing from its image.
-/

/-!
## 13. Area survives a row operation

David Eugene Smith · Determinants

Track the passage from a recipe for solving simultaneous equations to the treatment of the determinant as an object with its own transformation laws.

**Problem.** Add t times the second row of a two-by-two matrix to the first. Prove that the signed determinant stays fixed.

**Solution.** Expand (a+tc)d-(b+td)c. The two extra products are tcd and tdc with opposite signs. Commutativity cancels them. The proof also works when the determinant is zero.
-/

theorem shear (a b c d t : Int) :
    (a+t*c)*d - (b+t*d)*c = a*d - b*c := by
  grind

/-!
**What follows.** If both rows are changed simultaneously by adding the other original row, they become identical. That operation has determinant zero and cannot be justified by two successive applications of this lemma.
-/

/-!
## 14. An invariant under translation

David Eugene Smith · Quantics

The word quantic is an older term for a homogeneous polynomial. Dehomogenize a binary quadratic by setting its second variable to one and track a change of origin.

**Problem.** Show that the discriminant of ax²+bx+c survives the substitution x=u+t.

**Solution.** The three new coefficients in descending order are a, 2at+b and at²+bt+c. In the discriminant the terms in t² cancel, as do those in t. Only b²-4ac remains.
-/

theorem discriminant (a b c t : Int) :
    (2*a*t+b)^2 - 4*a*(a*t^2+b*t+c) =
      b^2 - 4*a*c := by
  grind

/-!
**What follows.** The identity is polynomial, so it remains valid at a=0. The usual interpretation in terms of two quadratic roots requires the leading coefficient to be nonzero.
-/

/-!
## 15. An index off by one

David Eugene Smith · Calculus

Check Smith's formula for the gamma integral at small positive integers. Historical texts reward numerical checks even when the surrounding discussion is entirely qualitative.

**Problem.** Define the positive integer values G(n+1)=n!. Show that G(n+2)=(n+1)G(n+1) and find a value where G(n) differs from n!.

**Solution.** Unfold the definitions. Both sides reduce to the same product, which is why reflexivity suffices. At n=3 the values are 2 and 6. Analytically, integration by parts lowers the exponent by one and gives the missing shift.
-/

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def gammaStep : Nat → Nat
  | 0 => 0
  | n+1 => fact n

theorem recurrence (n : Nat) :
    gammaStep (n+2) = (n+1)*gammaStep (n+1) := by
  rfl

theorem shifted : gammaStep 3 ≠ fact 3 := by decide

/-!
**What follows.** The zero entry is an arbitrary totalization for this discrete model. The integral diverges at zero. The Lean theorem concerns positive arguments throughout.
-/

/-!
## 16. One initial condition

David Eugene Smith · Differential Equations

A differential equation can prescribe change without prescribing position. Locate the extra information a historical solution uses to pick one member of a family.

**Problem.** Two integer sequences start together and have equal forward differences at every time. Show they coincide.

**Solution.** At zero use the shared initial condition. Suppose the values at n agree. Each next value is its current value plus its increment, so the next values agree. Induction gives equality at every time, then function extensionality gives equality of sequences.
-/

theorem discreteUniqueness (u v : Nat → Int)
    (init : u 0 = v 0)
    (law : ∀ n, u (n+1) - u n = v (n+1) - v n) :
    u = v := by
  funext n
  induction n with
  | zero => exact init
  | succ n ih =>
    have := law n
    omega

/-!
**What follows.** Dropping the initial value leaves the constant sequences zero and one as a counterexample. This argument uses a discrete clock. A continuous uniqueness theorem needs its own hypotheses.
-/

/-!
## 17. Keep the last term

David Eugene Smith · Infinite Series

Where Smith speaks of the scientific investigation of a series, ask which remainder had previously been discarded and under what assumptions it actually vanishes.

**Problem.** For the first n powers beginning with 1, prove the finite geometric identity even when the ratio is one.

**Solution.** The empty sum gives zero on both sides. Adding xⁿ changes the product by xⁿ-xⁿ⁺¹. The old remainder cancels exactly, exposing the next one. At x=1 the identity reduces to 0=0.
-/

def geo (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => geo x n + x^n

theorem remainder (x : Int) (n : Nat) :
    (1-x)*geo x n = 1-x^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo, Int.mul_add, ih, Int.pow_succ]
    grind

/-!
**What follows.** Division by 1-x would lose that case. For a real ratio with absolute value less than one a separate limit argument removes xⁿ. Lean checks the finite identity over the integers.
-/

/-!
## 18. Factoring through an absolute value

David Eugene Smith · Theory of Functions

Many classifications of functions begin by finding inputs that the function cannot distinguish. Try this first with the two signs of an integer.

**Problem.** If f has the same value at x and -x, prove that it can be evaluated as a function of the natural number |x|.

**Solution.** For a natural k, let g(k) be f evaluated at its nonnegative integer representative. Nonnegative inputs need no argument. A negative integer has the form -(k+1), and evenness replaces it by k+1. This defines a single function on all the sign classes.
-/

theorem evenFactors (f : Int → Int)
    (even : ∀ x, f (-x) = f x) :
    ∃ g : Nat → Int, ∀ x, f x = g x.natAbs := by
  refine ⟨fun k => f k, ?_⟩
  intro x
  cases x with
  | ofNat n => rfl
  | negSucc n => exact even (Int.ofNat (n+1))

/-!
**What follows.** Conversely |x|=|-x| makes every such composite even. The construction is a small example of descending a function to a quotient.
-/

/-!
## 19. A least-squares identity

David Eugene Smith · Probabilities and Least Squares

Smith moves from games of chance to errors of observation. Find where a probabilistic explanation is being offered for a rule that can also be derived by algebra.

**Problem.** Two observations are a and b. Split twice the sum of squared residuals at a proposed fit t into a fixed term and a square that depends on t.

**Solution.** Expansion gives (a-b)²+(2t-a-b)². For real inputs the second square is smallest precisely at the mean. For integer inputs and odd a+b, the closest attainable values of 2t-a-b are -1 and 1, so the two nearest integers tie.
-/

theorem fitTwo (a b t : Int) :
    2*((a-t)^2+(b-t)^2) =
      (a-b)^2 + (2*t-a-b)^2 := by
  grind

/-!
**What follows.** With observations 2 and 5, the fits 3 and 4 each cost five. The Lean identity is exact. Choosing a domain is what changes the optimization conclusion.
-/

/-!
## 20. A line through a known point

David Eugene Smith · Analytic Geometry

Recover a parametrization by starting at a known point, drawing a variable line through it and looking for a second intersection. Account for the point the parameter misses.

**Problem.** Show that (1-t²,2t,1+t²) satisfies the Pythagorean equation for every integer t.

**Solution.** Expanding the first square produces -2t², which combines with 4t² to give 2t². The result is the square of 1+t². Dividing both coordinates by this positive number yields a rational point on the unit circle.
-/

theorem lineCircle (t : Int) :
    (1-t^2)^2 + (2*t)^2 = (1+t^2)^2 := by
  grind

/-!
**What follows.** The line y=t(x+1) recovers the formula. It misses (-1,0) as a second point for every finite slope. Integer slopes alone also miss rational points such as (3/5,4/5).
-/

/-!
## 21. Projective coordinates

David Eugene Smith · Modern Geometry

When a construction is described through lines, check whether its answer depends on the representative chosen for a point. Where does a zero coordinate cause trouble?

**Problem.** A proportionality test for (a,b) and (c,d) is ad=bc. Prove that rescaling the first pair preserves the test.

**Solution.** Associativity moves the scalar outside each product. Replace ad with bc and the two sides coincide. No division occurs, so the identity survives even when one coordinate vanishes.
-/

theorem projectiveScale (a b c d k : Int)
    (h : a*d = b*c) : (k*a)*d = (k*b)*c := by
  rw [Int.mul_assoc, Int.mul_assoc, h]

/-!
**What follows.** At k=0 the output pair is zero, which cannot represent a projective point. The implication still holds as algebra. For a genuine projective rescaling impose k≠0 and start with a nonzero pair.
-/

/-!
## 22. The midpoint in a square

David Eugene Smith · Elementary Geometry

Try to express a geometric equality twice, once by comparing triangles and once by writing vectors from the midpoint. Which terms encode the choice of origin?

**Problem.** Prove (a+b)²+(a-b)²=2(a²+b²) and explain its planar interpretation.

**Solution.** Expand the two squares. Their mixed terms have opposite signs. Apply the resulting identity separately to both coordinates of two planar vectors and add. The squared lengths of the two diagonals of a parallelogram sum to twice the sum of the squared lengths of adjacent sides.
-/

theorem median (a b : Int) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) := by
  grind

/-!
**What follows.** If a is the vector from a midpoint to a vertex and ± b are the half-base vectors, the same equation gives the median formula for a triangle.
-/

/-!
## 23. Parallel within a family

David Eugene Smith · Non-Euclidean Geometry

Before changing an axiom, name the objects over which it quantifies. Restricting the class of lines can make a difficult geometric statement look automatic.

**Problem.** Within the family y=x+b, show that two graphs on the integer grid have no common point precisely when their intercepts differ.

**Solution.** If the intercepts agree then the two values at zero agree. Conversely equality at any one input cancels the common summand x and forces the intercepts to agree. These arguments prove the two implications.
-/

theorem parallelLines (b c : Int) :
    (∀ x : Int, x+b ≠ x+c) ↔ b ≠ c := by
  constructor
  · intro h e
    exact h 0 (by rw [e])
  · intro h x he
    exact h (Int.add_left_cancel he)

/-!
**What follows.** Compare y=0 with y=2x+1. On the integer grid they are disjoint despite different slopes. The result for one family cannot establish a parallel postulate for the whole grid.
-/

/-!
## 24. A theorem in translation

David Eugene Smith · General Tendencies

Smith closes by discussing publications, travel and collected works. A modern analogue is the transfer of a proof between two mathematical representations.

**Problem.** Let an encoding f have a decoder g with g(f(a))=a. If every decoded value has property P, prove that every original value has it.

**Solution.** Apply the universal assumption to the particular code f(a). This gives P(g(f(a))). Rewrite by the decoding law. There is no need for every possible code to be used.
-/

theorem translateProof {A B : Type}
    (f : A → B) (g : B → A) (undo : ∀ a, g (f a) = a)
    (P : A → Prop) (h : ∀ b, P (g b)) : ∀ a, P a := by
  intro a
  have step := h (f a)
  rwa [undo] at step

/-!
**What follows.** If an encoding erases signs by taking absolute values, a decoder returning the nonnegative representative cannot recover all original integers. The missing hypothesis is precisely the step where the formal proof would stop.
-/

/-!
## 25. How much does induction add?

Henri Poincaré · On the Nature of Mathematical Reasoning

Read Poincaré's worked addition proof beside the source below. Distinguish a step that merely expands a definition from one that invokes the theorem for an earlier input.

**Problem.** Reconstruct associativity of natural-number addition by induction on the last summand without quoting the library theorem.

**Solution.** At zero both terms reduce to a+b. In the successor step addition by a successor reduces to the successor of a sum. Applying the successor function to the induction hypothesis therefore produces exactly the required equality.
-/

theorem regroup (a b c : Nat) : (a+b)+c = a+(b+c) := by
  induction c with
  | zero => rfl
  | succ c ih => exact congrArg Nat.succ ih

/-!
**What follows.** The same script would be less direct for induction on the first variable. The asymmetry comes from the recursive definition of addition, even though the resulting mathematical law applies to all triples.
-/

/-!
## 26. Two shortest routes

Henri Poincaré · The Non-Euclidean Geometries

Separate Poincaré's discussion of shortest paths from his treatment of lines. Examine a geometry where the customary identification of the two needs care.

**Problem.** On the unit square grid, find two different intermediate lattice points for a shortest axial walk from (0,0) to (1,1).

**Solution.** Any such walk must change each coordinate by one, hence has length at least two. Both (1,0) and (0,1) lie in the square and have coordinate sum one. Each is one step from either endpoint. The code supplies both witnesses and checks those coordinate constraints.
-/

theorem taxicab : ∃ p q : Nat × Nat,
    p ≠ q ∧ p.1+p.2 = 1 ∧ q.1+q.2 = 1 ∧
    p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ q.1 ≤ 1 ∧ q.2 ≤ 1 := by
  exact ⟨(1,0), (0,1), by decide⟩

/-!
**What follows.** These walks share their endpoints. In the Euclidean plane the direct diagonal is shorter than either. The example changes the allowed motion and does not model hyperbolic geometry.
-/

/-!
## 27. The last observed case

Henri Poincaré · Intuition and Logic in Mathematics

Poincaré distinguishes the discovery of a pattern from its deductive control. Ask how long an incorrect conjecture could survive if observations were its only test.

**Problem.** Given any cutoff N, construct two functions on natural numbers that agree through N and disagree immediately afterward.

**Solution.** Take the zero function and a switch that returns zero through N and one afterward. Every observation in the stated range agrees. Evaluating the switch at N+1 selects its other branch, so the two functions differ.
-/

theorem finiteEvidence (N : Nat) :
    ∃ f g : Nat → Nat, (∀ n, n ≤ N → f n = g n) ∧
      f (N+1) ≠ g (N+1) := by
  refine ⟨fun _ => 0, fun n => if n ≤ N then 0 else 1, ?_, ?_⟩
  · intro n hn; simp [hn]
  · simp

/-!
**What follows.** This argument exploits the absence of a restriction on the function class. Two polynomials of degree at most d over a field agreeing at d+1 distinct points coincide, by the root bound for their difference.
-/

/-!
## 28. A rule that survives iteration

Henri Poincaré · The Future of Mathematics

Poincaré predicts links between fields. A precise way to recognize one is to check whether translating a step of a process agrees with stepping after translation.

**Problem.** Suppose f(s(x))=t(f(x)) for every x. What happens to two successive applications of s?

**Solution.** Apply the given equation first at s(x), then at x inside the outer application of t. The result is t(t(f(x))). The proof uses a preservation law twice and assumes nothing about inverses.
-/

theorem naturality {A B : Type} (f : A → B) (s : A → A)
    (t : B → B) (h : ∀ x, f (s x) = t (f x)) (x : A) :
    f (s (s x)) = t (t (f x)) := by
  rw [h, h]

/-!
**What follows.** For example, take s(x)=x+1, f(x)=2x and t(y)=y+2 on integers. Two steps in the original process become a displacement of four after translation.
-/

/-!
## 29. Testing a guessed factor

Henri Poincaré · Mathematical Creation

Poincaré describes an idea emerging unexpectedly and then being checked deliberately. Try to guess the factors below before expanding anything.

**Problem.** Factor (a+b+c)³-a³-b³-c³. How could the symmetry guide the guess?

**Solution.** Setting b=-a annihilates the expression. Symmetry suggests all three pairwise sums as factors. Their product already has degree three. Evaluation at (1,1,1) gives 24 on the left and 8 for the product, suggesting the coefficient three. Expansion verifies the identity.
-/

theorem checkCandidate (a b c : Int) :
    (a+b+c)^3 - a^3 - b^3 - c^3 =
      3*(a+b)*(b+c)*(c+a) := by
  grind

/-!
**What follows.** The evaluation determines the coefficient only once the factorization shape has been justified. Lean checks the final identity directly, independently of the heuristic that produced it.
-/

/-!
## 30. The missing predicate

David Hilbert · Mathematical Problems, 1–6

Hilbert's first problem concerns the size of the continuum. Start with the more elementary question of whether a set can list all of its own subsets.

**Problem.** Given a family of predicates indexed by A, show that some predicate on A is absent from the family.

**Solution.** Assume all predicates occur. Form the predicate that rejects a just when row a accepts a. If that predicate is row i, then row i accepts i exactly when it does not. Either implication now leads to a contradiction.
-/

theorem diagonal {A : Type} (list : A → A → Prop) :
    ¬ (∀ p : A → Prop, ∃ i, list i = p) := by
  intro all
  obtain ⟨i, hi⟩ := all (fun a => ¬ list a a)
  have e : list i i ↔ ¬ list i i := iff_of_eq (congrFun hi i)
  have no : ¬ list i i := fun h => e.mp h h
  exact no (e.mpr no)

/-!
**What follows.** This is Cantor's diagonal obstruction. It rules out a surjection to the power set. It leaves unanswered the existence of intermediate cardinalities, the distinction crucial to reading Hilbert.
-/

/-!
## 31. One instance and a uniform method

David Hilbert · Number theory, 7–12

In problem 10 underline the words asking for a method for arbitrary input. Which parts of a proof for one equation would have to become uniform?

**Problem.** Does 6a+10b=7 have an integer solution? State an obstruction that covers every candidate at once.

**Solution.** Both summands on the left are divisible by two. Their sum is even and seven is odd. This gives an immediate contradiction, implemented here by the integer arithmetic tactic. Testing a long list of pairs would leave infinitely many possibilities.
-/

theorem noWitness :
    ¬ ∃ a b : Int, 6*a + 10*b = 7 := by
  rintro ⟨a, b, h⟩
  omega

/-!
**What follows.** For 6a+10b=8 the same obstruction disappears and (3,-1) works. The argument addresses a linear example. Hilbert's question ranges over polynomials of unrestricted degree.
-/

/-!
## 32. A certificate made of squares

David Hilbert · Algebra and geometry, 13–18

Problem 17 asks for a representation of nonnegative expressions. First examine a case where polynomial squares themselves supply the certificate.

**Problem.** Prove that x²+2xy+2y² is nonnegative for all integers x,y, even when the cross term is negative.

**Solution.** Complete the square to obtain (x+y)²+y². For any integer, either the number or its negative is nonnegative. Multiplying that representative by itself gives the same square. Adding two nonnegative squares proves the claim.
-/

theorem positiveForm (x y : Int) :
    0 ≤ x^2 + 2*x*y + 2*y^2 := by
  have h : x^2 + 2*x*y + 2*y^2 = (x+y)^2 + y^2 := by grind
  rw [h]
  have sq (a : Int) : a^2 = a*a := by grind
  rw [sq, sq]
  have nn (z : Int) : 0 ≤ z*z := by
    by_cases hz : 0 ≤ z
    · exact Int.mul_nonneg hz hz
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  exact Int.add_nonneg (nn _) (nn _)

/-!
**What follows.** The only zero has both y=0 and x+y=0. The argument proves this concrete form is a sum of squares and makes no general assertion about representations of arbitrary polynomials.
-/

/-!
## 33. The interior answers to the boundary

David Hilbert · Analysis, 19–22

Read problem 20 for the relation between prescribed boundary data and interior behaviour. A four-point chain already separates uniqueness from existence.

**Problem.** Fix endpoints a,b and suppose each interior value u,v equals the average of its neighbours. What values can the interior take?

**Solution.** Writing the average equations without division gives 2u=a+v and 2v=u+b. Eliminate v to get 3u=2a+b and eliminate u to get 3v=a+2b. These equations force at most one solution.
-/

theorem boundary (a b u v : Int)
    (hu : 2*u = a+v) (hv : 2*v = u+b) :
    3*u = 2*a+b ∧ 3*v = a+2*b := by
  omega

/-!
**What follows.** For endpoints 0 and 1 the real solution is (1/3,2/3) and there is no integer solution. For 0 and 3 the integer pair (1,2) works. The code proves the necessary equations.
-/

end History
