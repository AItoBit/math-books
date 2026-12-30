import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace C32

/-!
# Semidefinite Programming and Sums of Squares

A cut of a triangle can separate two of its edges. How could an optimization procedure possibly report two and a quarter? Before dismissing the answer as rounding error, ask what the procedure certified. A relaxation can have an exact optimum that is impossible for the original problem. This book studies how to prove both values and how to design the next certificate.

## Two questions for an optimizer

Imagine receiving two files. One records a large feasible objective value. The other contains a symmetric matrix and a list of polynomial coefficients. The sender claims that the second file proves the first value cannot be improved. You are allowed to distrust the optimization software. What would it take to check the claim?

At a minimum, identify the variables and the domain. A signed vector, a matrix of pairwise correlations and a linear functional on polynomials are different objects. An upper bound for one need not be sharp for the others. Next ask what the file actually certifies. An identity of polynomials is useful only if it has the correct coefficients. An identity among function values on a finite set has to be checked on that set. A positive multiplier may be cancelled, but a vanishing multiplier can erase the very information that matters.

We follow one example from a cut through a matrix relaxation to a hierarchy of moment tests. Along the way we will also examine an escaping sequence of completions, an attained positive duality gap, a quartic with an interval of Gram matrices and a multiplier proof for a bivariate polynomial. In the final chapters a proposed distribution assigns negative weight to two worlds. Whether the certificate system can detect the negative weights depends on which squares it is permitted to inspect.

## Preparation

This is research volume C32. It assumes C17, Convex Analysis, C7, Combinatorial Optimization, and G7, Algebraic Varieties. A useful starting point is familiarity with convex cones, a cut of a finite graph and polynomial identities modulo equations. The proofs introduce the exact models at each change of domain. The reading guide points to broader real and asymptotic theories.

The notation PSD means positive semidefinite. In the first part a symmetric integer form is tested on all integer vectors. When a positive scale appears, a displayed integer may be the numerator of a rational quantity. Read an equality of scaled values by checking both scales. In the third part the type Rat means exact rational arithmetic. In the fourth part an equality of observables means agreement on every Boolean assignment. A square used in a level-d test has a root of degree at most d.

These choices are part of the theorem statements. In particular an obstruction using a specified monomial list rules out certificates on that list. A successful test on rational inputs has the quantifier over rational inputs. We do not import an unproved change of scalar field into a Lean conclusion. Software using floating-point arithmetic also needs a justified route from its output to the exact data checked here.

## Routes through the book

**Matrix geometry.** Chapters 1–15 show how to build and recognize positive forms. Follow what happens to a zero pivot, then to a positive pivot which has become very small after normalization. The first controls a whole row. The second can force hidden entries beyond any proposed storage budget.

**Primal and dual arguments.** Chapters 16–30 study the two files in the opening problem. Multiply out the gap before trying to prove equality. Inspect cases where the proposed optimal price is approached but never reached, and a case where both optima exist and differ. In the graph chapters keep the scale factors with the edge sum.

**Polynomial certificates.** Chapters 31–45 move between a list of monomials and a matrix. Check which coefficients get combined when two different pairs of monomials have the same product. The last examples impose constraints, including an equation whose multiplier is free to change sign.

**Moment and sum-of-squares hierarchies.** Chapters 46–65 use Boolean gates to build low-degree functions. Conditioning and substitution yield an exactness result depending on the support of a local reward. The triangle gives a test of the gap between two neighboring levels. A common substitution then transports the extremizing witness to a list of overlapping triangles.

## Proofs and experiments

Each numbered claim is followed by a proof or a solved exercise and the Lean declaration checking that result. Local definitions precede the statements that need them. Read the type of a theorem before its tactics. A universally quantified hypothesis is an input. An existential conclusion describes a witness which the proof must supply. When a hypothesis refers to an earlier predicate, inspect that predicate to see which tests are actually required.

The proof index links the numbered arguments to the source. The separate experiment in Chapter 66 uses integer and rational arithmetic. It is suitable for changing an instance and seeing which equality fails first. The formal arguments carry the general guarantees. The research questions in the reading guide are invitations to investigate, with no assertion that a new conjecture has been resolved.
-/

/-!
# 1. What would count as a certificate?

A solver sends a table of interaction coefficients and a claim about its energy. Give each variable a signed displacement. The table is supposed to give a nonnegative quadratic cost for every displacement, even when some variables move in opposite directions. A negative evaluation is easy to report. What could one send back to convince a skeptical reader that no such evaluation exists?

**Figure 1 · What the verifier reads.** A proposed table determines a quadratic test. A negative value at a single vector refutes a claim of positivity.

We begin with an exact arithmetic version of that question. All inputs and coefficients are integers of unrestricted size. A vector on an index type I is a function assigning an integer to each index. It can be a column with finitely many coordinates, though some of our arguments never require finiteness. To describe two displacements x and y at once, write Mix(a,b,x,y) for the vector with coordinate a x(i)+b y(i) at i.

## Two inputs to an energy calculation

A form A accepts a pair of vectors x,y and reports an integer A(x,y). Require symmetry under exchange of the two vectors and linearity in the first vector under every integer mixture. Its quadratic value Q(x) is A(x,x). We say that A is positive semidefinite, abbreviated PSD, when Q(x) is nonnegative for every integer vector x. This is the meaning of the term in these chapters. When discussing data in common denominator units we give the inequalities on the numerators. We will not need a theorem about approximation of arbitrary real coefficients.

In a matrix interpretation the two arguments allow us to ask about the interaction between different directions, while the diagonal evaluation asks about a single direction. The language below treats the interaction as the primitive operation. The two laws in the record are obligations for any proposed construction of a form. The abbreviation for vectors introduces no extra operations.
-/

abbrev ConeVec (I : Type) := I → Int

def coneMix {I : Type} (a b : Int) (x y : ConeVec I) :=
  fun i => a*x i + b*y i

structure ConeForm (I : Type) where
  pair : ConeVec I → ConeVec I → Int
  symm : ∀ x y, pair x y = pair y x
  lin : ∀ a b x y z,
    pair (coneMix a b x y) z = a*pair x z + b*pair y z

def coneQ {I : Type} (A : ConeForm I) (x : ConeVec I) :=
  A.pair x x

def ConePSD {I : Type} (A : ConeForm I) :=
  ∀ x, 0 ≤ coneQ A x

/-!

**Lemma 1.1 · Move a mixture to the other side.** For any integers a,b, the pairing of z with Mix(a,b,x,y) equals a times A(z,x) plus b times A(z,y).

**Proof.** Exchange the two arguments by symmetry. Apply first argument linearity. Exchange the arguments in the two resulting pairings to return z to the first position.
-/

theorem coneRight {I : Type} (A : ConeForm I)
    (a b : Int) (x y z : ConeVec I) :
    A.pair z (coneMix a b x y) =
      a*A.pair z x + b*A.pair z y := by
  rw [A.symm z, A.lin, A.symm x z, A.symm y z]

/-!

**Exercise 1.2 · The rest position.** Show that pairing the zero vector with any vector gives zero in either order.

**Solution.** Mix the given vector with itself using both coefficients zero. The resulting vector is zero at every coordinate. By linearity its pairing with the given vector is a sum of two zero terms. Symmetry supplies the other order.
-/

theorem coneRest {I : Type} (A : ConeForm I) (x : ConeVec I) :
    A.pair (fun _ => 0) x = 0 ∧ A.pair x (fun _ => 0) = 0 := by
  have t := A.lin 0 0 x x x
  unfold coneMix at t
  simp at t
  exact ⟨t, (A.symm _ _).trans t⟩

/-!
## A two-direction experiment

Hold x,y fixed and vary the two amplitudes. The entire experiment is encoded by three numbers. We will return to these same three numbers when testing for singularity and when removing a coordinate from a large matrix. In particular we want an expansion that keeps track of the coefficient on the interaction. A missing factor of two here would also change the meaning of a matrix constraint in an optimization problem.

**Proposition 1.3 · Restrict a quadratic form.** The quadratic value on Mix(a,b,x,y) is a²Q(x)+2ab A(x,y)+b²Q(y).

**Proof.** Use linearity in the first occurrence of the mixture. Apply the second argument formula to each summand. The mixed terms contain the same pairing by symmetry and their coefficients both equal ab. The other two terms involve only the separate quadratic values.
-/

theorem coneExpand {I : Type} (A : ConeForm I)
    (a b : Int) (x y : ConeVec I) :
    coneQ A (coneMix a b x y) =
      a^2*coneQ A x + 2*a*b*A.pair x y + b^2*coneQ A y := by
  unfold coneQ
  rw [A.lin, coneRight, coneRight, A.symm y x]
  grind

/-!

**Exercise 1.4 · Recover a mixed measurement.** Subtract the energies of x and y from the energy of their sum. Prove that the difference is twice their pairing without any sign conditions on the form.

**Solution.** Set both amplitudes to one in the restriction formula. The two pure terms now cancel the subtracted energies and the interaction has coefficient two.
-/

theorem conePolar {I : Type} (A : ConeForm I)
    (x y : ConeVec I) :
    coneQ A (coneMix 1 1 x y) - coneQ A x - coneQ A y =
      2*A.pair x y := by
  rw [coneExpand]
  grind

/-!
# 2. The cone and its order

Two laboratories send validated forms on the same set of inputs. One describes a design cost and the other a safety penalty. A planner may wish to add them, change their units or ask whether one dominates the other on all inputs. A claim that the two forms have the same entries on the diagonal of their coefficient tables would not answer those questions. The diagonal tests in this chapter range over entire vectors.

The operations here form an arithmetic version of cone geometry. Our coefficients for positive combinations are nonnegative integers. A proposed weighted average can be submitted in numerator units with the denominator kept outside the certificate. No operation of rounding a matrix entry to the nearest integer is part of this convention.

## A signed combination of tables

Define the combination with coefficients a,b by taking a A(x,y)+b B(x,y) on any pair of inputs. This operation itself allows negative coefficients. The record constructor asks separately for symmetry and linearity, which hold by the laws for A,B and distribution of multiplication. The sign checks enter when we use the resulting form to certify an inequality.
-/

def coneJoin {I : Type} (a b : Int)
    (A B : ConeForm I) : ConeForm I where
  pair x y := a*A.pair x y + b*B.pair x y
  symm x y := by rw [A.symm x y, B.symm x y]
  lin c d x y z := by
    rw [A.lin, B.lin]
    grind

/-!

**Theorem 2.1 · Closure under positive combinations.** Given two PSD forms and two nonnegative integer multipliers, their combination is PSD.

**Proof.** Evaluate at an arbitrary vector. Each of the two weighted quadratic values is a product of nonnegative integers. Their sum is nonnegative. The proof includes the possibility of a zero weight on either side.
-/

theorem coneCombine {I : Type} (a b : Int) (A B : ConeForm I)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ConePSD A)
    (v : ConePSD B) : ConePSD (coneJoin a b A B) := by
  intro x
  exact Int.add_nonneg (Int.mul_nonneg ha (u x))
    (Int.mul_nonneg hb (v x))

/-!

**Exercise 2.2 · Clear a scale.** For a strictly positive integer k prove that the combination with coefficients k and zero of A with itself is PSD if and only if A is PSD.

**Solution.** The forward direction uses the positivity of k. At any vector the scaled value is k times the original. Compare it with k times zero and cancel the strictly positive k. Conversely apply closure with the two indicated coefficients.
-/

theorem coneScale {I : Type} (A : ConeForm I)
    (k : Int) (hk : 0 < k) :
    ConePSD (coneJoin k 0 A A) ↔ ConePSD A := by
  constructor
  · intro h x
    apply Int.le_of_mul_le_mul_left _ hk
    have t := h x
    simpa [coneQ, coneJoin] using t
  · intro h
    exact coneCombine _ _ A A (by omega) (by decide) h h

/-!
## Comparing two designs

Write A ≼ B if Q for A is at most Q for B on every input. This is the semidefinite order expressed through quadratic values. It is useful to allow A and B themselves to be indefinite. For example a claim that a quadratic approximation lies above another one concerns their difference. To audit that claim the operator should know which way to subtract the two tables.

We will use the elementary integer fact that multiplying by two preserves strict inequalities. Thus the doubled form of the polarization identity can certify equality of pairings with no division operation in the input language. The next two results describe how to recognize a comparison and how much information survives comparison in both directions.
-/

def ConeLe {I : Type} (A B : ConeForm I) :=
  ∀ x, coneQ A x ≤ coneQ B x

/-!

**Proposition 2.3 · The order test.** For any two forms A,B, the comparison A ≼ B holds if and only if the form B−A is PSD.

**Proof.** At each vector the value of the difference is the quadratic value of B minus that of A. Requiring this difference to be nonnegative is precisely the proposed comparison at that vector. Apply the equivalence at every input.
-/

theorem coneCompare {I : Type} (A B : ConeForm I) :
    ConeLe A B ↔ ConePSD (coneJoin 1 (-1) B A) := by
  unfold ConeLe ConePSD coneQ
  simp only [coneJoin]
  constructor <;> intro h x <;> have := h x <;> omega

/-!

**Exercise 2.4 · Agreement of all entries.** If A ≼ B and B ≼ A, prove equality of A(x,y) and B(x,y) for every x,y.

**Solution.** The two inequalities give equality of the quadratic values at every vector. Use these equalities at x+y, x and y in the polarization identity. The two doubled pairings coincide, and cancellation of two gives equality of the pairings.
-/

theorem coneAntisymm {I : Type} (A B : ConeForm I)
    (u : ConeLe A B) (v : ConeLe B A) (x y : ConeVec I) :
    A.pair x y = B.pair x y := by
  have h (z : ConeVec I) : coneQ A z = coneQ B z :=
    Int.le_antisymm (u z) (v z)
  have t := conePolar A x y
  rw [h, h, h] at t
  have s := conePolar B x y
  omega

/-!
# 3. A list of measurements as a Gram factor

Suppose a proposed safety certificate is a collection of sensors. Each sensor measures one signed linear combination of the original displacements. Square each measurement and add the results. A verifier receiving this list has two jobs. It must explain why such a ledger cannot turn negative, then check that the ledger actually describes the energy in the design. We deal with the first job now. A later elimination procedure will address how to obtain such a list.

**Figure 3 · A Gram construction.** The two arrows are measurements in a common plane. Their squared lengths give the diagonal and their inner product supplies the off-diagonal entry.

A row is a linear measurement into the integers. We require its response to mixtures to be the corresponding mixture of its two responses. One can think of the rows as forming a rectangular matrix R. In the usual Gram notation the table certified by the measurements is R transposed times R. Below we define this form directly from a list. The length may be zero. Repeated rows and rows measuring the same signal with opposite signs are permitted.

## One channel

Given a row f, construct its outer product using f(x)f(y). Symmetry uses commutativity. Linearity follows from the defining equation for a row. To combine channels we use a zero form as the base case and a sum of two forms with weights one at each insertion.
-/

structure ConeRow (I : Type) where
  read : ConeVec I → Int
  lin : ∀ a b x y, read (coneMix a b x y) =
    a*read x + b*read y

def coneAtom {I : Type} (f : ConeRow I) : ConeForm I where
  pair x y := f.read x * f.read y
  symm _ _ := Int.mul_comm _ _
  lin a b x y z := by rw [f.lin]; grind

def coneZero (I : Type) : ConeForm I where
  pair _ _ := 0
  symm _ _ := rfl
  lin _ _ _ _ _ := by simp

def coneGram {I : Type} : List (ConeRow I) → ConeForm I
  | [] => coneZero I
  | f :: fs => coneJoin 1 1 (coneAtom f) (coneGram fs)

/-!

**Lemma 3.1 · One squared response.** At every vector the quadratic value of an outer product is the square of the reading there. In particular the outer product is PSD.

**Proof.** The two factors in the pairing now have the same argument. Their product is the square and every integer square is nonnegative.
-/

theorem coneSquare {I : Type} (f : ConeRow I) :
    (∀ x, coneQ (coneAtom f) x = (f.read x)^2) ∧
    ConePSD (coneAtom f) := by
  have t (x : ConeVec I) :
      coneQ (coneAtom f) x = (f.read x)^2 := by
    change f.read x * f.read x = _
    grind
  exact ⟨t, fun x => by rw [t]; exact Int.sq_nonneg _⟩

/-!

**Exercise 3.2 · Arbitrarily many sensors.** Show that the Gram form of every finite list of rows is PSD.

**Solution.** The empty list gives zero energy on every input. On adjoining one row, use the previous lemma for its outer product, the induction hypothesis for the remaining list and positive combination with both weights equal to one.
-/

theorem coneGramPos {I : Type} (fs : List (ConeRow I)) :
    ConePSD (coneGram fs) := by
  induction fs with
  | nil => exact fun _ => Int.le_refl 0
  | cons f fs ih =>
    exact coneCombine 1 1 _ _ (by decide) (by decide)
      (coneSquare f).2 ih

/-!
## What vanishes in the ledger?

A zero value of a signed linear combination of readings can arise by cancellation. To test a Gram certificate one should instead look at what the sum of squared readings says about each row separately. A point at which every measurement is silent suggests a direction of possible degeneracy in an optimization problem. Our test does not ask for independent rows.

**Theorem 3.3 · The silent directions.** The quadratic value of a Gram form at x vanishes if and only if every listed row reads zero at x.

**Proof.** Both conditions hold for the empty list. For a new row f the energy is the sum of its squared response and the tail energy. Both are nonnegative. If their sum is zero they both vanish, and a zero integer square requires zero reading. Apply induction to the tail. Conversely zero readings give a zero head square and, by induction, a zero tail energy.
-/

theorem coneSilent {I : Type} (fs : List (ConeRow I))
    (x : ConeVec I) :
    coneQ (coneGram fs) x = 0 ↔ ∀ f ∈ fs, f.read x = 0 := by
  induction fs with
  | nil => simp [coneQ, coneGram, coneZero]
  | cons f fs ih =>
    have n := coneGramPos fs x
    have p := Int.sq_nonneg (f.read x)
    change 1*coneQ (coneAtom f) x + 1*coneQ (coneGram fs) x =
      0 ↔ _
    rw [(coneSquare f).1, List.forall_mem_cons]
    constructor
    · intro h
      have t : (f.read x)^2 = 0 := by omega
      rw [show (f.read x)^2 = f.read x*f.read x by grind] at t
      have d := Int.mul_eq_zero.mp t
      exact ⟨d.elim id id, ih.mp (by omega)⟩
    · rintro ⟨h,g⟩
      rw [h, ih.mpr g]
      decide

/-!
A compiler for certificates may use a positive multiplicity in place of repeatedly storing a row. For an exact specification we can expand the multiplicity using a list operation that duplicates a row k times. The next identity concerns the whole pairing, since that is what we will match to a target form.

**Exercise 3.4 · A repeated channel.** Insert k copies of f before any list of rows. At x,y prove that the new pairing equals the old pairing plus k times f(x)f(y).

**Solution.** At zero copies the increment is zero. A further copy adds the product of the two readings to the result for k copies. Combining the products gives the successor multiplier. Induction keeps the remaining list fixed.
-/

theorem coneRepeat {I : Type} (f : ConeRow I)
    (fs : List (ConeRow I)) (k : Nat) (x y : ConeVec I) :
    (coneGram (List.replicate k f ++ fs)).pair x y =
    (coneGram fs).pair x y + (k : Int)*(f.read x*f.read y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, coneGram]
    simp only [coneJoin, coneAtom, ih, Int.natCast_add,
      Int.natCast_one]
    grind

/-!
# 4. A change of variables with integer inputs

A safety test may exercise only certain combinations of controls. A controller sends a vector z of commands, and a fixed linear device T converts it to a displacement Tz in the original model. The observed energy is Q(Tz). Is the result of the test enough to certify the original design? It depends on how much freedom T leaves the operator.

**Figure 4 · Test after a map.** The pullback first transforms the displacement. It then evaluates the original quadratic form on the image.

A map from commands indexed by J to displacements indexed by I is a function preserving all integer mixtures. Write the pullback of A along T for the form on commands pairing z,w by A(Tz,Tw). For a finite coefficient matrix this is the operation usually written T transposed times A times T and called congruence. The rectangular case is allowed. The notation for a map lists its input indices first and its output indices second.

## Forward transport

At a design review a pullback might be supplied in one of two ways. A solver might specify a linear map and the original interactions, allowing direct evaluation of the pulled pairing. Alternatively it might send a list of new sensors, each reading an old signal after the device transforms the input. We start by testing what follows from the first description.
-/

structure ConeMap (J I : Type) where
  run : ConeVec J → ConeVec I
  lin : ∀ a b x y, run (coneMix a b x y) =
    coneMix a b (run x) (run y)

def conePull {I J : Type} (A : ConeForm I)
    (T : ConeMap J I) : ConeForm J where
  pair x y := A.pair (T.run x) (T.run y)
  symm _ _ := A.symm _ _
  lin a b x y z := by rw [T.lin, A.lin]

/-!

**Lemma 4.1 · Restrict the available motions.** For every linear command map the pullback of a PSD form is PSD.

**Proof.** For any command z, evaluate the given certificate at the displacement Tz. That value is exactly the quadratic value of the pullback on z.
-/

theorem coneTransport {I J : Type} (A : ConeForm I)
    (T : ConeMap J I) (h : ConePSD A) :
    ConePSD (conePull A T) :=
  fun z => h (T.run z)

/-!
A device might reach twice every desired displacement, while reaching an odd coordinate exactly would be impossible. To handle this possibility we phrase the reverse test in terms of directions. The next exercise supplies the scaling law. In this context a number multiplying a vector is an amplitude, while a number multiplying a table scales every pairing.

**Exercise 4.2 · A multiple of one vector.** For any integer k, prove that the energy at the displacement with entries k x(i) equals k² times the energy at x.

**Solution.** Use the two-direction expansion with the second amplitude zero. The second pure term and the interaction disappear. The remaining displacement is k times x.
-/

theorem coneHom {I : Type} (A : ConeForm I)
    (x : ConeVec I) (k : Int) :
    coneQ A (fun i => k*x i) = k^2*coneQ A x := by
  have h := coneExpand A k 0 x x
  unfold coneMix at h
  simpa using h

/-!
## Reaching every direction

We now give a hypothesis that can be used in a coordinate transformation certificate. For each original vector x supply a command z and a nonzero integer k such that Tz = kx. The multiplier may depend on x and its sign need not be fixed. We do not assume that two commands with the same displacement agree.

**Theorem 4.3 · Reflection under scaled reachability.** If for every displacement x some kx is reachable with k a nonzero integer, the pullback is PSD if and only if the original form is PSD.

**Proof.** The forward transport lemma proves one direction. For the other, fix x and the corresponding z,k. The energy of the pullback at z is nonnegative. By the reachability equation and the scaling law this energy is k² times Q(x). As k is nonzero, k² is positive and we may cancel it from the comparison with zero.
-/

theorem coneReflect {I J : Type} (A : ConeForm I)
    (T : ConeMap J I)
    (reach : ∀ x : ConeVec I, ∃ z k,
      k ≠ (0 : Int) ∧ T.run z = fun i => k*x i) :
    ConePSD (conePull A T) ↔ ConePSD A := by
  refine ⟨?_, coneTransport A T⟩
  intro h x
  obtain ⟨z,k,hk,e⟩ := reach x
  have p : 0 < k^2 := by
    have u := Int.sq_nonneg k
    have v : k^2 ≠ 0 := by
      rw [show k^2 = k*k by grind]
      intro t
      exact hk ((Int.mul_eq_zero.mp t).elim id id)
    omega
  apply Int.le_of_mul_le_mul_left _ p
  have t : 0 ≤ coneQ A (T.run z) := h z
  rw [e, coneHom] at t
  simpa using t

/-!
## Transport an entire witness

Take a row f on the displacement space. Its new reading on a command is f(Tz). The row equation follows by applying the map law first, then the old row law. Mapping this operation over a list preserves the order and multiplicity of its channels.
-/

def conePre {I J : Type} (T : ConeMap J I)
    (f : ConeRow I) : ConeRow J where
  read x := f.read (T.run x)
  lin a b x y := by rw [T.lin, f.lin]

/-!

**Exercise 4.4 · A new sensor list.** Show that the pairing of the Gram form of the transformed list equals the pairing in the pullback of the old Gram form, on any pair of commands.

**Solution.** For an empty list both pairings are zero. In a nonempty list the transformed head contributes f(Tz)f(Tw) on either side. The tail contributions coincide by induction. Add these equalities. This identity requires no reachability hypothesis.
-/

theorem conePreGram {I J : Type} (T : ConeMap J I)
    (fs : List (ConeRow I)) (z w : ConeVec J) :
    (coneGram (fs.map (conePre T))).pair z w =
    (conePull (coneGram fs) T).pair z w := by
  change _ = (coneGram fs).pair (T.run z) (T.run w)
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, coneGram, coneJoin, coneAtom,
      conePre, ih]

/-!
# 5. Zero energy forces a row to vanish

A solver declares that a constrained direction u has zero quadratic cost. Another file records a nonzero interaction between u and a test direction x. Are the reports compatible with a PSD form? The issue matters when a design is allowed to be singular. A division by the quadratic value of u is precisely the operation the verifier cannot perform.

We use three names for the entries of the two-direction experiment. Put a = Q(u), b = A(u,x), c = Q(x). The quadratic value on tu+x is at²+2bt+c. A common way to study a polynomial of this form is to use its minimum over a line. Here we test only integer mixtures. A witness to a violation must be built from such a mixture.

## A large test in the zero-pivot case

First take a equal to zero. A nonzero b makes a choice of t with sign opposite to b attractive. We want one prescription that takes account of the size of the remaining cost c and works for either sign. The choice t = −b(c+1) uses the fact that a nonzero integer square is at least one. It avoids searching over possible amplitudes.
-/

def ConeKernel {I : Type} (A : ConeForm I) (u : ConeVec I) :=
  ∀ x, A.pair u x = 0

/-!

**Theorem 5.1 · The kernel test.** For a PSD form A and any u, Q(u) is zero if and only if A(u,x) vanishes for every x.

**Proof.** Assume Q(u) = 0 and fix x. If b is nonzero then b² ≥ 1. Since c ≥ 0, the product b²(c+1) is at least c+1. At t = −b(c+1) the expansion gives c−2b²(c+1), strictly negative. This contradicts the PSD test there. Thus b vanishes. In the reverse direction use the vanishing row at x = u.
-/

theorem coneNull {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u : ConeVec I) :
    coneQ A u = 0 ↔ ConeKernel A u := by
  refine ⟨?_, fun z => z u⟩
  intro e x
  let b := A.pair u x
  let c := coneQ A x
  change b = 0
  apply Decidable.byContradiction
  intro n
  have pos : 1 ≤ b^2 := by
    have p := Int.sq_nonneg b
    have q : b^2 ≠ 0 := by
      rw [show b^2 = b*b by grind]
      intro t
      exact n ((Int.mul_eq_zero.mp t).elim id id)
    omega
  have hc : 0 ≤ c := h x
  have v := Int.mul_le_mul_of_nonneg_right pos
    (show 0 ≤ c+1 by omega)
  have t := h (coneMix (-(b*(c+1))) 1 u x)
  rw [coneExpand, e] at t
  change 0 ≤ _ + 2*(-(b*(c+1)))*1*b + 1^2*c at t
  grind

/-!

**Exercise 5.2 · Add a silent direction.** Let A be PSD with Q(u) = 0. For any x and any integer t, show that adding t times u to x leaves its quadratic value unchanged.

**Solution.** In the restriction formula at amplitudes t and one, the first pure term vanishes by hypothesis. The mixed term vanishes by the kernel test. The remaining term is Q(x).
-/

theorem coneSilentShift {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) (e : coneQ A u = 0)
    (t : Int) : coneQ A (coneMix t 1 u x) = coneQ A x := by
  rw [coneExpand, e, (coneNull A h u).mp e x]
  simp

/-!
## A determinant from a single experiment

Now take a positive. We would like to compare b² and ac. The vector ax−bu clears the scale one would encounter in an orthogonal projection. Its coefficients are available from the table. We will later carry this same vector through an elimination step on a whole family of constraints.

**Lemma 5.3 · The two-direction minor.** For a PSD form the square of A(u,x) is at most Q(u)Q(x) for all u,x.

**Proof.** If a is zero use the vanishing interaction from Theorem 5.1. Otherwise a is positive by the PSD assumption. At ax−bu the expanded energy is a(ac−b²). It is nonnegative, and cancellation of a shows ac−b² ≥ 0. This comparison of the three entries is the Cauchy–Schwarz inequality for the form.
-/

theorem coneCS {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) :
    (A.pair u x)^2 ≤ coneQ A u * coneQ A x := by
  by_cases z : coneQ A u = 0
  · rw [z, (coneNull A h u).mp z x]
    simp
  have p := h u
  have t := h (coneMix (-A.pair u x) (coneQ A u) u x)
  rw [coneExpand] at t
  apply Int.le_of_mul_le_mul_left _ (show 0 < coneQ A u by omega)
  grind

/-!

**Exercise 5.4 · When is the minor zero?** For positive a and PSD A prove that b² = ac is equivalent to ax−bu belonging to the kernel of A.

**Solution.** By the kernel test it suffices to decide when the last displacement has zero energy. Its energy is a(ac−b²) by expansion. Cancel the nonzero a. The remaining condition is precisely the claimed equality.
-/

theorem coneEqual {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u x : ConeVec I) (p : 0 < coneQ A u) :
    (A.pair u x)^2 = coneQ A u*coneQ A x ↔
    ConeKernel A (coneMix (-A.pair u x) (coneQ A u) u x) := by
  rw [← coneNull A h, coneExpand]
  let a := coneQ A u
  let b := A.pair u x
  let c := coneQ A x
  have e : (-b)^2*a+2*(-b)*a*b+a^2*c = a*(a*c-b^2) := by
    grind
  rw [e, Int.mul_eq_zero]
  unfold a b c
  omega

/-!
# 6. A complete test in two coordinates

Two knobs on an instrument are labeled false and true. The cost of moving either knob alone can be measured, and a third number records the interaction when they move together. We now reverse the direction of the last chapter. Starting with arbitrary integers a,b,c, ask whether they are admissible as the two diagonal values and one off-diagonal entry of a PSD form on the knobs.

**Figure 6 · The determinant boundary.** Fix the first diagonal to one. The second diagonal must lie on or above the square of the interaction, shown along the horizontal axis.

Use the table with rows (a,b) and (b,c). Write s,t for the two inputs to the energy. Its quadratic polynomial is as²+2bst+ct². We implement the table by specifying the full pairing of two input vectors. No eigenvalues, approximate roots or numerical comparisons will occur in the decision procedure.

## Three necessary checks

In a larger coordinate table, a pair of coordinates is often inspected as a cheap initial screen. A violation of this screen on a chosen two-direction restriction would disqualify the original candidate. Here our task is more specific. The two coordinates make up the entire table. We want a necessary and sufficient test for this instance that we can use as a component of other proofs.
-/

def coneTwo (a b c : Int) : ConeForm Bool where
  pair x y :=
    a*x false*y false + b*x false*y true +
      b*x true*y false + c*x true*y true
  symm x y := by grind
  lin u v x y z := by simp only [coneMix]; grind

def coneCoord (s t : Int) : ConeVec Bool :=
  fun i => if i then t else s

/-!

**Lemma 6.1 · Principal data.** The PSD condition on the table implies that a and c are nonnegative and b² ≤ ac.

**Proof.** The two coordinate unit vectors have energies a,c and interaction b by direct evaluation. Apply nonnegativity to each and the two-direction minor inequality to their pairing.
-/

theorem coneNecessary (a b c : Int) (h : ConePSD (coneTwo a b c)) :
    0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c := by
  have x := h (coneCoord 1 0)
  have y := h (coneCoord 0 1)
  have z := coneCS _ h (coneCoord 1 0) (coneCoord 0 1)
  simpa [coneTwo, coneQ, coneCoord] using And.intro x (And.intro y z)

/-!

**Exercise 6.2 · A scaled completion.** Multiply the energy by a. Show that the answer is (as+bt)²+(ac−b²)t² for arbitrary table entries and both coordinates of any vector.

**Solution.** Expanding the first square gives a²s², the mixed term 2abst and b²t². The negative part of the remaining charge cancels the last contribution and leaves act². These terms are the original energy multiplied by a. No division has occurred.
-/

theorem coneCompleteSquare (a b c : Int) (x : ConeVec Bool) :
    a*coneQ (coneTwo a b c) x =
      (a*x false+b*x true)^2 + (a*c-b^2)*(x true)^2 := by
  simp only [coneQ, coneTwo]
  grind

/-!
## Why include both diagonal inequalities?

With a positive pivot the completion makes the sign question simple. With a zero pivot the left side of the identity has lost all information about the original quadratic value. This is the point at which it is important to retain a separate condition on c. A rule that simply allowed zero in place of a strictly positive divisor would have no proof in this branch.

**Theorem 6.3 · Binary feasibility.** The symmetric two-coordinate table is PSD exactly when a ≥ 0, c ≥ 0 and b² ≤ ac.

**Proof.** Necessity was proved above. For sufficiency take a vector x. If a is zero then b² is nonpositive, so it is zero and b is zero. The energy is c times the square of the second coordinate and is nonnegative. Otherwise a is positive. Both terms on the right in the completion are nonnegative by the minor test. Compare with a times zero and cancel a.
-/

theorem coneBinary (a b c : Int) :
    ConePSD (coneTwo a b c) ↔
    0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c := by
  refine ⟨coneNecessary a b c, ?_⟩
  rintro ⟨ha,hc,m⟩ x
  by_cases h : a = 0
  · rw [h, Int.zero_mul] at m
    have s := Int.sq_nonneg b
    have e : b*b = 0 := by
      rw [show b*b = b^2 by grind]
      omega
    have hb := (Int.mul_eq_zero.mp e).elim id id
    have p := Int.mul_nonneg hc (Int.sq_nonneg (x true))
    simp only [coneQ, coneTwo, h, hb]
    grind
  · apply Int.le_of_mul_le_mul_left _ (show 0 < a by omega)
    rw [Int.mul_zero, coneCompleteSquare]
    exact Int.add_nonneg (Int.sq_nonneg _)
      (Int.mul_nonneg (by omega) (Int.sq_nonneg _))

/-!
An implementation that tests triangular prefixes of a matrix might check only a and the determinant ac−b². To diagnose the missing hypothesis it is better to find a family of failures than to record the behavior of a single small table. The next test lets the size of the missed negative entry vary.

**Exercise 6.4 · A failed leading test.** Let k be any positive integer. Put a = b = 0 and c = −k. Show that the first diagonal and the determinant both meet a nonnegative test but the table fails the PSD test.

**Solution.** The two quantities tested are zero. The full criterion requires the second diagonal −k to be nonnegative. This contradicts positivity of k and proves failure for every scale.
-/

theorem coneLeading (k : Int) (hk : 0 < k) :
    let a : Int := 0
    let b : Int := 0
    let c := -k
    0 ≤ a ∧ 0 ≤ a*c-b^2 ∧ ¬ConePSD (coneTwo a b c) := by
  simp [coneBinary] <;> omega

/-!
# 7. Elimination without division

A dense PSD constraint may have thousands of coordinates. Choose one direction u for inspection. Record its energy a and build a linear sensor measuring the interaction with u. Our new table R is a times A minus the outer product of that sensor. This chapter identifies the exact relationship between the old and new tests. We will later choose the directions in a way that makes a repeated elimination terminate.

**Figure 7 · A pivot and the remaining block.** One pivot and its cross entries determine the correction on the trailing square. The scaled update avoids a division.

For the pivot at a first coordinate with diagonal entry a, the lower block of the new table is conventionally described as a scaled Schur complement. We use the term for the subtraction specified here and keep the full vector space. The formulas make sense for any u, including a direction mixing several coordinates. Leaving the eliminated direction in the space will let us express progress through a list of tests instead of changing the type of the vectors.

## A residual vector

For each x put b = A(u,x). Subtract b times u from a times x to obtain its residual vector. This would be a natural test direction even on a machine that could divide exactly. On the integer lattice it has the additional advantage of being a legal input to the original form, including for nonunit a.
-/

def coneProbe {I : Type} (A : ConeForm I)
    (u : ConeVec I) : ConeRow I where
  read x := A.pair u x
  lin a b x y := coneRight A a b x y u

def coneSchur {I : Type} (A : ConeForm I) (u : ConeVec I) :=
  coneJoin (coneQ A u) (-1) A (coneAtom (coneProbe A u))

def coneResidual {I : Type} (A : ConeForm I)
    (u x : ConeVec I) :=
  coneMix (coneQ A u) (-A.pair u x) x u

/-!

**Lemma 7.1 · Read the new table through the old one.** For every x,y, pairing y with the residual of x under A gives R(y,x).

**Proof.** Linearity on the right gives a A(y,x)−A(u,x)A(y,u). Exchange the arguments in the final pairing and commute the two factors in the product. This is exactly the subtraction in R.
-/

theorem coneResidualRead {I : Type} (A : ConeForm I)
    (u x y : ConeVec I) :
    A.pair y (coneResidual A u x) = (coneSchur A u).pair y x := by
  unfold coneResidual
  rw [coneRight, A.symm y u]
  simp only [coneSchur, coneJoin, coneAtom, coneProbe]
  grind

/-!

**Exercise 7.2 · Does the pivot survive?** Show that u belongs to the kernel of R for every form. Also show that every direction in the kernel of A belongs to the kernel of R.

**Solution.** Read a row of R by pairing with the residual in the old table. An old kernel direction gives zero immediately. In the pivot row the two terms in the subtraction are a A(u,x) and A(u,u)A(u,x). They are identical, so that row also vanishes.
-/

theorem coneKilled {I : Type} (A : ConeForm I) (u : ConeVec I) :
    ConeKernel (coneSchur A u) u ∧
    ∀ y, ConeKernel A y → ConeKernel (coneSchur A u) y := by
  constructor
  · intro x
    simp only [coneSchur, coneJoin, coneAtom, coneProbe, coneQ]
    grind
  · intro y h x
    rw [← coneResidualRead]
    exact h _

/-!
## A decision rule with a positive pivot

A verifier wants two implications. If A passes, the smaller test should be safe to use. If the smaller test passes, the verifier should be able to reconstruct a proof of the original inequality. These implications have different hypotheses. In particular the smaller test does not remember every piece of information in a zero pivot situation.

**Proposition 7.3 · Forward Schur test.** If A is PSD then R is PSD for any u, without a strict inequality on the pivot.

**Proof.** At x the new energy is Q(u)Q(x)−A(u,x)². It is nonnegative by the two-direction minor inequality. This proof treats a zero energy at u as well as a positive one.
-/

theorem coneSchurPSD {I : Type} (A : ConeForm I)
    (h : ConePSD A) (u : ConeVec I) : ConePSD (coneSchur A u) := by
  intro x
  have t := coneCS A h u x
  change 0 ≤ coneQ A u*coneQ A x + (-1)*(A.pair u x*A.pair u x)
  grind

/-!
To run a sequence of such tests we also need to read the implication backwards. A successful elimination log may store nothing but its pivots and the rule used for the residual. The next exercise identifies a condition under which that local step suffices, with no information about how many coordinates actually disappeared.

**Exercise 7.4 · Reverse Schur test.** Suppose Q(u) is strictly positive and R is PSD. Prove A is PSD.

**Solution.** For any x, add the nonnegative square of the sensor reading A(u,x) to the residual energy. The result is Q(u)Q(x), so this product is nonnegative. Cancel the positive pivot against the comparison with zero to conclude Q(x) ≥ 0.
-/

theorem coneSchurBack {I : Type} (A : ConeForm I)
    (u : ConeVec I) (p : 0 < coneQ A u)
    (h : ConePSD (coneSchur A u)) : ConePSD A := by
  intro x
  have t : 0 ≤ coneQ A u*coneQ A x +
      (-1)*(A.pair u x*A.pair u x) := h x
  have s := Int.sq_nonneg (A.pair u x)
  apply Int.le_of_mul_le_mul_left _ p
  grind

/-!
# 8. How to certify that elimination terminates

Removing a direction is a useful description of what happens at a pivot. Yet the table in Chapter 7 still accepts the same vectors. To turn this procedure into an induction we need a separate measure of progress. Think of a finite inspection list. An unknown x is tested by asking for its interaction with each vector on the list. When all readings are zero, should we conclude that x is in the kernel?

Call a list detecting for A if exactly the following implication is available. For every x, vanishing of A(v,x) on all listed v implies vanishing of A(x,y) for every y. There is no assumption about the independence or ordering of the vectors. We will start with a coordinate list that can be checked independently of A. During elimination the list will shrink and the detecting property will concern the current form.

## A row supported on named coordinates

For a coordinate i let e(i) be the vector taking value one at i and zero at every other coordinate. We use a test of equality on indices. It is convenient to allow an enumeration containing repetitions. To avoid counting a repeated coordinate twice, the proof peels off its current reading and resets that coordinate to zero before it continues.
-/

def ConeDetect {I : Type} (A : ConeForm I)
    (us : List (ConeVec I)) :=
  ∀ x, (∀ v ∈ us, A.pair v x = 0) → ConeKernel A x

def coneUnit {I : Type} [DecidableEq I] (i : I) : ConeVec I :=
  fun j => if j = i then 1 else 0

/-!

**Lemma 8.1 · Test a linear sensor on the coordinate units.** Suppose x vanishes outside a finite list of indices, and a linear sensor f reads zero at every unit on the list. Then f reads zero on x.

**Proof.** With no listed indices x is zero. Use linearity at a mixture with both coefficients zero to get a zero reading. At a first index i, set coordinate i to zero in x to obtain y. This vanishes outside the tail and the unit hypothesis still holds on the tail, so f(y) = 0 by induction. Express x as x(i)e(i)+y by checking coordinate i and every other coordinate. Linearity gives zero, using also the assumed reading on e(i).
-/

theorem coneLocal {I : Type} [DecidableEq I]
    (f : ConeRow I) (s : List I) (x : ConeVec I)
    (hx : ∀ i, i ∉ s → x i = 0)
    (hf : ∀ i ∈ s, f.read (coneUnit i) = 0) : f.read x = 0 := by
  induction s generalizing x with
  | nil =>
    have e : x = fun _ => 0 := funext (fun i => hx i (by simp))
    have u := f.lin 0 0 x x
    unfold coneMix at u
    rw [e]
    simpa using u
  | cons i s ih =>
    let y : ConeVec I := fun j => if j = i then 0 else x j
    have hy : ∀ j, j ∉ s → y j = 0 := by
      intro j hj
      unfold y
      split
      · rfl
      next g => exact hx j (by simp [g,hj])
    have v := ih y hy (fun j hj => hf j (by simp [hj]))
    have e : x = coneMix (x i) 1 (coneUnit i) y := by
      funext j
      by_cases t : j = i <;> simp [coneMix, coneUnit, y, t]
    rw [e, f.lin, hf i (by simp), v]
    simp

/-!

**Exercise 8.2 · A complete coordinate inspection.** Given a list s containing every index, prove that the list of corresponding unit vectors detects every form on these coordinates.

**Solution.** Fix a vector x passing the zero test at all listed units. For any y the sensor sending z to A(x,z) reads zero at each unit by symmetry. The support condition on y holds since the index list is exhaustive. The preceding lemma therefore gives A(x,y) = 0 for every y.
-/

theorem coneAllUnits {I : Type} [DecidableEq I]
    (A : ConeForm I) (s : List I) (all : ∀ i, i ∈ s) :
    ConeDetect A (s.map coneUnit) := by
  intro x h y
  apply coneLocal (coneProbe A x) s y
  · exact fun i hi => False.elim (hi (all i))
  · intro i hi
    change A.pair x (coneUnit i) = 0
    rw [A.symm]
    exact h _ (List.mem_map.mpr ⟨i, hi, rfl⟩)

/-!
## Shorten the inspection list

We need two ways of dropping the first vector u. A zero-cost pivot in a PSD table has already supplied a vanishing row, so it can be ignored. For a successful subtraction the unknown vector being tested must be transformed before the old detection result can be applied. It is here that the residual pairing identity becomes useful.

**Exercise 8.3 · Skip a silent row.** Suppose a detecting list starts at u and A is PSD with Q(u) = 0. Show that its tail is still detecting for A.

**Solution.** For any x tested on the tail, the omitted interaction A(u,x) vanishes by the kernel test. Putting it back gives the zero test on the original list. Apply detection there.
-/

theorem coneSkip {I : Type} (A : ConeForm I)
    (u : ConeVec I) (us : List (ConeVec I))
    (h : ConePSD A) (d : ConeDetect A (u :: us))
    (e : coneQ A u = 0) : ConeDetect A us := by
  intro x z
  apply d x
  rw [List.forall_mem_cons]
  exact ⟨(coneNull A h u).mp e x, z⟩

/-!

**Theorem 8.4 · Detection after a pivot.** If a list starting at u detects A, its tail detects the new form R from eliminating u. This implication requires no sign assumptions.

**Proof.** Suppose the new interactions with x vanish on the tail. At u the interaction also vanishes by Exercise 7.2. These are precisely the old interactions with the residual of x by Lemma 7.1. Hence that residual is in the kernel of A. For arbitrary y the interaction R(x,y) equals R(y,x), which is the old pairing of y with this residual. It vanishes by symmetry and the kernel condition.
-/

theorem coneShorten {I : Type} (A : ConeForm I)
    (u : ConeVec I) (us : List (ConeVec I))
    (d : ConeDetect A (u :: us)) :
    ConeDetect (coneSchur A u) us := by
  intro x z y
  have k : ConeKernel A (coneResidual A u x) := by
    apply d
    intro v hv
    rw [coneResidualRead]
    rcases List.mem_cons.mp hv with rfl | t
    · exact (coneKilled A _).1 x
    · exact z v t
  rw [(coneSchur A u).symm, ← coneResidualRead, A.symm]
  exact k y

/-!
# 9. A finite Gram theorem with a scale

Can a verifier insist that a positive table be accompanied by a list of integer linear sensors? A rational division in an elimination step might create a coefficient outside our language of rows. We therefore specify the certificate with a single positive scale k. The exact requirement is that for all x,y the Gram pairing of the supplied list equal k A(x,y). We allow repetitions in the witness. In particular the number of sensors is part of what the construction will choose.

This problem is an arithmetic form of the connection between semidefinite constraints and sums of squares. On the diagonal the measurement ledger consists of squares of integer linear forms. Requiring the full pair identity records every interaction as well. There is no bound here on the size of the integer scale or on the length of the expanded row list. A design concerned with the cost of writing the witness would want to track both.

## The direction needed by a checker

Suppose a certificate is already in hand and the algebraic matching condition has been established. Then the verifier can discharge positivity without replaying how the rows were found. We will first formalize this implication in a space with no finiteness requirement and then consider construction.
-/

def ConeFactor {I : Type} (A : ConeForm I) :=
  ∃ (k : Int) (fs : List (ConeRow I)), 0 < k ∧
    ∀ x y, (coneGram fs).pair x y = k*A.pair x y

/-!

**Exercise 9.1 · Check a scaled Gram representation.** Given a scaled Gram certificate for A, prove A is PSD on its entire input space.

**Solution.** Apply Gram positivity on an arbitrary x. Use the certificate on x,x to obtain nonnegativity of k times the desired value. Cancel the positive k.
-/

theorem coneVerify {I : Type} (A : ConeForm I)
    (w : ConeFactor A) : ConePSD A := by
  obtain ⟨k,fs,p,t⟩ := w
  intro x
  have n := coneGramPos fs x
  unfold coneQ at n
  rw [t] at n
  apply Int.le_of_mul_le_mul_left _ p
  simpa [coneQ] using n

/-!
## Lift a certificate backwards

If an eliminated table R has a certificate at scale k, the list represents k times the old table multiplied by the pivot, with one outer product subtracted k times. To keep the readings integral we put the missing measurement back into the list with multiplicity k. This is why our earlier result on repeated sensors was formulated for an arbitrary suffix.

**Lemma 9.2 · Reinsert a pivot row.** Let a = Q(u) be positive. A scaled Gram certificate for the eliminated form gives a scaled Gram certificate for A.

**Proof.** Write k and fs for the supplied scale and list. Prepend k copies of the measurement x ↦ A(u,x). At x,y the new rows contribute k A(u,x)A(u,y) by Exercise 3.4. The old list contributes k times the difference a A(x,y)−A(u,x)A(u,y). The interaction products cancel, leaving ka A(x,y). Both factors in the new scale ka are positive.
-/

theorem coneLift {I : Type} (A : ConeForm I) (u : ConeVec I)
    (p : 0 < coneQ A u) (w : ConeFactor (coneSchur A u)) :
    ConeFactor A := by
  obtain ⟨k,fs,h,t⟩ := w
  refine ⟨k*coneQ A u, List.replicate k.toNat (coneProbe A u)
    ++ fs, Int.mul_pos h p, ?_⟩
  intro x y
  rw [coneRepeat, t, Int.toNat_of_nonneg (by omega : 0 ≤ k)]
  simp only [coneSchur, coneJoin, coneProbe, coneAtom]
  grind

/-!
## Forward elimination and backward assembly

We have reached the reason for measuring progress with the list of detecting directions. The ambient coordinate type is allowed to stay the same throughout the entire computation. The resource consumed by either branch is one inspection. For each nonzero pivot the return step adds rows to the growing Gram witness. For a zero pivot there is no such return cost.

**Theorem 9.3 · Existence from a detecting list.** Every PSD form A with a finite detecting list admits a scaled Gram certificate.

**Proof.** Induct on the list with A arbitrary. With no tests, detection puts every vector in the kernel. The empty row list and scale one then work. Otherwise take the first u. For Q(u) zero use the same form and skip the silent row by Exercise 8.3. Induction gives the desired certificate. In the other case the pivot is positive by the PSD assumption. Form R, which is PSD by Proposition 7.3 and detected by the tail by Theorem 8.4. Apply induction to R and lift the certificate with Lemma 9.2.
-/

theorem coneConstruct {I : Type} (A : ConeForm I)
    (us : List (ConeVec I)) (h : ConePSD A)
    (d : ConeDetect A us) : ConeFactor A := by
  induction us generalizing A with
  | nil =>
    refine ⟨1, [], by decide, ?_⟩
    intro x y
    have k := d x (by simp) y
    rw [k, Int.mul_zero]
    rfl
  | cons u us ih =>
    by_cases z : coneQ A u = 0
    · exact ih A h (coneSkip A u us h d z)
    · have p : 0 < coneQ A u := by
        have := h u
        omega
      apply coneLift A u p
      exact ih _ (coneSchurPSD A h u) (coneShorten A u us d)

/-!

**Exercise 9.4 · Finite coordinates.** Assume equality of indices is decidable and a list s contains every index. Prove that A is PSD exactly when it has a positive integer scale and a finite list of integer rows matching every scaled pairing.

**Solution.** For the construction take the list of unit vectors indexed by s. It detects A by Exercise 8.2, so the existence theorem applies. The verification direction is Exercise 9.1. This equivalence permits repeated indices in s and does not exclude a zero table.
-/

theorem coneGramIff {I : Type} [DecidableEq I]
    (A : ConeForm I) (s : List I) (all : ∀ i, i ∈ s) :
    ConePSD A ↔ ConeFactor A := by
  exact ⟨fun h => coneConstruct A _ h (coneAllUnits A s all),
    coneVerify A⟩

/-!
# 10. A face selected by zero measurements

Suppose an optimization problem asks for a PSD form obeying several linear equations in its entries. One of the equations sets the energy of a known vector to zero. At first sight this is only one scalar constraint. The kernel theorem gives it a second interpretation. It prescribes an entire row of a representation that includes this vector. How should that information be carried from one candidate to a mixture of candidates, or from a mixture back to its parts?

**Figure 10 · A vanishing test.** A nonnegative quadratic reading can vanish on a sum only when both nonnegative contributions vanish.

Fix a list us of directions. Among PSD forms consider those annihilating every listed direction, meaning that the direction belongs to the kernel. We call this family the kernel face. In the arithmetic model the face properties of interest are closure under nonnegative integer combinations and inheritance by both PSD summands of any member. There is also an exposing functional, a single linear measurement nonnegative on the cone and vanishing exactly on the family within it. We will verify each property for the stated family. We make no classification of all faces.

## An exposing measurement

To evaluate a candidate measure its energy once in each direction on the list and accumulate a total. This includes any repetitions on purpose. The measurement concerns an unknown table A and fixed input vectors, so linearity is in the argument A. Contrast that with the quadratic dependence of each summand on the vector supplied to it.
-/

def coneExpose {I : Type} (A : ConeForm I) :
    List (ConeVec I) → Int
  | [] => 0
  | u :: us => coneQ A u + coneExpose A us

def ConeFace {I : Type} (us : List (ConeVec I))
    (A : ConeForm I) :=
  ConePSD A ∧ ∀ u ∈ us, ConeKernel A u

/-!

**Lemma 10.1 · Linearity of the test.** For arbitrary integer a,b the test on the combination aA+bB equals a times the test on A plus b times the test on B, on the same list of directions.

**Proof.** With no directions all totals are zero. At a new direction the charge on the combination is the weighted sum of the two separate charges by the definition of the pairing. Add the induction formula on the tail and collect the two weights.
-/

theorem coneExposeLin {I : Type} (A B : ConeForm I)
    (a b : Int) (us : List (ConeVec I)) :
    coneExpose (coneJoin a b A B) us =
    a*coneExpose A us + b*coneExpose B us := by
  induction us with
  | nil => simp [coneExpose]
  | cons u us ih =>
    simp only [coneExpose, ih]
    simp only [coneQ, coneJoin]
    grind

/-!
For a fixed list one might try to check every kernel condition against a collection of basis vectors. We can instead require one total to vanish, provided the candidate has already passed the PSD test. We keep its sign in the conclusion because we will use the test on summands whose membership in the face is still unknown.

**Theorem 10.2 · Exposure.** For any PSD form A the test is nonnegative. Its value is zero exactly when A belongs to the kernel face of the given list.

**Proof.** Induct on the list. With no directions the zero condition is automatic and membership just asks for PSD. Otherwise the test is the sum of the head energy and the tail test. Both are nonnegative. Their sum vanishes exactly when both vanish. Apply the kernel theorem at the head and the induction equivalence to the tail. Together with the PSD hypothesis these give exactly the required membership conditions.
-/

theorem coneExposed {I : Type} (A : ConeForm I)
    (us : List (ConeVec I)) (h : ConePSD A) :
    0 ≤ coneExpose A us ∧
    (coneExpose A us = 0 ↔ ConeFace us A) := by
  induction us with
  | nil => simp [coneExpose, ConeFace, h]
  | cons u us ih =>
    rw [coneExpose]
    have p := h u
    have t := ih.1
    refine ⟨by omega, ?_⟩
    have e : coneQ A u + coneExpose A us = 0 ↔
        coneQ A u = 0 ∧ coneExpose A us = 0 := by omega
    rw [e, coneNull A h, ih.2]
    simp [ConeFace, h]

/-!
## Mixtures and decomposition

The two directions in the definition of a face serve different purposes. A solver generating candidates wants to combine known candidates without leaving the family. A verifier given a proposed decomposition of a single solution wants to know whether each of its parts must satisfy the additional kernel constraint. The next exercises address these operations separately. In the second, the summands must be PSD. A cancellation of large positive and negative test values would otherwise be a concern.

**Exercise 10.3 · Combine candidates.** Prove that for nonnegative integer multipliers the combination of two members of the same kernel face belongs to that face.

**Solution.** The combination is PSD by cone closure. Both tests vanish by exposure. Linearity therefore gives zero for the test on the combination. Use exposure in the other direction to obtain membership.
-/

theorem coneFaceJoin {I : Type} (us : List (ConeVec I))
    (A B : ConeForm I) (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : ConeFace us A) (y : ConeFace us B) :
    ConeFace us (coneJoin a b A B) := by
  have p := coneCombine _ _ A B ha hb x.1 y.1
  apply (coneExposed _ us p).2.mp
  rw [coneExposeLin, (coneExposed A us x.1).2.mpr x,
    (coneExposed B us y.1).2.mpr y]
  simp

/-!

**Exercise 10.4 · Split a member.** Suppose A and B are PSD, and their sum belongs to the face. Prove that A and B each belong to it.

**Solution.** The test on the sum is zero. By linearity it is the sum of two nonnegative test values. Each has to vanish. Apply the zero characterization to each form separately.
-/

theorem coneFaceSplit {I : Type} (us : List (ConeVec I))
    (A B : ConeForm I) (x : ConePSD A) (y : ConePSD B)
    (z : ConeFace us (coneJoin 1 1 A B)) :
    ConeFace us A ∧ ConeFace us B := by
  have a := coneExposed A us x
  have b := coneExposed B us y
  have t := (coneExposed _ us z.1).2.mpr z
  rw [coneExposeLin] at t
  exact ⟨a.2.mp (by omega), b.2.mp (by omega)⟩

/-!
# 11. Recovering entries and taking a trace

Optimization problems often give data by naming individual entries of a coefficient table. How do we connect this interface to one that accepts arbitrary displacements? Fix an index list s without repetitions, containing every index. The entry of A at i,j is defined as A(e(i),e(j)), where e denotes the coordinate vector of Chapter 8. For two forms A,B define their trace pairing as the sum of products of corresponding entries over all ordered pairs i,j in s.

This is the usual matrix inner product for symmetric tables. In particular both ordered positions of a nondiagonal entry are used. A constraint specified by coefficients on only one triangle must take account of this convention. To interpret a whole collection of entries as a displacement we also want a way to represent a linear measurement by a vector of coefficients. We will derive that representation in the same list model.

## Summing an entry relation

The summation routine below retains all occurrences. Its definition makes sense on any list of indices, even before imposing the conditions on s. First prove a rule for passing from a pointwise relation to a relation between sums. This will serve both to check that a proposed coordinate formula defines a linear measurement and to propagate a certificate between two unknown tables.
-/

def coneSum {I : Type} (s : List I) (f : I → Int) : Int :=
  match s with
  | [] => 0
  | i :: t => f i + coneSum t f

/-!

**Lemma 11.1 · Sum a relation.** Let three integer functions h,f,g satisfy h(i) = a f(i)+b g(i) at every listed index. Then the sum of h is a times the sum of f plus b times the sum of g on this list.

**Proof.** Empty sums give zero on both sides. At a first index replace h by its linear expression there. For the remaining sum use induction, since every index remaining also belonged to the original list. Distribute the two coefficients over the respective head and tail contributions.
-/

theorem coneSumLaw {I : Type} (s : List I)
    (h f g : I → Int) (a b : Int)
    (t : ∀ i ∈ s, h i = a*f i + b*g i) :
    coneSum s h = a*coneSum s f + b*coneSum s g := by
  induction s with
  | nil => simp [coneSum]
  | cons i s ih =>
    have p := ih (fun j hj => t j (by simp [hj]))
    simp only [coneSum, p, t i (by simp)]
    grind

/-!
Define the dot sensor of a vector v on a list s to be the sum of v(i)x(i) on input x. The row law follows by applying the summation lemma to the coordinate formula for a mixture. To read a particular component we can feed this sensor a coordinate unit. A missing index and a repeated index pose different risks here. The next exercise addresses absence by giving the exact value in that branch. It rules out duplication by hypothesis.
-/

def coneDot {I : Type} (s : List I)
    (v : ConeVec I) : ConeRow I where
  read x := coneSum s (fun i => v i*x i)
  lin a b x y := by
    apply coneSumLaw
    intro i _
    simp only [coneMix]
    grind

/-!

**Exercise 11.2 · Read a coordinate.** For a duplicate-free list s and any v,j, the reading of the dot sensor of v at e(j) is v(j) if j is listed and zero if j is absent.

**Solution.** Induct on s. At an empty list the reading is zero. If the head equals j the first contribution is v(j). There is no further copy, so the tail reading is zero by induction. When the head differs from j its contribution vanishes and the tail controls both membership and the reading.
-/

theorem coneDotUnit {I : Type} [DecidableEq I]
    (s : List I) (nodup : s.Nodup) (v : ConeVec I) (j : I) :
    (coneDot s v).read (coneUnit j) =
    if j ∈ s then v j else 0 := by
  simp only [coneDot]
  induction s with
  | nil => simp [coneSum]
  | cons i s ih =>
    obtain ⟨h,g⟩ := List.nodup_cons.mp nodup
    rw [coneSum, ih g]
    by_cases e : i = j
    · subst i
      simp [coneUnit, h]
    · simp [coneUnit, e, Ne.symm e]

/-!
## A representation for every sensor

For an abstract row f write v(i) = f(e(i)). At first this list of numbers records only finitely many evaluations of a function on an infinite lattice. To reconstruct the reading at a general input we can test a new sensor, the difference between f and the proposed dot sensor. The local result of Chapter 8 was designed to handle this test.

**Theorem 11.3 · Coordinate expansion.** For any row f, any input x and a duplicate-free enumeration s of all indices, f(x) equals the sum of f(e(i))x(i) on s.

**Proof.** Define the difference row using subtraction of the two readings. It is linear by the two row laws. On each coordinate unit its reading vanishes by the preceding exercise. Every vector is supported on the complete list, so Lemma 8.1 implies that the difference row reads zero at x. Rearrange this equality.
-/

theorem coneRowExpand {I : Type} [DecidableEq I]
    (s : List I) (n : s.Nodup) (all : ∀ i, i ∈ s)
    (f : ConeRow I) (x : ConeVec I) :
    f.read x = coneSum s (fun i => f.read (coneUnit i)*x i) := by
  let g := coneDot s (fun i => f.read (coneUnit i))
  let d : ConeRow I := {
    read := fun y => f.read y - g.read y
    lin := by
      intro a b y z
      rw [f.lin, g.lin]
      grind }
  have e : d.read x = 0 := by
    apply coneLocal d s x
    · exact fun i hi => False.elim (hi (all i))
    · intro i hi
      change f.read _ - (coneDot s _).read _ = 0
      rw [coneDotUnit s n, ite_eq_left hi]
      omega
  change f.read x - coneSum s
    (fun i => f.read (coneUnit i)*x i) = 0 at e
  omega

/-!
## The pairing of two tables

For the trace, we first iterate over i and inside that loop sum over j. A convenient way to verify formulas for this pairing is to exploit the pointwise relation of the right-hand tables. The next result uses only table entries in the hypothesis, so it can be applied before deciding whether the candidate tables are PSD.
-/

def coneTrace {I : Type} [DecidableEq I] (s : List I)
    (A B : ConeForm I) :=
  coneSum s (fun i => coneSum s (fun j =>
    A.pair (coneUnit i) (coneUnit j) *
    B.pair (coneUnit i) (coneUnit j)))

/-!

**Exercise 11.4 · Linear accounting in the right table.** If each listed entry of H is a times the corresponding entry of B plus b times that of C, prove that pairing A with H gives a times its pairing with B plus b times its pairing with C. The assertion uses the same list on both axes and allows repetitions.

**Solution.** For fixed i, multiply the given entry relation by the corresponding entry of A. Distribute and apply the summation lemma to the inner list. The resulting relation between row sums has the same coefficients. Apply the lemma to the outer list.
-/

theorem coneTraceLaw {I : Type} [DecidableEq I] (s : List I)
    (A H B C : ConeForm I) (a b : Int)
    (h : ∀ i ∈ s, ∀ j ∈ s, H.pair (coneUnit i) (coneUnit j) =
      a*B.pair (coneUnit i) (coneUnit j) +
      b*C.pair (coneUnit i) (coneUnit j)) :
    coneTrace s A H = a*coneTrace s A B + b*coneTrace s A C := by
  unfold coneTrace
  apply coneSumLaw
  intro i hi
  apply coneSumLaw
  intro j hj
  rw [h i hi j hj]
  grind

/-!
# 12. Testing positivity by a trace pairing

One representation of a linear objective supplies a whole symmetric table B and asks for its trace pairing with an unknown A. A verifier might know how to test A on individual vectors yet be unable to evaluate the sign of the objective at a glance. We will connect the two interfaces. In particular the conclusion will cover objectives for which the only certificate supplied is the mathematical condition that B itself is PSD.

Assume a duplicate-free enumeration s of all coordinate indices. For a row f let v denote the vector of its readings on the coordinate units. The outer product associated to f has entries v(i)v(j). The task is first to pair this table with A, then to sum over a Gram list. For a trace of zero we will recover information about every row in that list.

## An outer product as a query

We use the row expansion twice. Treat the column index j as the inner sum. The vector v need not have any special relation to the coefficients of A. We will later want the freedom to choose v as a particular direction in which the PSD condition is in question.
-/

def coneCoeffs {I : Type} [DecidableEq I] (f : ConeRow I) :=
  fun i => f.read (coneUnit i)

/-!

**Lemma 12.1 · Evaluate an outer product objective.** For the complete enumeration s without repetitions, pairing A with the outer product of f equals Q for A at the coefficient vector v of f.

**Proof.** In row i the entry product is A(e(i),e(j))v(i)v(j). Sum over j and pull out v(i) by linearity. The remaining sum is A(e(i),v) by the coordinate expansion of the row at e(i). By symmetry the row sum is A(v,e(i))v(i). The sum over i is therefore A(v,v) by the expansion of the row at v.
-/

theorem coneTraceAtom {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A : ConeForm I) (f : ConeRow I) :
    coneTrace s A (coneAtom f) = coneQ A (coneCoeffs f) := by
  let v := coneCoeffs f
  have entry (x : ConeVec I) :
      A.pair x v =
      coneSum s (fun j => A.pair x (coneUnit j)*v j) :=
    coneRowExpand s n all (coneProbe A x) v
  have row (i : I) :
      coneSum s (fun j => A.pair (coneUnit i) (coneUnit j) *
        (coneAtom f).pair (coneUnit i) (coneUnit j)) =
      A.pair v (coneUnit i)*v i := by
    rw [A.symm v, entry]
    let g := fun j => A.pair (coneUnit i) (coneUnit j)*v j
    have t := coneSumLaw s
      (fun j => A.pair (coneUnit i) (coneUnit j)*(v i*v j))
      g g (v i) 0 (by intro j _; unfold g; grind)
    rw [Int.zero_mul, Int.add_zero, Int.mul_comm (v i)] at t
    exact t
  unfold coneTrace
  simp only [row]
  exact (entry v).symm

/-!
## Orthogonality as a family of kernel constraints

The PSD hypothesis now enters on the left table A. Calling a pair orthogonal will mean that its trace pairing vanishes. To avoid any ambiguity about the role of the scale, first put an unscaled Gram list on the right. Imagine a diagnostic returning, along with a zero objective value, a list of directions that must be silent for A.

**Exercise 12.2 · The Gram trace.** With a complete duplicate-free enumeration and A PSD, its trace pairing with any Gram form is nonnegative. The pairing vanishes exactly when every listed row has its coefficient vector in the kernel of A.

**Solution.** The empty Gram form has zero entries, giving zero trace by the linear accounting rule with two zero multipliers. On inserting a row, linear accounting writes the new trace as the old trace plus the energy at the new coefficient vector by Lemma 12.1. Both terms are nonnegative. Their sum vanishes exactly when the old trace is zero and this new energy is zero. Use induction for the former condition and the kernel test for the latter.
-/

theorem coneTraceGram {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A : ConeForm I) (h : ConePSD A) (fs : List (ConeRow I)) :
    0 ≤ coneTrace s A (coneGram fs) ∧
    (coneTrace s A (coneGram fs) = 0 ↔
      ∀ f ∈ fs, ConeKernel A (coneCoeffs f)) := by
  induction fs with
  | nil =>
    have t := coneTraceLaw s A (coneGram []) A A 0 0
      (by intro i _ j _; simp [coneGram, coneZero])
    simp [t]
  | cons f fs ih =>
    have t := coneTraceLaw s A (coneGram (f :: fs))
      (coneAtom f) (coneGram fs) 1 1 (by intro i _ j _; rfl)
    rw [coneTraceAtom s n all, Int.one_mul, Int.one_mul] at t
    rw [t, List.forall_mem_cons, ← coneNull A h, ← ih.2]
    have p := h (coneCoeffs f)
    omega

/-!

**Proposition 12.3 · A supplied witness for complementarity.** Suppose s is complete without repetitions and A is PSD. Let a positive k and a list of rows represent kB by the full Gram pairing identity. The trace pairing of A and B is nonnegative and is zero precisely when all these coefficient vectors lie in the kernel of A.

**Proof.** Linear accounting identifies the Gram trace with k times the trace in question. The preceding exercise makes the product nonnegative and characterizes its vanishing. Cancel the positive multiplier for the inequality and use its nonvanishing for the equality.
-/

theorem coneComplement {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s)
    (A B : ConeForm I) (h : ConePSD A) (k : Int) (p : 0 < k)
    (fs : List (ConeRow I))
    (e : ∀ x y, (coneGram fs).pair x y = k*B.pair x y) :
    0 ≤ coneTrace s A B ∧
    (coneTrace s A B = 0 ↔
      ∀ f ∈ fs, ConeKernel A (coneCoeffs f)) := by
  have t := coneTraceLaw s A (coneGram fs) B B k 0
    (by intro i _ j _; simp [e])
  rw [Int.zero_mul, Int.add_zero] at t
  have r := coneTraceGram s n all A h fs
  rw [t] at r
  constructor
  · apply Int.le_of_mul_le_mul_left _ p
    rw [Int.mul_zero]
    exact r.1
  · rw [← r.2, Int.mul_eq_zero]
    omega

/-!
## Self-duality on the integer model

The set of forms whose trace pairing with every PSD form is nonnegative is the dual class in our model. The following test uses this definition entirely within the given integer space. In particular the theorem concerns pairings of integer forms and makes no assertion about an arbitrary continuous functional on a space of real matrices.

**Exercise 12.4 · Identify the dual class.** On a complete duplicate-free enumeration, show that A is PSD if and only if the trace pairing of A with B is nonnegative for every PSD form B.

**Solution.** If A is PSD take a scaled Gram certificate for B by Exercise 9.4 and apply Proposition 12.3. Conversely, for an arbitrary vector x take the dot sensor of x. Its coefficient vector is x by the unit reading formula and completeness of the enumeration. Its outer product is PSD. The assumed nonnegative trace on that product is Q(x) by Lemma 12.1, as required.
-/

theorem coneSelfDual {I : Type} [DecidableEq I] (s : List I)
    (n : s.Nodup) (all : ∀ i, i ∈ s) (A : ConeForm I) :
    ConePSD A ↔ ∀ B, ConePSD B → 0 ≤ coneTrace s A B := by
  constructor
  · intro h B hb
    obtain ⟨k,fs,p,e⟩ := (coneGramIff B s all).mp hb
    exact (coneComplement s n all A B h k p fs e).1
  · intro d x
    have t := d _ (coneSquare (coneDot s x)).2
    have v : coneCoeffs (coneDot s x) = x := by
      funext i
      rw [coneCoeffs, coneDotUnit s n, ite_eq_left (all i)]
    rw [coneTraceAtom s n all, v] at t
    exact t

/-!
# 13. The shadow of a two-coordinate cone

An engineer reports the first diagonal entry a and the interaction b of a table, leaving the second diagonal c internal to the solver. A reviewer must decide whether the two reported numbers are possible. The hidden coordinate is free to be very large. We seek the projection of the feasible set to the two reported coordinates.

**Figure 13 · The missing vertical boundary.** Horizontal coordinate a and vertical coordinate b. Sample visible pairs have positive a. On the vertical line only the origin is visible.

Write Visible(a,b) when some integer c makes the symmetric table with rows (a,b) and (b,c) PSD. This chapter uses the literal integer projection. In Chapter 14 we will introduce a positive common scale for the entire table. The distinction matters when interpreting questions of approximation. In both settings the interaction b is reported once, as a coordinate of a pair. A linear measurement of this pair therefore has the form ua+vb.

## Two pivot regimes

The positive and zero pivot branches of the Schur argument lead to two distinct completion questions. At zero we must check whether the interaction is permissible at all. At a positive pivot a generous completion is enough to answer a question about existence. A design with a limit on c would require more information.
-/

def ConeVisible (a b : Int) := ∃ c, ConePSD (coneTwo a b c)

/-!

**Lemma 13.1 · A hidden diagonal cannot repair a zero pivot.** The pair (0,b) is visible if and only if b is zero.

**Proof.** Any completion requires b² ≤ 0 times c, so b² = 0 and hence b = 0. Conversely the all-zero table passes the diagonal and minor tests.
-/

theorem coneVertical (b : Int) : ConeVisible 0 b ↔ b = 0 := by
  constructor
  · rintro ⟨c,h⟩
    have m := (coneNecessary 0 b c h).2.2
    rw [Int.zero_mul] at m
    have p := Int.sq_nonneg b
    have t : b*b = 0 := by
      rw [show b*b = b^2 by grind]
      omega
    exact (Int.mul_eq_zero.mp t).elim id id
  · intro h
    refine ⟨0, ?_⟩
    rw [h, coneBinary]
    decide

/-!

**Exercise 13.2 · A uniform completion formula.** For every positive integer a and any b prove that c = b² always gives a valid completion.

**Solution.** The diagonal conditions hold by hypothesis and nonnegativity of squares. Since a is an integer it is at least one. Multiply this comparison by b² to obtain b² ≤ ab², the remaining minor test.
-/

theorem coneFill (a b : Int) (h : 0 < a) :
    ConePSD (coneTwo a b (b^2)) := by
  have p := Int.sq_nonneg b
  have t := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) p
  rw [coneBinary]
  exact ⟨by omega, p, by omega⟩

/-!
## An exact projection and a test by inequalities

The two branches can now be assembled into a description with no hidden variable. It is tempting to expect a family of ordinary homogeneous linear inequalities in the visible coordinates to be just as effective. We can analyze that proposal by determining every integer linear measurement that is nonnegative on the projection.

For broader context, the paper by Pataki on badly behaved semidefinite programs asks how to recognize failures of familiar optimization conclusions from the matrix data. When comparing a projection in that work with the example here, keep track of which variables are reported and which may be adjusted in a completion. Our task concerns the small table defined explicitly in this chapter.

**Theorem 13.3 · Eliminate the hidden variable.** The pair (a,b) is visible precisely when a is positive or both entries are zero.

**Proof.** Visibility implies a ≥ 0 by the first diagonal condition. In the equality case Lemma 13.1 forces b = 0. Conversely the positive case is covered by the square completion in Exercise 13.2. At the origin apply the zero-pivot characterization.
-/

theorem coneProjection (a b : Int) :
    ConeVisible a b ↔ 0 < a ∨ (a = 0 ∧ b = 0) := by
  constructor
  · intro h
    by_cases e : a = 0
    · subst a
      exact Or.inr ⟨rfl, (coneVertical b).mp h⟩
    · obtain ⟨c,hc⟩ := h
      have p := (coneNecessary a b c hc).1
      exact Or.inl (by omega)
  · rintro (h | ⟨e,t⟩)
    · exact ⟨_, coneFill a b h⟩
    · rw [e]
      exact (coneVertical b).mpr t

/-!
Consider the measurement ua+vb with integer coefficients. If it is required to be nonnegative on all visible pairs, the test at (1,0) already restricts u. Finding a restriction on v requires exploiting that b can take either sign even at a fixed positive a. The following problem asks about every permitted choice of the two coefficients, without choosing a finite menu of measurements in advance.

**Exercise 13.4 · Which linear inequalities survive?** Show that ua+vb is nonnegative for every visible pair if and only if u ≥ 0 and v = 0.

**Solution.** At (1,0) obtain u ≥ 0. If v is nonzero then v² ≥ 1. Choose the visible pair (1,−v(u+1)). Its measurement u−v²(u+1) is at most −1, a contradiction. Conversely the stated coefficient conditions reduce the measurement to ua, which is nonnegative since a is nonnegative for every visible pair.
-/

theorem coneVisibleDual (u v : Int) :
    (∀ a b, ConeVisible a b → 0 ≤ u*a+v*b) ↔
    0 ≤ u ∧ v = 0 := by
  constructor
  · intro h
    have x (b : Int) : ConeVisible 1 b :=
      ⟨_, coneFill 1 b (by decide)⟩
    have p : 0 ≤ u := by simpa using h 1 0 (x 0)
    refine ⟨p, ?_⟩
    apply Decidable.byContradiction
    intro g
    have t : 1 ≤ v^2 := by
      have r := Int.sq_nonneg v
      have e : v^2 ≠ 0 := by
        rw [show v^2 = v*v by grind]
        intro z
        exact g ((Int.mul_eq_zero.mp z).elim id id)
      omega
    have q := Int.mul_le_mul_of_nonneg_right t
      (show 0 ≤ u+1 by omega)
    have bad := h 1 (-(v*(u+1))) (x _)
    grind
  · rintro ⟨hu,hv⟩ a b h
    have p := (coneProjection a b).mp h
    rw [hv, Int.zero_mul, Int.add_zero]
    exact Int.mul_nonneg hu (by omega)

/-!
# 14. Infeasible at every scale

A requested device has reported data (0,1). Suppose an auditor tries to refute feasibility using one homogeneous inequality known to hold for every possible pair. Alternatively the auditor might examine the zero-pivot row directly. We will compare these approaches, then give a quantitative description of the size of a nearby completion. The distinction between exact feasibility and a residual of one unit in a large common denominator is the central issue.

Take a positive integer D. A table with stored entries a,b,c is reported in units of one over D. A certificate in this chapter means precisely the PSD test on the integer numerator table. Thus the target data correspond to stored entries a = 0 and b = D. A nearby trial will have a = 1 and b = D instead. Its discrepancy in the first reported coordinate is one unit of the grid. If a tolerance is specified as one over a positive integer N, the strict comparison for this discrepancy is D > N.

## A failure of strict separation

The projections in this example are closely related to the topic of the paper by Pataki and Touzov on weakly infeasible semidefinite programs. For a different approach to certificates see Liu and Pataki on elementary reformulations. The results here are entirely arithmetic. We use the term weak infeasibility for this example in the specific sense that exact target data at every scale are impossible but arbitrarily fine scaled trials with the specified one-unit discrepancy exist. The problem does not ask for a topological statement about every projection.

**Proposition 14.1 · The target passes all valid homogeneous tests.** At every positive integer scale D the pair (0,D) is invisible, meaning that it has no PSD completion. Nevertheless every homogeneous integer linear measurement nonnegative on the whole visible set takes value zero at (0,D).

**Proof.** By the zero-pivot lemma visibility would require D = 0. For the second assertion the classification of linear measurements forces the coefficient of the second coordinate to vanish. The first coordinate is already zero.
-/

theorem coneNoTest (D : Int) (p : 0 < D) :
    ¬ConeVisible 0 D ∧
    ∀ u v : Int, (∀ a b, ConeVisible a b → 0 ≤ u*a+v*b) →
      u*0 + v*D = 0 := by
  constructor
  · rw [coneVertical]
    omega
  · intro u v h
    have e := ((coneVisibleDual u v).mp h).2
    rw [e]
    simp

/-!
A solver asked to return approximate data can choose the denominator. An evaluator concerned about the accuracy of the visible pair can specify a minimum resolution in advance. We want the answer to hold no matter how large that request is. The following exercise keeps the exact rejection on the same scale as the approximate acceptance.

**Exercise 14.2 · Arbitrary precision.** Given any positive integer N, find a scale D greater than N and a hidden entry c such that the target (0,D) has no completion while (1,D) has a PSD completion with exactly that c.

**Solution.** Take D = N+1 and c = D². Apply the preceding rejection with this positive D. The positive pivot one permits the square completion for interaction D, giving the requested trial.
-/

theorem conePrecision (N : Int) (h : 0 < N) :
    ∃ D c : Int, N < D ∧ ¬ConeVisible 0 D ∧
      ConePSD (coneTwo 1 D c) := by
  refine ⟨N+1, (N+1)^2, by omega, ?_, ?_⟩
  · exact (coneNoTest _ (by omega)).1
  · exact coneFill _ _ (by decide)

/-!
## A bound on the cost of an approximation

The square completion is large. How much of that size is forced by the visible data? An upper bound on the hidden diagonal is a natural engineering constraint. An analysis looking only at the residual on the exposed coordinates can inadvertently rely on unbounded freedom internally.

We keep the interaction at D and allow the first diagonal to be a general nonnegative integer a. The condition c ≤ LD corresponds to a hidden entry of at most L in displayed units. For data with a common scale, a comparison of D with aL would bound how far the first coordinate can be reduced while that cap stays fixed.

**Theorem 14.3 · A cap on the hidden diagonal.** Suppose D is positive and the table with entries a,D,c is PSD. If c ≤ LD for an integer L then D ≤ aL.

**Proof.** The diagonal test gives a ≥ 0 and the minor condition gives D² ≤ ac. Multiply the cap by a to obtain ac ≤ aLD. Compare D² with aLD and cancel the positive D.
-/

theorem coneEscape (D a c L : Int) (p : 0 < D)
    (h : ConePSD (coneTwo a D c)) (cap : c ≤ L*D) :
    D ≤ a*L := by
  obtain ⟨ha,_,m⟩ := coneNecessary a D c h
  have t := Int.mul_le_mul_of_nonneg_left cap ha
  apply Int.le_of_mul_le_mul_left _ p
  grind

/-!
For a = 1 this comparison suggests measuring the best possible hidden cap in units of D itself. To see whether the obstruction is exact we have to answer both directions of a feasibility question. A numerical witness with a larger cap would not determine the threshold. The next problem locates the boundary for every positive denominator and every proposed integer cap.

**Exercise 14.4 · The exact threshold.** For D positive, a completion with entries 1,D,c and c ≤ LD exists if and only if D ≤ L.

**Solution.** Apply the cap theorem with first entry one to any such completion. For the converse choose c = D². The square completion passes the PSD test and multiplying D ≤ L by the positive D proves the cap. Thus the same construction supplies both an approximate trial and an optimal cap in this model.
-/

theorem coneThreshold (D L : Int) (p : 0 < D) :
    (∃ c, ConePSD (coneTwo 1 D c) ∧ c ≤ L*D) ↔ D ≤ L := by
  constructor
  · rintro ⟨c,h,t⟩
    simpa using coneEscape D 1 c L p h t
  · intro h
    refine ⟨D^2, coneFill _ _ (by decide), ?_⟩
    have t := Int.mul_le_mul_of_nonneg_right h (by omega : 0 ≤ D)
    grind

/-!
# 15. A chain of hidden completions

A sequence of design teams hands off a single integer from one PSD constraint to the next. Every team uses the same first diagonal a. At stage j the incoming number x(j) is the interaction and the outgoing number x(j+1) is the second diagonal. The last team must obey a storage cap on its outgoing number. What terminal capacity is needed if the reported first diagonal is extremely small compared with the initial interaction?

**Figure 15 · Repeated unit pivots.** Beginning at two and taking the least permitted next entry gives four and then sixteen. Each block uses the preceding output as its interaction.

This example couples constraints through a shared entry. We can regard the intermediate numbers as hidden variables of a semidefinite feasibility problem. Each block is affine in the entries being chosen. We never impose a nonlinear equality on a solver. The nonlinearity will appear in the analysis of which completions are possible. The distinction is important when trying to judge the scale of a solution from the size of the coefficients in the input problem.

## From a block to a recurrence

A chain of length n tests the blocks at j from zero through n−1. We specify x as an integer function on the natural numbers and test only that finite prefix. This spares us a convention for extending a finite vector when a block asks for its successor coordinate. Fix a positive pivot a. The elementary test in Chapter 6 gives a lower bound on a times the next entry by the square of the present one. We will track growth on instances whose first interaction is at least ak for some nonnegative integer k.

Define the sequence T(k,j) by raising k to the natural exponent two raised to j. It is useful to have the closed formula visible and nevertheless work with a one-step recurrence. In particular the formula distinguishes doubling a stored number from doubling its exponent.
-/

def ConeChain (a : Int) (x : Nat → Int) (n : Nat) :=
  ∀ j, j < n → ConePSD (coneTwo a (x j) (x (j+1)))

def coneTower (k : Int) (j : Nat) := k^((2 : Nat)^j)

/-!

**Exercise 15.1 · Account for the exponent.** For every integer k, prove that T(k,0) equals k and T(k,j+1) equals the square of T(k,j) for every natural j.

**Solution.** At zero the exponent is one. At the next stage the exponent is the previous exponent times two. Raising k to that product is the same as raising the previous power to two. This argument does not assume k positive.
-/

theorem coneTowerStep (k : Int) (j : Nat) :
    coneTower k 0 = k ∧ coneTower k (j+1) = (coneTower k j)^2 := by
  unfold coneTower
  constructor
  · rw [Nat.pow_zero, Int.pow_one]
  · rw [Nat.pow_succ, Int.pow_mul]

/-!
## A lower bound that applies to every completion

A program may choose additional slack at an early stage in the hope of using less storage later. We must therefore avoid assuming equality in the minor constraints when deriving a lower bound. The proof will only need the sign of each current lower bound and the minor comparison in the next block.

**Theorem 15.2 · Propagation of compulsory size.** Let a be positive, k nonnegative and x(0) at least ak. If x satisfies a chain of length n, then x(n) is at least a T(k,n).

**Proof.** At length zero this is the initial inequality. For a chain of length n+1 apply induction to its prefix of length n. The lower bound a T(k,n) is nonnegative. Square the comparison with x(n) and apply the minor test on the last block. This gives a²T(k,n)² ≤ x(n)² ≤ a x(n+1). Replace the squared power by the next power and cancel the positive a.
-/

theorem coneGrowth (a k : Int) (x : Nat → Int) (n : Nat)
    (p : 0 < a) (q : 0 ≤ k) (start : a*k ≤ x 0)
    (h : ConeChain a x n) :
    a*coneTower k n ≤ x n := by
  induction n with
  | zero =>
    rw [(coneTowerStep k 0).1]
    exact start
  | succ n ih =>
    have w := ih (fun j hj => h j (by omega))
    have z : 0 ≤ a*coneTower k n :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg q)
    have y := Int.mul_le_mul w w z (by omega)
    have r := (coneNecessary _ _ _ (h n (by omega))).2.2
    rw [(coneTowerStep k n).2]
    apply Int.le_of_mul_le_mul_left _ p
    grind

/-!
We now ask how much of this compulsory size can be attained simultaneously. Choosing every intermediate entry at the smallest value suggested by the recurrence might in principle produce a sign problem on another block. For the following construction it is possible to check both diagonals and the interaction on each block independently.

**Proposition 15.3 · A witness meeting every bound.** Suppose a and k are nonnegative integers. The sequence x(j) = a T(k,j) starts at ak and satisfies a chain of every prescribed finite length with pivot a.

**Proof.** The initial value follows from Exercise 15.1. On block j the first diagonal is nonnegative and the second diagonal is a times a square. The squared interaction is a²T(k,j)², exactly a times the second diagonal. Apply the sufficient direction of the binary test at each listed block. The validity statement includes a equal to zero.
-/

theorem coneGrowExact (a k : Int) (n : Nat)
    (p : 0 ≤ a) (q : 0 ≤ k) :
    let x := fun j => a*coneTower k j
    x 0 = a*k ∧ ConeChain a x n := by
  constructor
  · simp [(coneTowerStep k 0).1]
  · intro j _
    apply (coneBinary _ _ _).mpr
    refine ⟨p, Int.mul_nonneg p (Int.pow_nonneg q), ?_⟩
    change (a*coneTower k j)^2 ≤ a*(a*coneTower k (j+1))
    rw [(coneTowerStep k j).2]
    grind

/-!
## Return to the requested data

Report the pivot and the initial interaction in units of one over D as in Chapter 14. The target has numerator pair (0,D). A one-unit trial changes that pair to (1,D) everywhere the shared pivot appears. Let C be a proposed upper bound on the terminal numerator itself. We want an answer depending on D and the number of blocks, with no remaining quantifier over hidden variables in the test for C.

**Exercise 15.4 · A sharp family with an unattainable target.** Fix D positive and a chain of n+1 blocks. Show that no chain with zero pivot can start at D. With pivot one, show that a chain starting at D and ending at most C exists exactly when D raised to the exponent two raised to n+1 is at most C.

**Solution.** The first block of an exact chain would make (0,D) visible. This is impossible by the target test of Chapter 14. For pivot one apply the growth theorem with k = D to any proposed completion. Its terminal entry must meet the claimed power bound. Conversely use the witness of Proposition 15.3 at a = 1 and k = D. It starts at D and attains that terminal power, so any cap at least as large suffices.
-/

theorem coneChainLimit (D C : Int) (n : Nat) (p : 0 < D) :
    (¬∃ x, x 0 = D ∧ ConeChain 0 x (n+1)) ∧
    ((∃ x, x 0 = D ∧ ConeChain 1 x (n+1) ∧ x (n+1) ≤ C) ↔
      coneTower D (n+1) ≤ C) := by
  constructor
  · rintro ⟨x,e,h⟩
    have z := h 0 (by omega)
    rw [e] at z
    exact (coneNoTest D p).1 ⟨_,z⟩
  · constructor
    · rintro ⟨x,e,h,t⟩
      have u := coneGrowth 1 D x (n+1) (by decide) (by omega)
        (by omega) h
      omega
    · intro t
      have u := coneGrowExact 1 D (n+1) (by decide) (by omega)
      refine ⟨fun j => 1*coneTower D j, ?_, u.2, ?_⟩
      · simpa using u.1
      · simpa using t

/-!
# 16. What a dual certificate must measure

A solver returns a matrix and a proposed upper bound. The original problem asks for a maximum, so a good feasible matrix alone can leave a large question unanswered. How could a reviewer check that every feasible matrix has value at most the reported number? We will develop a certificate in which the reviewer performs exact arithmetic on the data of the problem, a list of multipliers and a decomposition of one matrix.

## A convention for symmetric data

Use a type I for the names of the rows and columns. A matrix A supplies an integer Aᵢⱼ for every pair of names. The pairing ⟨A,X⟩ is the sum of Aᵢⱼ Xᵢⱼ over both indices in a fixed finite list J. List membership governs which coordinates are examined. The intended instance of a matrix program uses a list of distinct names covering the desired coordinates once each. The identities below also allow omissions and repetitions.

This is the entrywise trace pairing, with both orders of a pair of distinct coordinates included. We will keep this convention even in small examples where symmetric matrices are recorded by their upper triangles. A coefficient on an off-diagonal entry must be interpreted with care when translating between a scalar equation and a matrix equation.

Use integer data throughout this part. A common positive scale can be carried as an extra input when needed. The statements will include the scale in the comparisons, so verification requires no floating point tolerance. We first need an operation that adds a multiple of one matrix to another.
-/

abbrev SdMat (I : Type) := I → I → Int

def sdSum {I : Type} : List I → (I → Int) → Int
  | [], _ => 0
  | i :: J, f => f i + sdSum J f

def sdPair {I : Type} (J : List I) (A X : SdMat I) :=
  sdSum J (fun i => sdSum J (fun j => A i j * X i j))

def sdMix {I : Type} (a : Int) (A B : SdMat I) : SdMat I :=
  fun i j => a * A i j + B i j

/-!
## One coordinate list at a time

The sum appearing inside a pairing ranges over a single list. Isolating that operation will let us apply the same linearity argument to columns, rows and eventually the constraints of the program.

**Lemma 16.1 · One linear combination.** For every integer a and functions f and g on the names, the sum over J of af + g is a times the sum of f plus the sum of g.

**Proof.** For the empty list both sides vanish. With a first entry i, split off afᵢ + gᵢ. Use the identity on the tail and distribute a over the sum for f. The resulting terms agree after reordering additions.
-/

theorem sdCollect {I : Type} (J : List I) (a : Int)
    (f g : I → Int) :
    sdSum J (fun i => a * f i + g i) =
      a * sdSum J f + sdSum J g := by
  induction J with
  | nil => simp [sdSum]
  | cons i J ih =>
    simp only [sdSum, ih]
    grind only

/-!
## Charging an objective to a different matrix

**Proposition 16.2 · Linearity in the measuring matrix.** For all A, B and X and any integer a, one has ⟨aA + B,X⟩ = a⟨A,X⟩ + ⟨B,X⟩.

**Proof.** In the summand for i,j distribute the product with Xᵢⱼ. First collect the scaled and unscaled terms in row i by Lemma 16.1. This gives a linear combination of two row sums. Apply the lemma again to the outer sum.
-/

theorem sdLeft {I : Type} (J : List I) (a : Int)
    (A B X : SdMat I) :
    sdPair J (sdMix a A B) X =
      a * sdPair J A X + sdPair J B X := by
  unfold sdPair sdMix
  simp only [Int.add_mul, Int.mul_assoc, sdCollect]

/-!
The program will use this identity in two places. A weighted combination of side conditions becomes a single measuring matrix. Subtracting a scaled objective matrix from that combination then leaves a slack matrix. All signs are part of the certificate. In particular the scalar in the lemma need not be positive.

**Exercise 16.3 · Reversing the roles.** Show that ⟨A,X⟩ = ⟨X,A⟩ without a symmetry assumption on either input.

**Solution.** At each ordered pair commute the two integer factors. The lists of row and column indices are unchanged, so both nested sums agree term by term.
-/

theorem sdSwap {I : Type} (J : List I) (A X : SdMat I) :
    sdPair J A X = sdPair J X A := by
  have h (i j : I) : A i j * X i j = X i j * A i j :=
    Int.mul_comm _ _
  unfold sdPair
  simp only [h]

/-!
## Moving the candidate

A feasible starting matrix may suggest a direction in which to search. If a report claims that moving by arbitrarily many positive steps preserves the constraints, we will need a formula with the candidate varying in the second argument.

**Exercise 16.4 · A line of candidates.** Given any direction D and starting point X, express ⟨A,tD + X⟩ as t⟨A,D⟩ + ⟨A,X⟩ for every integer t.

**Solution.** Exchange the arguments in the pairing. Apply Proposition 16.2 to the resulting first argument, then exchange the two arguments in each term separately.
-/

theorem sdRight {I : Type} (J : List I) (t : Int)
    (A D X : SdMat I) :
    sdPair J A (sdMix t D X) =
      t * sdPair J A D + sdPair J A X := by
  rw [sdSwap, sdLeft, sdSwap J D A, sdSwap J X A]

/-!
# 17. A slack matrix presented by factors

A dual certificate might ask us to accept a matrix S as positive semidefinite. One way to make the check constructive is to supply a decomposition into outer products with nonnegative weights. Why would that give information about an unknown feasible matrix X? The point is that an outer product is exactly the measuring matrix for a quadratic test on X.

**Figure 17 · An explicit factor.** The factor gives rows whose outer products form the slack. Testing their sum can be reduced to individual nonnegative quadratic readings.

## Two different inputs to the verifier

Write R(u) for the matrix with entries uᵢuⱼ. In these chapters a positive semidefinite kernel, abbreviated PSD, is a symmetric integer matrix X satisfying ⟨R(u),X⟩ ≥ 0 on every finite coordinate list and every integer vector u. A finite problem can take I itself to be a finite type. The formulation with arbitrary lists will also allow us to inspect a few coordinates of a larger instance.

A factor certificate for S is inductive. A single R(u) is admissible. From certificates for A and B and a nonnegative integer a, build a certificate for aA + B. This grammar is deliberately a sufficient test. No representation theorem about all PSD matrices is assumed. In particular a solver that cannot supply such factors has left that part of the verification open.
-/

def sdAtom {I : Type} (u : I → Int) : SdMat I :=
  fun i j => u i * u j

def SdPSD {I : Type} (X : SdMat I) : Prop :=
  (∀ i j, X i j = X j i) ∧
  ∀ J u, 0 ≤ sdPair J (sdAtom u) X

inductive SdFactors {I : Type} : SdMat I → Prop where
  | atom (u : I → Int) : SdFactors (sdAtom u)
  | mix {A B : SdMat I} (a : Int) (h : 0 ≤ a)
      (l : SdFactors A) (r : SdFactors B) :
      SdFactors (sdMix a A B)

/-!
## The quadratic test for an atom

**Lemma 17.1 · Extracting a common multiplier.** For every integer c and function f, summing c times f over J gives c times the sum of f.

**Proof.** For the empty list the sum and the scaled sum are zero. Remove the head term of a nonempty list, pull the multiplier from the tail by induction and distribute c on the right.
-/

theorem sdExtract {I : Type} (J : List I) (c : Int)
    (f : I → Int) :
    sdSum J (fun i => c * f i) = c * sdSum J f := by
  induction J with
  | nil => simp [sdSum]
  | cons i J ih =>
    simp only [sdSum, ih, Int.mul_add]

/-!

**Proposition 17.2 · Outer products pass every test.** For any vector v the matrix R(v) is PSD.

**Proof.** Symmetry follows by commuting the two entries of v. On a test list J and test vector u put fᵢ = uᵢvᵢ. The ordered-pair summand factors as fᵢ fⱼ. Pull fᵢ out of the inner sum, commute the factors in the resulting row product, then pull the common sum out of the outer sum. The result is the square of the sum of f. Its sign is nonnegative whether the sum is positive or negative.
-/

theorem sdAtomPSD {I : Type} (v : I → Int) :
    SdPSD (sdAtom v) := by
  refine ⟨fun i j => Int.mul_comm _ _, ?_⟩
  intro J u
  let f := fun i => u i * v i
  have k (i j : I) :
      sdAtom u i j * sdAtom v i j = f i * f j := by
    unfold sdAtom f
    ac_rfl
  have b (i : I) :
      f i * sdSum J f = sdSum J f * f i := Int.mul_comm _ _
  unfold sdPair
  simp only [k, sdExtract, b]
  by_cases z : 0 ≤ sdSum J f
  · exact Int.mul_nonneg z z
  · rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg (by omega) (by omega)

/-!
## Building a cone and using a certificate

**Exercise 17.3 · Motion along a PSD direction.** Given PSD matrices D and X and a nonnegative integer t, show that tD + X is PSD.

**Solution.** Symmetry is inherited entry by entry. For an arbitrary quadratic test, split the second argument by the line identity of Chapter 16. The contribution of D is multiplied by a nonnegative integer and the contribution of X is nonnegative. Their sum is nonnegative.
-/

theorem sdCone {I : Type} {D X : SdMat I} (t : Int)
    (a : 0 ≤ t) (d : SdPSD D) (x : SdPSD X) :
    SdPSD (sdMix t D X) := by
  constructor
  · intro i j
    unfold sdMix
    rw [d.1 i j, x.1 i j]
  intro J u
  rw [sdRight]
  exact Int.add_nonneg (Int.mul_nonneg a (d.2 J u)) (x.2 J u)

/-!

**Exercise 17.4 · The sign used by duality.** If S has a factor certificate and X is PSD, prove ⟨S,X⟩ ≥ 0 for any coordinate list J.

**Solution.** Induct on the supplied certificate. At a single outer product the assertion is a defining test on X. At a combination node use linearity in the measuring matrix. Both child pairings are nonnegative by induction and the left coefficient is nonnegative by construction.
-/

theorem sdSafe {I : Type} (J : List I) {S X : SdMat I}
    (f : SdFactors S) (x : SdPSD X) : 0 ≤ sdPair J S X := by
  induction f with
  | atom u => exact x.2 J u
  | mix a h _ _ l r =>
    rw [sdLeft]
    exact Int.add_nonneg (Int.mul_nonneg h l) r

/-!
# 18. Combining equations and upper bounds

Consider a matrix design problem with a mixture of exact calibration conditions and resource limits. A reviewer must keep track of which side conditions can be subtracted during the proof of an upper bound. Multiplying an exact equation by a negative number is useful. Doing the same to an upper bound changes its direction.

## A program and its row data

Write P for a table indexed by row names k of type K. Each row gives a measuring matrix Aₖ, a right-hand side bₖ and a flag indicating an equality. The program reads rows in a list L. On every row require ⟨Aₖ,X⟩ ≤ bₖ, and on flagged rows require equality as well. Feasibility means these conditions together with X PSD. The objective to be maximized will be given separately.

A multiplier assignment y is admissible if yₖ ≥ 0 on the unflagged rows of L. Charge each row yₖ times its unused allowance bₖ − ⟨Aₖ,X⟩. A charge is always computed from the actual candidate X. The total price on the right sides, in contrast, requires only the table and y.
-/

structure SdData (I K : Type) where
  A : K → SdMat I
  b : K → Int
  equal : K → Bool

section

variable {I K : Type}

def SdFit (P : SdData I K) (J : List I) (L : List K)
    (X : SdMat I) : Prop :=
  SdPSD X ∧ ∀ k ∈ L,
    sdPair J (P.A k) X ≤ P.b k ∧
    (P.equal k = true → sdPair J (P.A k) X = P.b k)

def SdSigns (P : SdData I K) (L : List K)
    (y : K → Int) : Prop :=
  ∀ k ∈ L, P.equal k = false → 0 ≤ y k

def sdFee (P : SdData I K) (J : List I) (y : K → Int)
    (X : SdMat I) (k : K) :=
  y k * (P.b k - sdPair J (P.A k) X)

def sdPrice (P : SdData I K) (L : List K) (y : K → Int) :=
  sdSum L (fun k => y k * P.b k)

/-!

**Lemma 18.1 · The sign of a charge.** Given a feasible X and admissible y, every row occurring in L has a nonnegative charge.

**Proof.** Split on the equality flag. With an unflagged row both the multiplier and the unused allowance are nonnegative. With a flagged row the allowance vanishes, so the product is zero regardless of the multiplier.
-/

theorem sdRow {P : SdData I K} {J : List I} {L : List K}
    {X : SdMat I} {y : K → Int}
    (x : SdFit P J L X) (s : SdSigns P L y)
    (k : K) (h : k ∈ L) : 0 ≤ sdFee P J y X k := by
  unfold sdFee
  have u := x.2 k h
  cases b : P.equal k with
  | false => exact Int.mul_nonneg (s k h b) (by omega)
  | true => simp [u.2 b]

/-!
## When can an entire list have zero cost?

The next fact will also apply when inspecting edge contributions in a graph. It is important to require the sign on every occurrence. If a negative contribution were possible, looking at the total would allow cancellation to hide an expensive row.

**Lemma 18.2 · Zero total.** For any integer function f nonnegative on L, the sum over L is nonnegative, and it vanishes exactly when f vanishes at every name in L.

**Proof.** For an empty list the sum vanishes and the pointwise test is vacuous. Add a head to the list. Its value and the tail sum are nonnegative. Their sum is zero exactly when both are zero. Apply the inductive equivalence on the tail and split membership into the head and tail cases.
-/

theorem sdTotal (L : List K) (f : K → Int)
    (h : ∀ k ∈ L, 0 ≤ f k) :
    0 ≤ sdSum L f ∧
    (sdSum L f = 0 ↔ ∀ k ∈ L, f k = 0) := by
  induction L with
  | nil => simp [sdSum]
  | cons i L ih =>
    have a := h i (by simp)
    rcases ih (fun k m => h k (List.mem_cons_of_mem _ m))
      with ⟨b,c⟩
    rw [sdSum]
    constructor
    · omega
    constructor
    · intro e k m
      rcases List.mem_cons.mp m with d | d
      · subst k
        omega
      · exact c.mp (by omega) k d
    · intro e
      have r := e i (by simp)
      have q := c.mpr (fun k m => e k (List.mem_cons_of_mem _ m))
      omega

/-!
## Assembling one matrix

Write B(y) for the sum of yₖ Aₖ over L. Build this sum from the zero matrix by the operation of Chapter 16. Duplicate rows contribute once per occurrence to the sum, to the charges and to the total price.
-/

def sdBlend (P : SdData I K) (y : K → Int) :
    List K → SdMat I
  | [] => fun _ _ => 0
  | k :: L => sdMix (y k) (P.A k) (sdBlend P y L)

/-!

**Exercise 18.3 · Contraction after assembly.** Show that ⟨B(y),X⟩ equals the sum of yₖ⟨Aₖ,X⟩ over L for every matrix X.

**Solution.** When L is empty, summing the zero entries over columns and then over rows gives zero. At a new head, apply linearity in the measuring matrix and the induction formula for the assembled tail.
-/

theorem sdCombine (P : SdData I K) (J : List I) (L : List K)
    (y : K → Int) (X : SdMat I) :
    sdPair J (sdBlend P y L) X =
      sdSum L (fun k => y k * sdPair J (P.A k) X) := by
  induction L with
  | nil =>
    have z : sdSum J (fun _ => 0) = 0 :=
      (sdTotal J _ (by simp)).2.mpr (by simp)
    simp [sdPair, sdBlend, sdSum, z]
  | cons k L ih => rw [sdBlend, sdLeft, ih, sdSum]

/-!

**Exercise 18.4 · A price identity.** For arbitrary multipliers and candidate, the total charge is the total price minus ⟨B(y),X⟩.

**Solution.** Replace the contraction by the sum from the previous exercise. On an empty list all three sums vanish. Each new row contributes yₖbₖ minus yₖ⟨Aₖ,X⟩ by distribution. Collect the two terms with the corresponding tail sums.
-/

theorem sdBill (P : SdData I K) (J : List I) (L : List K)
    (y : K → Int) (X : SdMat I) :
    sdSum L (sdFee P J y X) =
      sdPrice P L y - sdPair J (sdBlend P y L) X := by
  rw [sdCombine]
  unfold sdPrice
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [sdSum, ih]
    unfold sdFee
    grind only

/-!
# 19. Weak duality with an exact gap formula

The design team wants to maximize ⟨C,X⟩. Imagine a reviewer proposing a price of 37 over 5 as an upper bound. Checking an inequality with that number should not involve deciding how many decimal places to keep. The reviewer can submit integer multipliers, use the denominator 5 throughout the matrix calculation and compare the price numerator with five times the reported objective.

**Figure 19 · Parts of the gap.** The cleared price difference is accounted for by payments on the matrix side and on the scalar side.

## A maximization convention

Let q be a positive integer. A dual certificate consists of admissible integer multipliers y and a factor certificate for S = B(y) − qC. Its quoted price is the total right-side price divided by q. In formulas write p for the numerator and F(X) for ⟨C,X⟩. The integer gap is p − qF(X). Because our accepted slack language uses the factors of Chapter 17, every quantifier over dual certificates in the next chapters refers to that language.

The direction of subtraction matters. If the slack passes the sign test against X, we want the combined left sides of the constraints to dominate q times the candidate’s objective. The unused allowances must then carry us from the combined left sides to p.
-/

def sdSlack (P : SdData I K) (L : List K) (C : SdMat I)
    (y : K → Int) (q : Int) :=
  sdMix (-q) C (sdBlend P y L)

def SdDual (P : SdData I K) (L : List K) (C : SdMat I)
    (y : K → Int) (q : Int) : Prop :=
  0 < q ∧ SdSigns P L y ∧ SdFactors (sdSlack P L C y q)

variable {P : SdData I K} {J : List I} {L : List K}
variable {C X : SdMat I} {y : K → Int} {q : Int}

/-!

**Proposition 19.1 · The two parts of the gap.** For every candidate and multiplier assignment and any integer q, the gap p − qF(X) is the sum of the row charges plus ⟨S,X⟩.

**Proof.** By the price identity the total charge subtracts ⟨B(y),X⟩ from p. Expand the slack pairing by linearity to get −qF(X) + ⟨B(y),X⟩. The two appearances of the assembled matrix pairing cancel.
-/

theorem sdGap (P : SdData I K) (J : List I) (L : List K)
    (C X : SdMat I) (y : K → Int) (q : Int) :
    sdPrice P L y - q * sdPair J C X =
      sdSum L (sdFee P J y X) +
        sdPair J (sdSlack P L C y q) X := by
  rw [sdBill, sdSlack, sdLeft, Int.neg_mul]
  omega

/-!
## An upper bound for every candidate

**Theorem 19.2 · Weak duality.** Given a feasible X and a dual certificate at scale q, one has qF(X) ≤ p.

**Proof.** Every row charge is nonnegative by the sign rule, so their sum is nonnegative. The factor certificate for S gives ⟨S,X⟩ ≥ 0 by the PSD condition on X. Both terms in the gap identity have the required sign.
-/

theorem sdWeak (x : SdFit P J L X) (d : SdDual P L C y q) :
    q * sdPair J C X ≤ sdPrice P L y := by
  have r := (sdTotal L _ (sdRow x d.2.1)).1
  have b := sdSafe J d.2.2 x.1
  have a := sdGap P J L C X y q
  omega

/-!
The argument compares a single pair of feasible objects, and either one can be varied while keeping the other fixed. The proof supplies no method to find a matching pair. For instance, a submitted certificate might use an unnecessarily costly combination of constraints. To diagnose this possibility, inspect which terms are responsible for the gap.

**Exercise 19.3 · Complementarity as an equivalence.** For feasible X and a dual certificate, show that qF(X) = p exactly when the slack pairing vanishes and every listed charge is zero.

**Solution.** The total charge and the slack pairing are nonnegative. A zero gap forces each of these two terms to vanish. Use the pointwise equivalence of Lemma 18.2 on the total charge. Conversely, zero on every row forces a zero total, which together with a zero slack pairing gives equality by the gap identity.
-/

theorem sdComplement (x : SdFit P J L X)
    (d : SdDual P L C y q) :
    q * sdPair J C X = sdPrice P L y ↔
      sdPair J (sdSlack P L C y q) X = 0 ∧
      ∀ k ∈ L, sdFee P J y X k = 0 := by
  rcases sdTotal L _ (sdRow x d.2.1) with ⟨r,s⟩
  have b := sdSafe J d.2.2 x.1
  have a := sdGap P J L C X y q
  rw [← s]
  omega

/-!
## Checking active rows

A reviewer who sees a nonzero multiplier against a loose capacity constraint should be suspicious of a claim of exact equality. It suffices to find such a row. Computing all the other contributions can be deferred.

**Exercise 19.4 · One wasted multiplier.** For a feasible pair, suppose a listed row has a nonzero multiplier and its measurement is strictly below its right side. Prove qF(X) < p.

**Solution.** Weak duality gives the non-strict bound. Equality would force the charge of this row to vanish. The multiplier is nonzero, so its unused allowance would have to be zero by the integer zero product property. This contradicts the strict inequality at the row.
-/

theorem sdWaste (x : SdFit P J L X)
    (d : SdDual P L C y q) (k : K) (m : k ∈ L)
    (a : y k ≠ 0) (h : sdPair J (P.A k) X < P.b k) :
    q * sdPair J C X < sdPrice P L y := by
  have b := sdWeak x d
  have r : q * sdPair J C X ≠ sdPrice P L y := by
    intro e
    have z := ((sdComplement x d).mp e).2 k m
    unfold sdFee at z
    have u := (Int.mul_eq_zero.mp z).resolve_left a
    omega
  omega

/-!
# 20. Certifying optimality on both sides

An optimization report often contains a single word, optimal. There are several distinct statements a reviewer might hope to extract from it. One concerns all competing designs. Another concerns all competing upper bounds. A third asks which constraints must remain tight even after replacing the proposed design by another optimizer.

Write F for the objective measured by C, p for the price numerator and q for its positive denominator. A primal optimum here is a feasible matrix X such that F(Z) ≤ F(X) for every feasible Z in the integer model. A best dual certificate has the least quoted price among certificates in the accepted language. We will compare competing quotes p/q and d/r by cross multiplication with positive denominators.

## Matching prices

It is useful to treat the two optimality checks separately. The first one will reuse the submitted certificate on an arbitrary competitor. The second will use the submitted matrix as a witness against an arbitrary certificate. Neither check calls an optimization routine.
-/

def SdBest (P : SdData I K) (J : List I) (L : List K)
    (C X : SdMat I) : Prop :=
  SdFit P J L X ∧ ∀ Z, SdFit P J L Z →
    sdPair J C Z ≤ sdPair J C X

/-!

**Theorem 20.1 · A certified primal optimum.** Let X be feasible and suppose a dual certificate has zero slack pairing against X and zero charges on all listed rows. Then X is a primal optimum.

**Proof.** The zero conditions give qF(X) = p by complementarity. For an arbitrary feasible competitor Z, weak duality gives qF(Z) ≤ p. Substitute the matching value and cancel the positive integer q.
-/

theorem sdMax (x : SdFit P J L X) (d : SdDual P L C y q)
    (s : sdPair J (sdSlack P L C y q) X = 0)
    (h : ∀ k ∈ L, sdFee P J y X k = 0) :
    SdBest P J L C X := by
  have e := (sdComplement x d).mpr ⟨s,h⟩
  refine ⟨x, ?_⟩
  intro Z z
  apply Int.le_of_mul_le_mul_left _ d.1
  rw [e]
  exact sdWeak z d

/-!

**Proposition 20.2 · A least price across scales.** If X is feasible and matches a certificate with qF(X) = p, then for every other certificate with price numerator d and scale r one has rp ≤ qd.

**Proof.** The other certificate satisfies rF(X) ≤ d by weak duality. Multiply by q, which is positive. Replace p by qF(X) and reorder the integer factors to identify the required comparison.
-/

theorem sdMin (x : SdFit P J L X) (d : SdDual P L C y q)
    (e : q * sdPair J C X = sdPrice P L y)
    (v : K → Int) (r : Int) (b : SdDual P L C v r) :
    r * sdPrice P L y ≤ q * sdPrice P L v := by
  rw [← e, Int.mul_left_comm]
  exact Int.mul_le_mul_of_nonneg_left (sdWeak x b)
    (Int.le_of_lt d.1)

/-!
## A gap narrower than the objective spacing

Suppose a design office can install only whole units and the performance score is integer valued. How much precision does an upper bound need? A strict threshold is important. A certificate whose price reaches the very next integer does not exclude that integer by comparison alone.

**Exercise 20.3 · Stop before equality.** Assume the same feasibility and certificate conditions but replace matching by p < q(F(X) + 1). Prove that X is still a primal optimum in the integer model.

**Solution.** If a feasible Z improved the score, integrality would give F(X) + 1 ≤ F(Z). Multiply this by q and use weak duality at Z. The resulting inequality q(F(X) + 1) ≤ p contradicts the stopping condition.
-/

theorem sdSpacing (x : SdFit P J L X)
    (d : SdDual P L C y q)
    (e : sdPrice P L y < q * (sdPair J C X + 1)) :
    SdBest P J L C X := by
  refine ⟨x, ?_⟩
  intro Z z
  apply Classical.byContradiction
  intro a
  have h : sdPair J C X + 1 ≤ sdPair J C Z := by omega
  have u := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt d.1)
  have w := sdWeak z d
  omega

/-!
## Information shared by optimizers

Imagine two design teams submitting different optimal matrices. An auditor has a matching certificate for the first. Must the second saturate every constraint on which this certificate places nonzero weight? The distinction between exact matching and the integer stopping test matters here. We will require exact matching.

**Exercise 20.4 · An active set shared across optima.** Given feasible X with a matching dual certificate and any primal optimum Z, show that each listed row carrying a nonzero multiplier is tight at Z.

**Solution.** Optimality of Z compares its objective from below with F(X). Multiply by q. Weak duality at Z then forces qF(Z) = p. Apply complementarity at Z, select the desired row and use its nonzero multiplier to remove that factor from the zero charge.
-/

theorem sdActive (x : SdFit P J L X)
    (d : SdDual P L C y q)
    (e : q * sdPair J C X = sdPrice P L y)
    {Z : SdMat I} (z : SdBest P J L C Z)
    (k : K) (m : k ∈ L) (a : y k ≠ 0) :
    sdPair J (P.A k) Z = P.b k := by
  have l := Int.mul_le_mul_of_nonneg_left
    (z.2 X x) (Int.le_of_lt d.1)
  have r := sdWeak z.1 d
  have j : q * sdPair J C Z = sdPrice P L y := by omega
  have w := ((sdComplement z.1 d).mp j).2 k m
  unfold sdFee at w
  have b := (Int.mul_eq_zero.mp w).resolve_left a
  omega

/-!
# 21. Infeasible systems and escaping objectives

Two failed optimization runs may end with nearly identical logs. In one case no feasible matrix exists. In another, feasible matrices have values exceeding every proposed ceiling. These assertions have different witnesses. We can check both kinds using the operations already developed for duality.

## A combination that rules out feasibility

Drop the objective for the moment. A verifier receives admissible multipliers, a factor certificate for the assembled measuring matrix B(y) itself and a negative total right-side price. Think of the factors as proving that the combined measurement cannot go below zero. The row conditions would force it below zero on any feasible matrix.

**Theorem 21.1 · A certificate of contradiction.** If y is admissible on L, B(y) has a factor certificate and p is strictly negative, then for any coordinate list J there is no X satisfying the program.

**Proof.** Suppose such a matrix existed. The sum of row charges would be nonnegative and by the price identity would equal p − ⟨B(y),X⟩. The factor certificate also gives ⟨B(y),X⟩ ≥ 0. Together these imply p ≥ 0, contradicting the certificate.
-/

theorem sdImpossible (s : SdSigns P L y)
    (f : SdFactors (sdBlend P y L))
    (a : sdPrice P L y < 0) (J : List I) :
    ¬ ∃ X, SdFit P J L X := by
  rintro ⟨X,x⟩
  have r := (sdTotal L _ (sdRow x s)).1
  have b := sdSafe J f x.1
  rw [sdBill] at r
  omega

/-!
## A feasible ray

For the second type of failure we must supply a starting matrix X in addition to a direction D. The direction is required to be PSD. Its measurement must vanish on equality rows and be nonpositive on each upper bound. These are the homogeneous conditions obtained by using zero in place of every right side.

Think of the ray as a recipe for responding to an arbitrary target value. A verifier can request a matrix at a particular step, so we first prove feasibility for every allowed step. We will then choose a step after seeing the target.
-/

def SdDirection (P : SdData I K) (J : List I) (L : List K)
    (D : SdMat I) : Prop :=
  SdPSD D ∧ ∀ k ∈ L,
    sdPair J (P.A k) D ≤ 0 ∧
    (P.equal k = true → sdPair J (P.A k) D = 0)

/-!

**Proposition 21.2 · Every nonnegative integer step works.** If X is feasible and D satisfies the homogeneous direction conditions, then tD + X is feasible for every nonnegative integer t.

**Proof.** The PSD cone calculation gives positivity of the new matrix. On each row linearity writes the new measurement as the old one plus t times a nonpositive measurement. Thus the upper bound still holds. On an equality row the increment is zero and the old value already equals the prescribed right side.
-/

theorem sdRay (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (t : Int) (n : 0 ≤ t) :
    SdFit P J L (sdMix t D X) := by
  refine ⟨sdCone t n d.1 x.1, ?_⟩
  intro k m
  rcases x.2 k m with ⟨a,b⟩
  rcases d.2 k m with ⟨u,v⟩
  rw [sdRight]
  constructor
  · have c := Int.mul_le_mul_of_nonneg_left u n
    rw [Int.mul_zero] at c
    omega
  · intro h
    rw [v h, b h, Int.mul_zero, Int.zero_add]

/-!
## Quantifying escape

A direction combined with no starting point gives little information about a feasible objective. In the following exercise both pieces of the certificate are essential. The construction is deliberately conservative in the step length. We seek a witness for each threshold, without minimizing the size of that witness.

**Exercise 21.3 · Exceed any target.** Suppose X is feasible and a homogeneous direction D satisfies F(D) > 0. For every integer m construct a feasible Z with m < F(Z).

**Solution.** Take t = max(0,m − F(X) + 1). Then t ≥ 0 and F(X) + t > m. Since F(D) is a positive integer it is at least one. Therefore tF(D) ≥ t. Use the ray result for feasibility and the line identity for the objective at Z = tD + X.
-/

theorem sdEscape (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (h : 0 < sdPair J C D)
    (m : Int) : ∃ Z, SdFit P J L Z ∧ m < sdPair J C Z := by
  let t := max 0 (m - sdPair J C X + 1)
  have a : 0 ≤ t := by unfold t; omega
  have b : m < sdPair J C X + t := by unfold t; omega
  have r := Int.mul_le_mul_of_nonneg_left
    (show 1 ≤ sdPair J C D by omega) a
  rw [Int.mul_one] at r
  refine ⟨sdMix t D X, sdRay x d t a, ?_⟩
  rw [sdRight]
  omega

/-!
An upper bound with a large negative numerator needs some care in an integer contradiction proof. Multiplying an already negative objective by a positive denominator could decrease it. We can avoid that complication by requesting a witness with positive objective.

**Exercise 21.4 · Exclude every quoted price.** Under the assumptions of Exercise 21.3, prove that no assignment of multipliers and scale can give a dual certificate for C.

**Solution.** Given a proposed certificate, request a feasible matrix with objective greater than max(0,p). Its positive objective cannot decrease on multiplication by the positive integer q. This contradicts qF(Z) ≤ p from weak duality.
-/

theorem sdNoQuote (x : SdFit P J L X) {D : SdMat I}
    (d : SdDirection P J L D) (h : 0 < sdPair J C D) :
    ¬ ∃ y q, SdDual P L C y q := by
  rintro ⟨v,r,b⟩
  obtain ⟨Z,z,w⟩ := sdEscape x d h (max 0 (sdPrice P L v))
  have p := sdWeak z b
  have a := b.1
  have j := Int.mul_le_mul_of_nonneg_right
    (show 1 ≤ r by omega) (show 0 ≤ sdPair J C Z by omega)
  rw [Int.one_mul] at j
  omega

end

/-!
# 22. A feasible system with a missing direction

The preceding arguments verified certificates presented to us. What can go wrong with a search for a matching certificate? We turn to a sequence of small systems where a single prescribed diagonal entry changes the set of directions available to the optimizer. The calculations will use independent scalar entries to keep the obstruction visible.

## The two-coordinate convention

Write P(a,b,c) for the PSD condition on the symmetric block with diagonal entries a,c and off-diagonal b. In this scalar model it means that au² + 2buv + cv² is nonnegative for every pair of integer test coordinates u,v. For strict positivity require a positive value for every nonzero pair. The coefficient 2 on the mixed term records both orders of the off-diagonal entry.

The questions are exact. We do not infer the status of a pivot by comparing its magnitude with a numerical threshold. A program may impose a = 0 by an equality. The issue is whether some off-diagonal freedom survives that equality, even when the remaining diagonal c can be arbitrarily large.
-/

def SdPlane (a b c : Int) : Prop :=
  ∀ u v : Int, 0 ≤ a*u*u + 2*b*u*v + c*v*v

def SdStrict (a b c : Int) : Prop :=
  ∀ u v : Int, u ≠ 0 ∨ v ≠ 0 → 0 < a*u*u + 2*b*u*v + c*v*v

/-!

**Lemma 22.1 · Detecting a zero square.** For every integer z, its square is nonnegative and vanishes exactly when z vanishes.

**Proof.** If z is nonnegative, multiply two nonnegative factors. Otherwise change both signs before multiplying. The zero product property gives one direction of the equivalence and substitution of zero gives the other.
-/

theorem sdSquare (z : Int) :
    0 ≤ z*z ∧ (z*z = 0 ↔ z = 0) := by
  constructor
  · by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · rw [← Int.neg_mul_neg]
      exact Int.mul_nonneg (by omega) (by omega)
  · constructor
    · intro h
      rcases Int.mul_eq_zero.mp h with k | k <;> exact k
    · intro h
      simp [h]

/-!
## Looking first at the axes

**Lemma 22.2 · Diagonal signs.** If P(a,b,c) holds, then a ≥ 0 and c ≥ 0.

**Proof.** Test the pairs (1,0) and (0,1). In each case both the mixed product and the term for the unused coordinate vanish, leaving one diagonal entry.
-/

theorem sdAxes {a b c : Int} (h : SdPlane a b c) :
    0 ≤ a ∧ 0 ≤ c := by
  constructor
  · simpa using h 1 0
  · simpa using h 0 1

/-!
Axis tests alone do not read b. To recover it after setting a to zero, try a direction depending on both remaining entries. We want the mixed product to have a negative sign independent of the sign of b. Taking v = b puts a square into that product. Then we can choose u to outweigh the contribution of the second diagonal.

**Exercise 22.3 · Eliminate a row.** Prove that P(0,b,c) holds exactly when b = 0 and c ≥ 0.

**Solution.** Necessity of c ≥ 0 follows from the axis test. Use u = −(c + 1) and v = b. The quadratic form equals −(c + 2)b². Since c + 2 is positive, its nonnegativity forces b² ≤ 0. Thus b = 0 by the square test. Conversely, with b zero the form reduces to c times a square and is nonnegative.
-/

theorem sdBlind (b c : Int) :
    SdPlane 0 b c ↔ b = 0 ∧ 0 ≤ c := by
  constructor
  · intro h
    have a := (sdAxes h).2
    have d := h (-(c+1)) b
    have u : (c+2)*(b*b) ≤ (c+2)*0 := by
      have e :
          0 * -(c+1) * -(c+1) + 2*b * -(c+1) * b + c*b*b =
            -((c+2)*(b*b)) := by grind only
      rw [e] at d
      rw [Int.mul_zero]
      omega
    have v := Int.le_of_mul_le_mul_left u (by omega)
    have w := sdSquare b
    exact ⟨w.2.mp (by omega), a⟩
  · rintro ⟨rfl,a⟩ u v
    simpa [Int.mul_assoc] using Int.mul_nonneg a (sdSquare v).1

/-!
## Feasibility versus strict feasibility

A system with a prescribed zero first diagonal can be studied on the smaller space containing only the second coordinate. In that space the scalar c is the entire matrix. The next test compares strict positivity before and after restriction and keeps the value of c fixed.

**Exercise 22.4 · A positive direction survives.** For every c > 0 show that P(0,0,c) holds, strict positivity on the plane fails and the restricted form cv² is strictly positive on every nonzero integer v.

**Solution.** Use the characterization just proved for feasibility. The test (1,0) gives zero, excluding strict positivity. On the retained coordinate a nonzero v has positive square, which remains positive after multiplication by c.
-/

theorem sdRestricted (c : Int) (p : 0 < c) :
    SdPlane 0 0 c ∧ ¬ SdStrict 0 0 c ∧
      ∀ v : Int, v ≠ 0 → 0 < c*(v*v) := by
  refine ⟨(sdBlind _ _).mpr ⟨rfl, by omega⟩, ?_, ?_⟩
  · intro h
    have d := h 1 0 (Or.inl (by decide))
    simp at d
  · intro v h
    have z := sdSquare v
    exact Int.mul_pos p (by omega)

/-!
# 23. Upper bounds with no least member

Suppose a certificate search keeps producing better prices. Each improvement requires the multipliers to be written with more digits. Does a best price occur somewhere in this search space? Here is a two-coordinate problem where every accepted price can be improved. We can also prescribe the denominator in a family of prices approaching the primal value.

**Figure 23 · A price can approach zero.** The heights record reciprocal values for denominators one, two, four, eight and sixteen. Each displayed height is strictly positive.

## A scaled program with one feasible point

Fix a positive integer N. Maximize c/N subject to P(a,b,c), a = 0 and 2b + c = N. The entries a,b,c encode a matrix in units of 1/N. The choice of c as objective singles out the surviving diagonal from Chapter 22. The linear condition involving b appears to couple that diagonal to a second variable. It is essential to take the entire PSD condition into account before deciding how much freedom b supplies.
-/

def SdSlice (N a b c : Int) : Prop :=
  SdPlane a b c ∧ a = 0 ∧ 2*b + c = N

/-!

**Proposition 23.1 · The complete primal slice.** For every N > 0, feasibility is equivalent to a = 0, b = 0 and c = N.

**Proof.** Substitute the prescribed a into the block condition. The vanishing pivot forces b = 0 and hence c = N by the second equality. In the reverse direction P(0,0,N) follows from N ≥ 0 and the two equations hold directly.
-/

theorem sdSingleton {N : Int} (n : 0 < N) (a b c : Int) :
    SdSlice N a b c ↔ a = 0 ∧ b = 0 ∧ c = N := by
  constructor
  · rintro ⟨p,rfl,e⟩
    have z := (sdBlind b c).mp p
    exact ⟨rfl,z.1,by omega⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨(sdBlind _ _).mpr ⟨rfl,by omega⟩,rfl,by omega⟩

/-!
## Deriving the certificate test

Use integer multipliers s for a = 0 and t for 2b + c = N. Let q be a positive integer scaling the objective. The proposed slack has entries s,t,t − q in the order of the two-coordinate convention. In this chapter and the next we accept a block by the full quadratic test P. We analyze the set of prices for this test directly, without any restriction on how the nonnegativity of a block is proved.

The quote is t/q and the primal claim is c/N. Their comparison uses the numerator tN − qc with positive denominator qN. The next result identifies that numerator with a pairing and establishes the upper bound within this scalar model.
-/

def SdQuote (s t q : Int) : Prop :=
  0 < q ∧ SdPlane s t (t-q)

/-!

**Theorem 23.2 · The slack check for this slice.** Given N > 0, a feasible block and a valid quote, one has tN − qc = sa + 2tb + (t − q)c and qc ≤ tN.

**Proof.** Substitute a = 0 and 2b + c = N into the proposed identity and distribute products. By Proposition 23.1 the first two entries vanish and c is positive. The second diagonal of the slack is nonnegative by its axis test. Thus the right side is nonnegative.
-/

theorem sdSliceGap {N a b c s t q : Int} (n : 0 < N)
    (x : SdSlice N a b c) (d : SdQuote s t q) :
    t*N - q*c = s*a + 2*t*b + (t-q)*c ∧ q*c ≤ t*N := by
  have e : t*N - q*c = s*a + 2*t*b + (t-q)*c := by
    rw [x.2.1, ← x.2.2]
    grind only
  rcases (sdSingleton n a b c).mp x with ⟨r,z,w⟩
  have u := Int.mul_nonneg (sdAxes d.2).2
    (show 0 ≤ c by omega)
  refine ⟨e, ?_⟩
  rw [r,z] at e
  simp at e
  omega

/-!
## Why exact matching fails

A zero value for the second diagonal of the slack would be necessary for an exact match at the unique feasible point. It is worth checking the off-diagonal before assigning the remaining multiplier s a large value. That entry is fixed by t itself.

**Exercise 23.3 · Exclude the candidate price one.** Prove that every valid quote satisfies t > q.

**Solution.** The second axis of the slack gives t − q ≥ 0. In case of equality swap the two test coordinates to obtain P(0,t,s). The pivot lemma then gives t = 0. Since t = q and q is positive, this is impossible.
-/

theorem sdAbove {s t q : Int} (d : SdQuote s t q) :
    q < t := by
  have a := (sdAxes d.2).2
  by_cases e : t - q = 0
  · have p : SdPlane 0 t s := by
      intro u v
      have h := d.2 v u
      rw [e] at h
      have k : 0*u*u + 2*t*u*v + s*v*v =
          s*v*v + 2*t*v*u + 0*u*u := by grind only
      rw [k]
      exact h
    have z := (sdBlind _ _).mp p
    have b := d.1
    omega
  · omega

/-!
## A constructive improvement

For a denominator r we would like a price of one plus 1/r. Put t = r + 1, so the last diagonal of the slack is one. A square with second coefficient one suggests the remaining entry s. We will also ask for an improvement over an arbitrary valid quote. For that purpose it is enough to increase its denominator by one and use the same construction.

**Exercise 23.4 · Always a cheaper quote.** For every positive integer r prove validity of the quote with s = (r + 1)², t = r + 1 and q = r. Also show that any valid quote with entries s,t,q has another valid quote with some entries h,k,l satisfying qk < lt.

**Solution.** For the displayed family the quadratic test becomes the square of (r + 1)u + v. For an old quote take l = q + 1 and k = q + 2 in this family. Since t ≥ q + 1, the product lt is at least (q + 1)². That square exceeds q(q + 2) by one. The resulting strict comparison proves the improvement after clearing positive denominators.
-/

theorem sdCheaper :
    (∀ r : Int, 0 < r → SdQuote ((r+1)*(r+1)) (r+1) r) ∧
    (∀ s t q : Int, SdQuote s t q →
      ∃ h k l, SdQuote h k l ∧ q*k < l*t) := by
  have f (r : Int) (a : 0 < r) :
      SdQuote ((r+1)*(r+1)) (r+1) r := by
    refine ⟨a, ?_⟩
    intro u v
    have e : (r+1)*(r+1)*u*u + 2*(r+1)*u*v +
        (r+1-r)*v*v = ((r+1)*u+v)*((r+1)*u+v) := by
      grind only
    rw [e]
    exact (sdSquare _).1
  refine ⟨f, ?_⟩
  intro s t q d
  have a := d.1
  have b := sdAbove d
  refine ⟨_,_,_,f (q+1) (by omega),?_⟩
  have m := Int.mul_le_mul_of_nonneg_left
    (show q+1 ≤ t by omega) (show 0 ≤ q+1 by omega)
  have e : (q+1)*(q+1) = q*(q+1+1) + 1 := by grind only
  omega

/-!
# 24. A positive gap with two attained optima

The last example had an improving sequence of prices. Could there instead be a positive separation even when each side has an optimizer? The following modification moves the measured diagonal into an independent block. We will classify every feasible solution of both programs. The calculations isolate a structural obstruction of the kind studied in Pataki’s work on positive duality gaps.

**Figure 24 · An attained gap.** The two objective values lie a full unit apart after normalization. Neither changes when the scale is increased.

## One plane and one scalar

Take a two-coordinate block P(a,b,c) and a scalar block d ≥ 0. At scale N > 0 impose a = 0 and 2b + d = N. Maximize −d/N. The second diagonal c has disappeared from the calibration equation. In particular there is no cost to changing c in the objective.

Use multipliers s for the first equation and t for the second. For positive dual scale q, subtracting the scaled objective contributes q to the coefficient of d. The proposed slack is the two-coordinate block P(s,t,0) together with the scalar t + q ≥ 0. As before the price is t/q. We will verify the algebra linking these two systems before asking for their optimal values.
-/

def SdBlock (N a b c d : Int) : Prop :=
  SdPlane a b c ∧ 0 ≤ d ∧ a = 0 ∧ 2*b + d = N

def SdOld (s t q : Int) : Prop :=
  0 < q ∧ SdPlane s t 0 ∧ 0 ≤ t+q

/-!

**Lemma 24.1 · Checking the sign convention.** For any feasible block and arbitrary integers s,t,q, the numerator tN + qd of the price difference is sa + 2tb + (t + q)d.

**Proof.** Replace N by the prescribed sum 2b + d and a by zero. Distribution of the terms containing t and d gives the stated formula. The sign of qd is positive in the expression for the difference because the objective uses −d.
-/

theorem sdBlockBill {N a b c d : Int} (x : SdBlock N a b c d)
    (s t q : Int) :
    t*N + q*d = s*a + 2*t*b + (t+q)*d := by
  rw [x.2.2.1, ← x.2.2.2]
  grind only

/-!
## A free diagonal and a forced value

We can read the primal optimum if we know exactly which scalar entries can occur. The classification will keep c in the answer. Removing a free coordinate at the start would make it harder to see later why its coefficient disappears from the dual test.

**Proposition 24.2 · All primal solutions.** For N > 0 the primal constraints hold exactly when a = b = 0, c ≥ 0 and d = N.

**Proof.** Use a = 0 and the characterization of P(0,b,c) to obtain b = 0 and c ≥ 0. The calibration equation then gives d = N. Conversely these values satisfy both equations. The block is PSD by the same characterization and d is positive.
-/

theorem sdBlockForm {N : Int} (n : 0 < N) (a b c d : Int) :
    SdBlock N a b c d ↔
      a = 0 ∧ b = 0 ∧ 0 ≤ c ∧ d = N := by
  constructor
  · rintro ⟨p,_,rfl,e⟩
    have z := (sdBlind b c).mp p
    exact ⟨rfl,z.1,z.2,by omega⟩
  · rintro ⟨rfl,rfl,h,rfl⟩
    exact ⟨(sdBlind _ _).mpr ⟨rfl,h⟩,by omega,rfl,by omega⟩

/-!
## The obstruction on the dual side

In Chapter 23 the last diagonal of the slack could be made strictly positive by raising the price. Here no multiplier places a coefficient on c, so the second diagonal of the dual plane is exactly zero. The effect of changing t must be investigated in the off-diagonal entry.

**Exercise 24.3 · All dual solutions.** Prove that the dual conditions are equivalent to q > 0, t = 0 and s ≥ 0.

**Solution.** Exchange the two test coordinates in P(s,t,0), obtaining P(0,t,s). The zero pivot characterization forces t = 0 and s ≥ 0. Conversely these two conditions make the plane evaluate to s times a square. The scalar slack equals q and hence is nonnegative.
-/

theorem sdOldForm (s t q : Int) :
    SdOld s t q ↔ 0 < q ∧ t = 0 ∧ 0 ≤ s := by
  constructor
  · rintro ⟨a,p,_⟩
    have d : SdPlane 0 t s := by
      intro u v
      have e : 0*u*u + 2*t*u*v + s*v*v =
          s*v*v + 2*t*v*u + 0*u*u := by grind only
      rw [e]
      exact p v u
    exact ⟨a,(sdBlind t s).mp d⟩
  · rintro ⟨a,rfl,b⟩
    refine ⟨a,?_,by omega⟩
    intro u v
    simpa [Int.mul_assoc] using Int.mul_nonneg b (sdSquare u).1

/-!
## Attainment and separation

An assertion that every feasible pair has a certain gap would have little content if either system were empty. Include explicit witnesses as part of the check. The comparison is made at arbitrary positive scales on both sides. This keeps a shortage of available denominators from being mistaken for a structural obstruction.

**Exercise 24.4 · A unit gap at every scale.** For any N,q > 0 show that both systems have feasible points. For every feasible pair prove d = N and t = 0, and show that tN + qd equals the positive product qN. Thus the normalized primal and dual values are constantly −1 and 0 respectively, with both attained.

**Solution.** Use (0,0,0,N) for the primal entries and (0,0) for the multipliers. The two classifications verify these choices. For arbitrary feasible entries the classifications give d = N and t = 0 again. Substitution gives the claimed gap numerator. The denominator qN is positive, as required to interpret this equality as a unit difference.
-/

theorem sdUnitGap (N q : Int) (n : 0 < N) (p : 0 < q) :
    SdBlock N 0 0 0 N ∧ SdOld 0 0 q ∧
    ∀ a b c d s t, SdBlock N a b c d → SdOld s t q →
      d = N ∧ t = 0 ∧ t*N + q*d = q*N ∧ 0 < q*N := by
  refine ⟨(sdBlockForm n _ _ _ _).mpr ⟨rfl,rfl,by decide,rfl⟩,
    (sdOldForm _ _ _).mpr ⟨p,rfl,by decide⟩,?_⟩
  intro a b c d s t x y
  have f := ((sdBlockForm n _ _ _ _).mp x).2.2.2
  have g := ((sdOldForm _ _ _).mp y).2.1
  exact ⟨f,g,by simp [f,g],Int.mul_pos p n⟩

/-!
# 25. Repairing a dual by exposing an equation

A modeler may remove a redundant constraint to shorten the input. In the block example the reverse operation is instructive. We can make a consequence of positivity explicit and give it a multiplier of its own. The question is whether that extra freedom can change the best price while leaving the feasible set of the design problem intact.

This is a small instance of the motivation for facial reduction and exact reformulation, as studied for example by Liu and Pataki. Here the exposed row is already visible in the chosen coordinates. The proof will use that special feature throughout. It provides a repair for this system and does not assume that the same row operation suffices for unrelated matrix programs.

## The proposed edit

Keep a = 0, the calibration equation 2b + d = N and the two PSD blocks. Add the equation 2b = 0 explicitly. The factor two keeps the measuring entry of the off-diagonal equal to one under the paired-entry convention. Call the resulting feasible set the augmented system. Its objective is still −d/N when N is positive.
-/

def SdAug (N a b c d : Int) : Prop :=
  SdBlock N a b c d ∧ 2*b = 0

/-!

**Proposition 25.1 · The feasible set is unchanged.** For every integer N and all candidate entries the augmented constraints hold exactly when the original block constraints do.

**Proof.** Forgetting the extra equation proves one implication. Conversely, a feasible block has first diagonal zero. Applying the vanishing pivot test to its plane gives b = 0 and hence the additional equality. This reasoning needs no positivity assumption on N.
-/

theorem sdSame (N a b c d : Int) :
    SdAug N a b c d ↔ SdBlock N a b c d := by
  constructor
  · exact fun x => x.1
  · intro x
    have p := x.1
    rw [x.2.2.1] at p
    have z := (sdBlind b c).mp p
    exact ⟨x,by omega⟩

/-!
## A changed family of multipliers

Let r be the multiplier of the added equation. It has zero right side. The quote stays t/q, but the off-diagonal entry of the plane in the slack is now t + r. Denote the augmented quote conditions by positivity of q, the plane test P(s,t + r,0) and nonnegativity of the scalar t + q. Compare this with Chapter 24 where the middle argument of the plane test was forced to be t alone.

The price calculation has to survive this change. If one added a multiplier to the slack without checking its paired value on feasible points, the resulting bound might have no relation to the objective.
-/

def SdNew (s t r q : Int) : Prop :=
  0 < q ∧ SdPlane s (t+r) 0 ∧ 0 ≤ t+q

/-!

**Theorem 25.2 · The adjusted gap.** For an augmented feasible point and an augmented quote, tN + qd equals sa + 2(t + r)b + (t + q)d and is nonnegative.

**Proof.** In the old gap identity the only change is the extra term 2rb, which vanishes by the new equation. The first two entries of the primal plane vanish by its equality and 2b = 0. This leaves the product of the nonnegative scalar slack and the nonnegative primal scalar.
-/

theorem sdNewBill {N a b c d s t r q : Int}
    (x : SdAug N a b c d) (y : SdNew s t r q) :
    t*N + q*d = s*a + 2*(t+r)*b + (t+q)*d ∧
    0 ≤ t*N + q*d := by
  have u := sdBlockBill x.1 s t q
  have h := x.2
  have z : b = 0 := by omega
  have j := x.1.2.2.1
  have k := Int.mul_nonneg y.2.2 x.1.2.1
  rw [j,z] at u
  rw [j,z]
  simp at u
  simp [u,k]

/-!
## Price range after the edit

One might worry that the additional multiplier removes too much of the test. We can compute the full set of admissible price numerators at each denominator. The requirement of a nonnegative scalar block sets a lower limit. The freedom to take r = −t is the mechanism for reaching that limit.

**Exercise 25.3 · All admissible prices.** For q > 0, show that there exist integers s and r giving an augmented quote with numerator t exactly when −q ≤ t.

**Solution.** Existence forces t + q ≥ 0 from the scalar test. Conversely choose s = 0 and r = −t. The plane becomes zero, which passes every quadratic test. The remaining scalar test is exactly the assumed bound.
-/

theorem sdPriceRange (q t : Int) (p : 0 < q) :
    (∃ s r, SdNew s t r q) ↔ -q ≤ t := by
  constructor
  · rintro ⟨s,r,_,_,u⟩
    omega
  · intro b
    refine ⟨0,-t,p,?_,by omega⟩
    intro u v
    simp [show t + -t = 0 by omega]

/-!
## An exact matching certificate

The strongest test of the repair is to give the new multipliers independently of the primal entries and prove that they match every feasible point. This checks the endpoint itself. Merely producing a sequence of improving certificates would leave open the question of attainment raised in Chapter 23.

**Exercise 25.4 · Close the unit gap.** Fix positive N and q. Show that the augmented system has the feasible point (0,0,0,N). Verify the quote s = 0, t = −q, r = q. Show that it matches every augmented feasible point, and that no quote at any positive scale has a smaller normalized price.

**Solution.** Use the old primal classification and the feasible-set equivalence for the witness. Both slack blocks vanish for the proposed multipliers. Every augmented point has d = N, so the difference numerator vanishes. A competitor with numerator k and denominator l must have k + l ≥ 0 by its scalar test. Multiplying by positive q gives the cross comparison l(−q) ≤ qk.
-/

theorem sdRepair (N q : Int) (n : 0 < N) (p : 0 < q) :
    SdAug N 0 0 0 N ∧ SdNew 0 (-q) q q ∧
    (∀ a b c d, SdAug N a b c d → (-q)*N + q*d = 0) ∧
    ∀ s k r l, SdNew s k r l → l*(-q) ≤ q*k := by
  refine ⟨(sdSame _ _ _ _ _).mpr (sdUnitGap N q n p).1,
    ⟨p,?_,by omega⟩,?_,?_⟩
  · intro u v
    simp [show -q + q = 0 by omega]
  · intro a b c d x
    have j := ((sdBlockForm n _ _ _ _).mp x.1).2.2.2
    rw [j,Int.neg_mul]
    omega
  · intro s k r l y
    have h := y.2.2
    have u := Int.mul_le_mul_of_nonneg_left
      (show -l ≤ k by omega) (Int.le_of_lt p)
    rw [Int.mul_neg, Int.mul_comm q l] at u
    rw [Int.mul_neg]
    exact u

/-!
# 26. Lifting a graph cut to a matrix

Suppose a network operator partitions a set of sites into two classes. A link contributes one unit if its endpoints are separated. The operator seeks a partition with many contributing links. A proposed partition is easy to score. The difficult question is how to establish that no other partition scores better. We will seek upper bounds through a matrix relaxation of the kind used in the work of Goemans and Williamson on maximum cut.

**Figure 26 · An all-crossing assignment.** Every displayed edge joins opposite sides. This assignment supplies a cut witness at the number of edges.

## Edges and signs

Take an arbitrary type I of vertices and record edges by a list E of ordered pairs. Each occurrence counts once. An undirected network may be listed with one choice of order per edge. The same definitions allow repeated records and loops. A cut f assigns each vertex one of two Boolean labels. Let its spin at i be 1 when the label is true and −1 otherwise.

Write K(f) for the cut count on the list. For one edge its contribution is the integer indicator of unlike labels. In a matrix score we would prefer to work with products of spins. The first identity checks the exact conversion, including the normalization by two.
-/

section

variable {I : Type}

def sdSpin (b : Bool) : Int := if b then 1 else -1

def sdCross (f : I → Bool) (e : I × I) : Int :=
  if f e.1 = f e.2 then 0 else 1

def sdCut (E : List (I × I)) (f : I → Bool) :=
  sdSum E (sdCross f)

/-!

**Lemma 26.1 · Spin encoding.** On every edge (i,j), twice the crossing indicator is one minus the product of the two spins.

**Proof.** Evaluate the two Boolean labels. The equal pairs give product one and indicator zero. The unequal pairs give product minus one and indicator one. These exhaust the possibilities.
-/

theorem sdBits (f : I → Bool) (i j : I) :
    2 * sdCross f (i,j) =
      1 - sdSpin (f i) * sdSpin (f j) := by
  unfold sdCross
  cases f i <;> cases f j <;> simp [sdSpin]

/-!
## The matrix domain

Use a positive integer D as a common scale. A correlation matrix at this scale means a PSD kernel X in the sense of Chapter 17 with Xᵢᵢ = D for every vertex. A matrix earns D − Xᵢⱼ on the edge (i,j). Sum these contributions for the matrix score G(X). We will measure the score in units of 2D for comparison with a cut count.

The matrix domain is checked against arbitrary integer vectors and finite vertex lists. It comes with no prescribed representation of X by vectors in an ambient Euclidean space. This distinction will matter when ruling out overly large scores by testing just one vector.
-/

def SdCorr (D : Int) (X : SdMat I) : Prop :=
  0 < D ∧ SdPSD X ∧ ∀ i, X i i = D

def sdScore (D : Int) (E : List (I × I)) (X : SdMat I) :=
  sdSum E (fun e => D - X e.1 e.2)

/-!

**Proposition 26.2 · Entry bounds at fixed scale.** If X is a correlation matrix at scale D, every entry Xᵢⱼ lies between −D and D inclusive.

**Proof.** A repeated vertex gives the prescribed diagonal. For distinct vertices use the two-element list i,j. With both test values one, the quadratic form is 2D + 2Xᵢⱼ. With test values one and minus one it is 2D − 2Xᵢⱼ. Both are nonnegative by the PSD tests, giving the claimed interval.
-/

theorem sdRange {D : Int} {X : SdMat I} (x : SdCorr D X)
    (i j : I) : -D ≤ X i j ∧ X i j ≤ D := by
  classical
  have p := x.1
  by_cases h : j = i
  · subst j
    rw [x.2.2]
    omega
  have a := x.2.1.2 [i,j] (fun _ => 1)
  have b := x.2.1.2 [i,j] (fun k => if k = i then 1 else -1)
  have z := x.2.1.1 j i
  simp [sdPair,sdSum,sdAtom,h,x.2.2] at a b
  omega

/-!
## A feasible lift of each partition

Form the outer product of the spins, multiply by D and add the outer product of the zero vector. The final zero term lets the construction use exactly the mixing operation and PSD closure that we already checked. We need two statements about the resulting lift. It must be feasible and it must preserve the score in the chosen units.
-/

def sdLift (D : Int) (f : I → Bool) :=
  sdMix D (sdAtom (fun i => sdSpin (f i)))
    (sdAtom (fun _ => 0))

/-!

**Exercise 26.3 · Feasibility of the lift.** For every positive integer D and every cut f prove that its lift is a correlation matrix at scale D.

**Solution.** Each outer product is PSD, and the nonnegative combination preserves this property. For a vertex i check its two possible labels. In either case the square of its spin is one and the added zero term contributes nothing, giving diagonal D.
-/

theorem sdLifted (D : Int) (p : 0 < D) (f : I → Bool) :
    SdCorr D (sdLift D f) := by
  refine ⟨p,sdCone D (Int.le_of_lt p)
    (sdAtomPSD _) (sdAtomPSD _),?_⟩
  intro i
  cases h : f i <;> simp [sdLift,sdMix,sdAtom,h,sdSpin]

/-!

**Exercise 26.4 · No change in cut units.** For every edge list and every cut, the score of the lift at scale D equals 2D times the cut count.

**Solution.** For one edge substitute the lift entry. The edge score is D times one minus the spin product, with D multiplying the whole difference. Lemma 26.1 gives 2D times the crossing indicator. Sum by induction over the list, distributing the common multiplier over the head and tail contributions.
-/

theorem sdLiftScore (D : Int) (E : List (I × I))
    (f : I → Bool) :
    sdScore D E (sdLift D f) = 2*D * sdCut E f := by
  unfold sdScore sdCut
  induction E with
  | nil => simp [sdSum]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    have r := sdBits f i j
    have a : D - sdLift D f i j = 2*D * sdCross f (i,j) := by
      unfold sdLift sdMix sdAtom
      rw [show 2*D*sdCross f (i,j) =
        D*(2*sdCross f (i,j)) by ac_rfl, r]
      grind only
    simp only [sdSum, ih, a, Int.mul_add]

/-!
# 27. An edge certificate and its equality cases

The matrix problem asks us to maximize the sum of D − Xᵢⱼ over the edge list. An initial upper bound should treat the edges separately. This is a useful benchmark even if a later argument uses constraints involving many vertices at once. We want to know precisely when the first bound is exact.

## A proposed price and its residual

Quote the price 2D per edge, including each repeated occurrence. When the entries of the candidate matrix are known, one could simply subtract the score from this price. A dual argument needs more. We want an identity representing the gap by tests that are nonnegative on every feasible matrix. Associated to each edge is a test using its two endpoints and a vector of ones. It is allowed to repeat an endpoint, so the formula covers a loop as well.

This is a local way of presenting a dual bound. The right-side data are the prescribed diagonal entries. A quadratic test on each edge provides a separate outer product in the verification. We keep the list of tests visible instead of assembling them into a large matrix indexed by all vertices.
-/

def sdProbe (X : SdMat I) (e : I × I) :=
  sdPair [e.1,e.2] (sdAtom (fun _ => 1)) X

variable {D : Int} {X : SdMat I}

/-!

**Lemma 27.1 · The residual on one edge.** For a correlation matrix X the test on edge (i,j) equals twice the difference between the proposed price 2D and the earned amount D − Xᵢⱼ.

**Proof.** Expand the four ordered-pair terms. The two diagonal evaluations give D each. The other two agree by symmetry. The sum is 2D + 2Xᵢⱼ, which equals the claimed doubled difference.
-/

theorem sdLocal (x : SdCorr D X) (i j : I) :
    sdProbe X (i,j) = 2 * (2*D - (D - X i j)) := by
  have h := x.2.1.1 j i
  simp [sdProbe,sdPair,sdSum,sdAtom,x.2.2]
  omega

/-!
## Adding the local tests

Let m denote the length of E, with multiplicity. The following identity retains the full list of residuals. This will let us reason about a single edge from an equality between values of the global objective.

**Proposition 27.2 · Gap decomposition on the network.** For every correlation matrix and edge list, twice the quantity 2Dm − G(X) equals the sum of the edge tests.

**Proof.** The two sides vanish on the empty list. On adding an edge, its contribution to the new proposed price is 2D and its contribution to the score is D minus the corresponding entry. Use the local residual identity for the head and the induction identity for the tail. Distribute the factor two and collect both contributions.
-/

theorem sdNetwork (x : SdCorr D X) (E : List (I × I)) :
    2 * (2*D*(E.length : Int) - sdScore D E X) =
      sdSum E (sdProbe X) := by
  unfold sdScore
  induction E with
  | nil => simp [sdSum]
  | cons e E ih =>
    rcases e with ⟨i,j⟩
    rw [sdSum, sdSum, sdLocal x, ← ih, List.length_cons]
    rw [show ((E.length+1 : Nat) : Int) =
      (E.length : Int)+1 by omega]
    grind only

/-!
## What a tight price tells us

If a solver returns the proposed price exactly, what could an auditor infer about a specific edge, even one chosen after looking at the matrix? The nonnegative-test decomposition makes this a question about a sum of charges. It is the same reasoning that gave complementary slackness for the earlier row model.

**Exercise 27.3 · Saturating the edge bound.** Show G(X) ≤ 2Dm. Prove equality holds exactly when Xᵢⱼ = −D on every listed edge.

**Solution.** Each probe is nonnegative by its quadratic test. Their sum is nonnegative by Lemma 18.2, proving the bound via the gap identity. Equality forces every probe to vanish. The local formula turns this into Xᵢⱼ = −D. Conversely, if every listed entry is −D, every probe vanishes, so the gap is zero.
-/

theorem sdCapacity (x : SdCorr D X) (E : List (I × I)) :
    sdScore D E X ≤ 2*D*(E.length : Int) ∧
    (sdScore D E X = 2*D*(E.length : Int) ↔
      ∀ e ∈ E, X e.1 e.2 = -D) := by
  have p (e : I × I) (_ : e ∈ E) : 0 ≤ sdProbe X e :=
    x.2.1.2 _ _
  rcases sdTotal E _ p with ⟨a,b⟩
  have z := sdNetwork x E
  constructor
  · omega
  constructor
  · intro h e m
    rcases e with ⟨i,j⟩
    have u := b.mp (by omega) _ m
    rw [sdLocal x] at u
    change X i j = -D
    omega
  · intro h
    have u : sdSum E (sdProbe X) = 0 := by
      apply b.mpr
      rintro ⟨i,j⟩ m
      have w : X i j = -D := h _ m
      rw [sdLocal x,w]
      omega
    omega

/-!
## A supplied bipartition

Suppose the network comes with a division of the vertices into two classes, and every listed edge joins different classes. We can submit that division as a candidate cut and use the same local probes for the upper bound. This example asks for a certificate against the entire matrix relaxation, including matrices unrelated to the division.

**Exercise 27.4 · Exactness for a crossing partition.** Let D > 0 and suppose f gives different labels to the endpoints of each listed edge. Prove its lift is feasible, earns 2Dm and has score at least that of every feasible correlation matrix at scale D.

**Solution.** Use the lift feasibility theorem. On a listed edge the spins have opposite signs, so the lifted entry is −D. The equality characterization gives the claimed score. Apply the upper bound to any competing matrix at the same scale.
-/

theorem sdBipartite (D : Int) (p : 0 < D)
    (E : List (I × I)) (f : I → Bool)
    (h : ∀ e ∈ E, f e.1 ≠ f e.2) :
    SdCorr D (sdLift D f) ∧
    sdScore D E (sdLift D f) = 2*D*(E.length : Int) ∧
    ∀ Z, SdCorr D Z → sdScore D E Z ≤ sdScore D E (sdLift D f) := by
  have a := sdLifted D p f
  have r : sdScore D E (sdLift D f) = 2*D*(E.length : Int) := by
    apply (sdCapacity a E).2.mpr
    intro e m
    have k := h e m
    cases b : f e.1 <;> cases c : f e.2 <;>
      simp [sdLift, sdMix, sdAtom, sdSpin, b, c] at k ⊢
  refine ⟨a,r,?_⟩
  intro Z z
  rw [r]
  exact (sdCapacity z E).1

/-!
# 28. One quadratic test for a complete graph

A price that treats edges separately may miss the restrictions imposed by a shared vertex. On a complete graph there is a particularly economical alternative. Test the candidate matrix on the vector of ones over the whole vertex list. This will lead to a gap identity in which all the edges appear at once.

## Counting pairs by their earlier position

Let J be a list of vertices and n its length. Construct the list of edges by taking every pair of positions with the earlier position first. If J begins with i, first join i to every member of the tail. Then append the entire list of edges internal to that tail. For a list of distinct vertices this is our convention for recording a complete graph.

It is useful to specify the procedure at the level of positions. If the input list happens to mention a site twice, a review of the score must still agree with the edge file generated by the procedure. All formulas below refer to the list as supplied. Denote the score on this edge file by G(J,X), with the scale D understood. Denote the sum of row i over the columns of J by R(i,J).
-/

def sdComplete : List I → List (I × I)
  | [] => []
  | i :: J => (J.map (fun j => (i,j))) ++ sdComplete J

def sdClique (D : Int) (J : List I) (X : SdMat I) :=
  sdScore D (sdComplete J) X

def sdGlobal (J : List I) (X : SdMat I) :=
  sdPair J (sdAtom (fun _ => 1)) X

/-!

**Lemma 28.1 · Increment of the edge score.** Prepending i to J adds Dn − R(i,J) to G(J,X), for any integer matrix X and scale D.

**Proof.** Keep the old complete edge list as a fixed suffix. Induct over a list L of vertices whose edges from i are placed before that suffix. With L empty the increment is zero. At a new head j the edge contributes D − Xᵢⱼ. This raises the length term by D and subtracts one more entry in the row sum. Apply the result with L equal to J.
-/

theorem sdPrepend (D : Int) (J : List I)
    (X : SdMat I) (i : I) :
    sdClique D (i :: J) X =
      D*(J.length : Int) - sdSum J (X i) + sdClique D J X := by
  have h (L : List I) :
      sdScore D ((L.map (fun j => (i,j))) ++ sdComplete J) X =
        D*(L.length : Int) - sdSum L (X i) +
          sdScore D (sdComplete J) X := by
    unfold sdScore
    induction L with
    | nil => simp [sdSum]
    | cons j L ih =>
      simp only [List.map_cons, List.cons_append, sdSum, ih,
        List.length_cons]
      rw [show ((L.length+1 : Nat) : Int) =
        (L.length : Int)+1 by omega]
      grind only
  exact h J

/-!
## Counting the same entries by both orders

Write W(J,X) for the all-ones quadratic test. Its inner and outer lists both include the new vertex when we prepend i. To relate it to the edge score we have to separate the extra diagonal from the two orders of each new pair. The diagonal prescription will determine the first term. Symmetry will identify the two remaining contributions.

**Lemma 28.2 · Increment of the quadratic test.** For a correlation matrix X, prepending i changes W by D + 2R(i,J).

**Proof.** Expand the first row, which gives D + R(i,J). In the remaining rows the added column contributes Xⱼᵢ in row j. By symmetry the sum of this column is R(i,J). The other terms are precisely the old test. Collecting the two row sums gives the formula.
-/

theorem sdGlobalStep (x : SdCorr D X) (J : List I) (i : I) :
    sdGlobal (i :: J) X =
      D + 2*sdSum J (X i) + sdGlobal J X := by
  have c (L : List I) :
      sdSum L (fun j => X j i + sdSum J (X j)) =
        sdSum L (X i) + sdSum L (fun j => sdSum J (X j)) := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [sdSum, ih]
      have b := x.2.1.1 j i
      omega
  simp only [sdGlobal, sdPair, sdAtom, sdSum, Int.one_mul,
    x.2.2 i, c J]
  let z := sdSum J (fun j => sdSum J (X j))
  let w := sdSum J (X i)
  change D + w + (w + z) = D + 2*w + z
  omega

/-!
## A conservation identity

The two increments suggest adding twice the edge score to the test W. This choice is dictated by how the list was constructed. The ordered-pair sum includes both i,j and j,i, whereas the edge generator emits just one of those positions. An incorrect factor here would change the value predicted for a triangle.

**Exercise 28.3 · Eliminate the row sums.** Prove that 2G(J,X) + W(J,X) = Dn² for every vertex list J and correlation matrix X.

**Solution.** On the empty list all three quantities vanish. Prepending one vertex adds 2Dn − 2R to the doubled edge score and D + 2R to the quadratic test. The sum grows by D(2n + 1). Add that increment to the induction value Dn² and expand D(n + 1)².
-/

theorem sdBalance (x : SdCorr D X) (J : List I) :
    2*sdClique D J X + sdGlobal J X =
      D*(J.length : Int)*(J.length : Int) := by
  induction J with
  | nil => simp [sdClique, sdScore, sdComplete, sdGlobal,
      sdPair, sdSum]
  | cons i J ih =>
    rw [sdPrepend, sdGlobalStep x, List.length_cons]
    rw [show ((J.length+1 : Nat) : Int) =
      (J.length : Int)+1 by omega]
    calc
      _ = 2*sdClique D J X + sdGlobal J X +
          D*(2*(J.length : Int)+1) := by grind only
      _ = _ := by rw [ih]; grind only

/-!
## A single residual for a global certificate

An advantage of the identity is that a claim of exact optimality can now be checked using a single quadratic test, provided the candidate is feasible and the edge list is complete. This yields a simple design goal when looking for an optimizer. Seek a correlation matrix whose aggregate response in the direction of all ones vanishes.

**Exercise 28.4 · The complete graph bound.** Show that 2G(J,X) ≤ Dn², with equality exactly when the all-ones test on J is zero.

**Solution.** A correlation matrix passes every quadratic test, so W is nonnegative. In the preceding identity this makes 2G no larger than the right side. Subtracting 2G from both sides shows that equality is equivalent to a zero value of W.
-/

theorem sdCliqueBound (x : SdCorr D X) (J : List I) :
    2*sdClique D J X ≤ D*(J.length : Int)*(J.length : Int) ∧
    (2*sdClique D J X = D*(J.length : Int)*(J.length : Int) ↔
      sdGlobal J X = 0) := by
  have p : 0 ≤ sdGlobal J X := x.2.1.2 _ _
  have h := sdBalance x J
  omega

/-!
# 29. The parity information that a cut carries

The complete graph identity leaves a single unknown, the all-ones test W. For a cut we have additional structure. Every site carries a spin rather than an arbitrary row of a correlation matrix. A spin assignment has an imbalance measured by its sum. We will see precisely how this integer appears in W and how parity strengthens the graph bound.

## Evaluating the global test on an outer product

Use z for the spin sum over a list J. The same label may be read repeatedly if J has repetitions. Think of an auditor who sees the labels but has no reason to store the entire lifted matrix. Can the missing quadratic test be reconstructed from this one signed count?

Recall that the entries of the lift at scale D are D times products of the endpoint spins. The test W sums all ordered pairs in J, including the diagonal. Preserving these diagonal terms is essential. The edge score omits a pair of a position with itself, while a square of a sum includes all such terms.
-/

def sdTilt (J : List I) (f : I → Bool) :=
  sdSum J (fun i => sdSpin (f i))

/-!

**Proposition 29.1 · Imbalance as a quadratic test.** For every list J and cut f the value of W on the lift equals D z², where z is the sum of the spins.

**Proof.** Write uᵢ for the spin at i. The test vector consists of ones, so the ordered-pair summand is Duᵢuⱼ. At a fixed row i first pull out D and uᵢ from the column sum. The remaining column sum is z. Commute the row factor with z to expose a multiplier constant across rows. Summing the rows then gives D times z times the sum of u, as claimed.
-/

theorem sdLiftTest (D : Int) (J : List I) (f : I → Bool) :
    sdGlobal J (sdLift D f) =
      D*(sdTilt J f * sdTilt J f) := by
  let u := fun i => sdSpin (f i)
  have h (i j : I) : sdLift D f i j = D*(u i*u j) := by
    simp [sdLift,sdMix,sdAtom,u]
  have b (i : I) : u i * sdSum J u = sdSum J u * u i :=
    Int.mul_comm _ _
  simp only [sdGlobal,sdPair,sdAtom,Int.one_mul,h,sdExtract,b]
  <;> rfl

/-!
## An exact cut identity

Let K denote the count of crossing edges from the complete edge generator on J. We can eliminate the scale by choosing it to be one. The score of a sign lift already contains a factor of two from the conversion between an indicator and a product. The complete graph identity contributes a further factor of two. Both factors must be retained in the cut formula.

**Theorem 29.2 · All the crossing edges from one number.** For any list of length n and any cut with spin sum z, one has 4K + z² = n².

**Proof.** Apply the balance identity of Chapter 28 at scale one to the feasible lift of the cut. Its all-ones test is z² by Proposition 29.1. The lift score formula gives 2K on the list of edges. Substitute these two quantities and collect the constants.
-/

theorem sdCutIdentity (J : List I) (f : I → Bool) :
    4*sdCut (sdComplete J) f + sdTilt J f * sdTilt J f =
      (J.length : Int)*(J.length : Int) := by
  have h := sdBalance (sdLifted 1 (by decide) f) J
  rw [sdClique,sdLiftScore,sdLiftTest] at h
  simp at h
  omega

/-!
## Reading parity without a remainder convention

The sum z might be negative, so we express parity by an integer witness. A claim that z has the parity of n will mean z = n − 2k for some integer k. This way of carrying parity is particularly convenient when adjoining a vertex. A spin of one and a spin of minus one lead to different updates to the witness.

**Exercise 29.3 · A witness for the parity.** For every list and assignment exhibit an integer k with z = n − 2k.

**Solution.** For the empty list take zero. Suppose the tail already has a witness k. When the new label is true, both the length and z go up by one, so k remains valid. When it is false, the length goes up by one and z goes down by one. Taking k + 1 absorbs exactly this change.
-/

theorem sdParity (J : List I) (f : I → Bool) :
    ∃ k : Int, sdTilt J f = (J.length : Int) - 2*k := by
  unfold sdTilt
  induction J with
  | nil => exact ⟨0,by simp [sdSum]⟩
  | cons i J ih =>
    obtain ⟨k,h⟩ := ih
    rw [sdSum, h, List.length_cons]
    cases a : f i with
    | false =>
      refine ⟨k+1,?_⟩
      rw [show sdSpin false = -1 by decide]
      omega
    | true =>
      refine ⟨k,?_⟩
      rw [show sdSpin true = 1 by decide]
      omega

/-!
## A sharper certificate for odd order

On a list of odd length, the all-ones residual of a sign lift cannot vanish. We will quantify the resulting improvement to the cut bound and identify its equality condition. This should be read as information about the discrete problem. It is precisely the spin representation that lets us impose the parity restriction on the residual.

One way to audit equality would be to count the two classes separately. A second way is to use a single polynomial identity. The latter gives a short proof even when the list has repeated names and the two class sizes depend on the same label in several places.

**Exercise 29.4 · The closest possible balance.** Suppose n = 2r + 1 for some integer r. Show that 4K ≤ n² − 1 and that equality holds exactly when the spin sum is 1 or −1.

**Solution.** Write z = n − 2k using the previous exercise. The odd expression 2r + 1 − 2k cannot be zero. Its square is a positive integer and therefore at least one. Apply the cut identity. Equality is equivalent to z² = 1. Then (z − 1)(z + 1) is zero, so one factor vanishes. Conversely each of the two proposed values has square one and gives equality.
-/

theorem sdOdd (J : List I) (f : I → Bool) (r : Int)
    (a : (J.length : Int) = 2*r + 1) :
    4*sdCut (sdComplete J) f ≤
        (J.length : Int)*(J.length : Int) - 1 ∧
    (4*sdCut (sdComplete J) f =
        (J.length : Int)*(J.length : Int) - 1 ↔
      sdTilt J f = 1 ∨ sdTilt J f = -1) := by
  obtain ⟨k,h⟩ := sdParity J f
  let z := sdTilt J f
  have u : z ≠ 0 := by unfold z; omega
  have v := sdSquare z
  have p : 1 ≤ z*z := by omega
  have w := sdCutIdentity J f
  change 4*sdCut (sdComplete J) f + z*z =
      (J.length : Int)*(J.length : Int) at w
  constructor
  · omega
  constructor
  · intro b
    have j : (z-1)*(z+1) = z*z-1 := by grind only
    have c := Int.mul_eq_zero.mp
      (show (z-1)*(z+1) = 0 by omega)
    change z = 1 ∨ z = -1
    omega
  · intro b
    change z = 1 ∨ z = -1 at b
    rcases b with d | d <;> rw [d] at w <;> omega

/-!
# 30. The triangle and an exact rounding threshold

A reviewer receives an optimal correlation matrix for a triangle and is asked to turn it into a partition of the three vertices. Even on this small network there are two different questions. How well can a partition score? What fraction of the matrix score can the reviewer promise to retain? We will answer both by comparing certificates for the two domains.

**Figure 30 · Isolate one site.** The top vertex is on the other side of the cut from both lower vertices. The edge along the base stays inside a side.

Work at any even positive scale D = 2h. The three vertices will be called A, B and C. Generate their edges in that order by the complete graph convention. The first comparison uses the all-ones bound with n = 3. The second comparison uses the parity of the same list. Keeping the list fixed lets us separate a relaxation gap from any discrepancy in the recorded network.

## Designing the correlation matrix

To reach equality in the all-ones bound we would like a matrix with zero quadratic test in that direction. Consider the three signed differences of coordinates, one per edge. For a pair of distinct vertices the difference vector assigns one to its first endpoint, minus one to the second and zero elsewhere. Present the proposed matrix as a positive multiple of the sum of the three outer products.

This presentation serves two purposes. The verifier can use it as a proof of positivity on every integer test vector. Independently, the entries can be calculated by inspecting the incidence of the triangle. The scale h will be left symbolic in both calculations. An added zero outer product is used solely to write a scalar multiplication with the mixing operation of Chapter 16.
-/

inductive SdNode where
  | A | B | C
  deriving DecidableEq

def sdThree : List SdNode := [.A,.B,.C]

def sdDiff (i j : SdNode) : SdNode → Int :=
  fun k => if k = i then 1 else if k = j then -1 else 0

def sdTriangle (h : Int) : SdMat SdNode :=
  sdMix h
    (sdMix 1 (sdAtom (sdDiff .A .B))
      (sdMix 1 (sdAtom (sdDiff .A .C))
        (sdAtom (sdDiff .B .C))))
    (sdAtom (fun _ => 0))

/-!

**Proposition 30.1 · A factored triangle.** For every positive integer h the proposed matrix T is a correlation matrix at scale 2h. Its entries are 2h on the diagonal and −h everywhere off the diagonal.

**Proof.** The three difference outer products and the zero outer product are PSD. Apply the closure result at each mixing operation. For a diagonal entry exactly two incident differences have a nonzero endpoint, each with square one. For distinct vertices only their common edge contributes to the entry, with product minus one. Multiplication by h gives the claimed entries. The diagonal and the positivity of 2h complete the feasibility check.
-/

theorem sdTriangleData (h : Int) (p : 0 < h) :
    SdCorr (2*h) (sdTriangle h) ∧
    ∀ i j, sdTriangle h i j = if i = j then 2*h else -h := by
  have a : SdPSD (sdTriangle h) := by
    unfold sdTriangle
    exact sdCone h (by omega)
      (sdCone 1 (by decide) (sdAtomPSD _)
        (sdCone 1 (by decide) (sdAtomPSD _) (sdAtomPSD _)))
      (sdAtomPSD _)
  have b (i j : SdNode) :
      sdTriangle h i j = if i = j then 2*h else -h := by
    cases i <;> cases j <;>
      simp [sdTriangle,sdMix,sdAtom,sdDiff] <;> omega
  exact ⟨⟨by omega,a,fun i => by simpa using b i i⟩,b⟩

/-!
## The exact matrix optimum

Write G(X) for the score on these three edges at scale 2h. A feasible candidate with the target value will establish attainment. A separate inequality must cover every competitor, regardless of whether it comes with a factorization like the one just exhibited. We can reuse the complete graph certificate because that certificate only calls for PSD tests and diagonal data.

**Theorem 30.2 · Value of the matrix program.** For every positive h, T is feasible and has score 9h. Every correlation matrix at scale 2h has score at most 9h.

**Proof.** Use Proposition 30.1 for feasibility. Substitute the entries into the global test. The sum of all nine entries is zero, with three diagonal terms 2h and six entries −h. The equality case of the complete graph bound gives twice the score equal to 2h times nine. For an arbitrary competitor the inequality in the same bound gives twice its score at most that number.
-/

theorem sdTriangleOpt (h : Int) (p : 0 < h) :
    SdCorr (2*h) (sdTriangle h) ∧
    sdClique (2*h) sdThree (sdTriangle h) = 9*h ∧
    ∀ X : SdMat SdNode, SdCorr (2*h) X →
      sdClique (2*h) sdThree X ≤ 9*h := by
  rcases sdTriangleData h p with ⟨a,b⟩
  have z : sdGlobal sdThree (sdTriangle h) = 0 := by
    simp [sdGlobal,sdPair,sdAtom,sdSum,sdThree,b]
    <;> omega
  have j := (sdCliqueBound a sdThree).2.mpr z
  have n : (sdThree.length : Int) = 3 := by decide
  rw [n] at j
  refine ⟨a,by omega,?_⟩
  intro X x
  have w := (sdCliqueBound x sdThree).1
  rw [n] at w
  omega

/-!
## What a partition can attain

The discrete candidate isolates A and leaves B and C together. To compare its score with the matrix optimum, we will keep both the number of separated edges and the value of its lift. The former is the operational quantity. The latter uses precisely the units of the matrix program.

A direct enumeration would test all eight Boolean assignments. Instead we will apply the odd-order certificate so that the source of the improvement over the relaxation is explicit. That argument is sensitive to the restriction of a label to two values. The matrix optimum had no such restriction.
-/

def sdSolo : SdNode → Bool
  | .A => true
  | _ => false

def sdRoundScore (h : Int) (f : SdNode → Bool) :=
  sdClique (2*h) sdThree (sdLift (2*h) f)

/-!

**Exercise 30.3 · The best sign lift.** Prove that isolating A cuts two edges and gives lift score 8h. For every competing assignment prove that it cuts at most two edges and that its lift score is at most 8h, for every positive h.

**Solution.** Evaluate the three crossing indicators for the proposed assignment. Use the lift conversion to compute its score. For any competing assignment the odd-order bound gives four times its cut count at most 3² − 1, hence at most eight. Multiply the count bound by the positive conversion factor 2 times 2h and apply the lift formula again.
-/

theorem sdTriangleCut (h : Int) (p : 0 < h) :
    sdCut (sdComplete sdThree) sdSolo = 2 ∧
    sdRoundScore h sdSolo = 8*h ∧
    ∀ f : SdNode → Bool, sdCut (sdComplete sdThree) f ≤ 2 ∧
      sdRoundScore h f ≤ 8*h := by
  have z : sdCut (sdComplete sdThree) sdSolo = 2 := by decide
  refine ⟨z,?_,?_⟩
  · rw [sdRoundScore,sdClique,sdLiftScore,z]
    omega
  intro f
  have u := (sdOdd sdThree f 1 (by decide)).1
  rw [show (sdThree.length : Int) = 3 by decide] at u
  have b : sdCut (sdComplete sdThree) f ≤ 2 := by omega
  refine ⟨b,?_⟩
  rw [sdRoundScore,sdClique,sdLiftScore]
  have a := Int.mul_le_mul_of_nonneg_left b
    (show 0 ≤ 2*(2*h) by omega)
  omega

/-!
## A guarantee for a rounding rule

A deterministic rounding rule in this final test takes any matrix on the three named vertices and returns a Boolean assignment. It is free to examine every entry and to perform an arbitrary computation. A guarantee of fraction p/q, with q positive, asks that q times the lift score of the returned assignment be at least p times the original score on every feasible input.

This definition is local to the fixed triangle. It places no runtime requirement on the rule and makes no assertion about performance on other networks. It is also a different question from comparing a returned cut with the best discrete cut. Here a rule may recover a best cut and still have to explain a shortfall relative to the matrix input.

**Exercise 30.4 · The exact threshold.** Prove that the constant rule isolating A retains at least eight ninths of every feasible input score. Conversely, for any deterministic rule and positive integers p,q with 8q < 9p, exhibit a feasible input on which the rule fails to retain p/q of the score.

**Solution.** The constant rule earns 8h and the input score is at most 9h, giving the guarantee after multiplication by nine. For the converse submit T itself. Its score is 9h and the lift score of any output is at most 8h. Multiply that bound by the positive q. Multiplying 8q < 9p by positive h gives the strict failure after reordering factors.
-/

theorem sdThreshold (h : Int) (a : 0 < h) :
    (∀ X : SdMat SdNode, SdCorr (2*h) X →
      8*sdClique (2*h) sdThree X ≤ 9*sdRoundScore h sdSolo) ∧
    ∀ R : SdMat SdNode → SdNode → Bool,
      ∀ p q : Int, 0 < p → 0 < q → 8*q < 9*p →
        ∃ X, SdCorr (2*h) X ∧
          q*sdRoundScore h (R X) < p*sdClique (2*h) sdThree X := by
  rcases sdTriangleOpt h a with ⟨t,e,b⟩
  rcases sdTriangleCut h a with ⟨_,z,w⟩
  constructor
  · intro X x
    have u := b X x
    rw [z]
    omega
  intro R p q _ v k
  refine ⟨sdTriangle h,t,?_⟩
  rw [e]
  have m := Int.mul_le_mul_of_nonneg_left
    (w (R (sdTriangle h))).2 (Int.le_of_lt v)
  have j := Int.mul_lt_mul_of_pos_right k a
  calc
    _ ≤ q*(8*h) := m
    _ = (8*q)*h := by ac_rfl
    _ < (9*p)*h := j
    _ = _ := by ac_rfl

end

/-!
# 31. Reading a polynomial certificate

A solver returns a list of polynomials and asks us to trust that the sum of their squares equals a target. The entries have many terms, some of which cancel only across different squares. A useful verifier should be able to reject a missing term, accept harmless changes of order and explain which quantity has actually been certified. We will build enough of such a verifier to follow the entire argument from a list of coefficients to a bound at an arbitrary feasible point.

Our scalars and evaluation points are rational. A point x assigns a rational number to each variable numbered from zero. Each term we write uses finitely many of these numbers. This choice gives us signed quantities, exact division where needed and an ordered domain for optimization. The scope of the proofs is rational throughout these chapters. Extending an optimization guarantee to a larger domain would require an argument covering that domain.

## The address of a monomial

An address is a finite list of natural exponents in variable order. The empty address denotes one. To evaluate a nonempty address take the first coordinate to the first exponent and multiply by the evaluation of the remaining address on the shifted point. Thus the address with entries two, zero, one represents x₀² x₂. The zero in the middle is significant for locating the last variable.
-/

abbrev SosPoint := Nat → Rat
abbrev SosKey := List Nat

def sosMon : SosKey → SosPoint → Rat
  | [], _ => 1
  | i :: a, x => x 0 ^ i * sosMon a (fun k => x (k+1))

def sosJoin : SosKey → SosKey → SosKey
  | [], b => b
  | i :: a, [] => i :: a
  | i :: a, j :: b => (i+j) :: sosJoin a b

/-!

**Lemma 31.1 · One variable at a time.** For any rational z and natural i and j the power with exponent i+j is the product of the powers with exponents i and j.

**Proof.** Induct on j. At zero the second power is one. At a successor remove one factor z from the power on the left, apply the induction identity and associate the last z with the second factor.
-/

theorem sosPow (z : Rat) (i j : Nat) :
    z ^ (i+j) = z ^ i * z ^ j := by
  induction j with
  | zero => simp [Rat.pow_zero]
  | succ j ih =>
    rw [Nat.add_succ,Rat.pow_succ,ih,Rat.mul_assoc,Rat.pow_succ]

/-!
## What a product routine must do

The join operation adds exponents in corresponding positions until one list ends and retains the other suffix. This rule is intended for use across lists that have been generated independently. For example, one factor might be a constant or depend only on the first coordinate, while the other uses several later coordinates.

**Theorem 31.2 · Multiplication by joining.** For every pair of addresses a and b and every point x, evaluation at their join equals the product of the evaluations at a and b.

**Proof.** Induct on a, keeping b and x free. For empty a the extra factor is one. For nonempty a and empty b it is again one on the other side. Otherwise use the power lemma at coordinate zero and the induction hypothesis on the two suffixes at the shifted point. Rearrange the four factors, grouping each initial power with its own suffix evaluation.
-/

theorem sosJoinEval (a b : SosKey) (x : SosPoint) :
    sosMon (sosJoin a b) x = sosMon a x * sosMon b x := by
  induction a generalizing b x with
  | nil => simp [sosJoin,sosMon]
  | cons i a ih =>
    cases b with
    | nil => simp [sosJoin,sosMon]
    | cons j b =>
      simp only [sosJoin,sosMon,sosPow,ih]
      grind

/-!
## Two levels of equality

In a coefficient table we want to compare addresses as finite strings. In an evaluation argument we want to compare functions at a point. The next exercises separate these two tests. The difference matters when independently written programs choose how many coordinates to print for each term.

**Exercise 31.3 · Reversing the factors.** Show that joining a with b gives exactly the same address as joining b with a, including when their lengths differ.

**Solution.** Induct on a with arbitrary b. If one list is empty both orders return the other list, as seen by inspecting its first constructor. Otherwise the first entries agree by commutativity of natural addition and the tails agree by induction.
-/

theorem sosJoinSwap (a b : SosKey) :
    sosJoin a b = sosJoin b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons i a ih =>
    cases b with
    | nil => rfl
    | cons j b => simp only [sosJoin,ih b,Nat.add_comm i j]

/-!

**Exercise 31.4 · Padding at the far end.** Show that the empty address and the one-entry address containing zero are unequal yet give equal values at every point.

**Solution.** The lists have different constructors. The nonempty evaluation is a zeroth power times the value of the empty suffix, so it too is one. A matching rule that requires literal address equality should therefore be used as a sufficient test. This example prevents an inference of disagreement of values solely from disagreement of addresses.
-/

theorem sosPadding :
    ([] : SosKey) ≠ [0] ∧ ∀ x, sosMon [] x = sosMon [0] x := by
  constructor
  · decide
  · intro x
    simp [sosMon,Rat.pow_zero]

/-!
# 32. A finite sum that remembers every occurrence

The square of a polynomial has two indices for its terms. A sum of such squares adds a third index. Extracting a single coefficient from the result adds a test on pairs of indices. Proofs about these expressions often spend more effort moving finite sums than handling inequalities. We will set out the rules for those moves before constructing the Gram matrix.

A list is a useful choice of indexing object. The verifier can examine every occurrence even if a coefficient is zero or if two entries happen to refer to the same exponent. We will request a list without duplicates only in places where each label must be charged exactly once. In numerical work the order of summation might need attention. Here every displayed total is in rational arithmetic.

## A summation convention

Write T over a list for the sum obtained by evaluating a function at its successive entries. On an empty list the total is zero. On a nonempty list take the value at the first entry plus the total on the remaining list. The type of an entry is arbitrary. In applications an entry might be a polynomial, a matrix index or a pair of an exponent address and a coefficient.
-/

def sosTotal {A : Type} : List A → (A → Rat) → Rat
  | [], _ => 0
  | u :: us, f => f u + sosTotal us f

/-!

**Exercise 32.1 · Vanishing on the list.** If f is zero on each entry in a list s, prove that its total is zero. Require no information about its values elsewhere.

**Solution.** Induct on the list. The empty total is zero. At a first entry use the vanishing condition on that entry. Restrict it to the remaining list and use induction. The two zero contributions add to zero.
-/

theorem sosNull {A : Type} (s : List A) (f : A → Rat)
    (h : ∀ t ∈ s, f t = 0) : sosTotal s f = 0 := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    rw [sosTotal,h t (by simp),ih,Rat.zero_add]
    exact fun u p => h u (List.mem_cons_of_mem t p)

/-!

**Lemma 32.2 · Separate two charges.** The total of a pointwise sum of functions f and g is the sum of their totals on the same list.

**Proof.** The empty case uses zero plus zero. At a first entry expand the pointwise sum and substitute the induction formula for the tail. Collect first the two f contributions and then the two g contributions using associativity and commutativity of rational addition.
-/

theorem sosAdd {A : Type} (s : List A) (f g : A → Rat) :
    sosTotal s (fun t => f t + g t) =
      sosTotal s f + sosTotal s g := by
  induction s with
  | nil => exact (Rat.zero_add 0).symm
  | cons t ts ih =>
    simp only [sosTotal,ih]
    grind

/-!
A frequent source of errors when moving a factor across a sum is that the proposed factor still depends on the variable of summation. We avoid that problem by supplying the gain as a scalar parameter external to the function being summed. We give both orientations of multiplication to simplify use inside larger expressions.

**Exercise 32.3 · An external scalar.** Show that a constant rational multiplier on the left or on the right inside a total can be moved outside on the same side.

**Solution.** Induct on the list for both identities together. Each empty expression is zero. With a first entry, use the two induction identities on the tail and distribute the external multiplier across the total of first entry and tail, once from each side.
-/

theorem sosGain {A : Type} (s : List A) (c : Rat) (f : A → Rat) :
    sosTotal s (fun t => c * f t) = c * sosTotal s f ∧
    sosTotal s (fun t => f t * c) = sosTotal s f * c := by
  induction s with
  | nil => simp [sosTotal]
  | cons t ts ih =>
    simp only [sosTotal,ih.1,ih.2,Rat.mul_add,Rat.add_mul]
    exact ⟨True.intro,True.intro⟩

/-!
## Reading a rectangular table by columns

Imagine a rectangular table of payments. In one order we total the entries of each row and then add the answers. In the other order an entry is charged to its column. The two index types need not coincide. In particular one axis may be a list of terms while the other is a list of addresses to be checked.

**Theorem 32.4 · Exchange of totals.** For any lists r and s and rational table f(i,j), taking the total over s first and then over r equals taking the total over r first and then over s.

**Proof.** Induct on r. An empty row list gives zero by definition on one side and by summing zeros on the other. At a new row split every column total into its first entry and the tail column total. Separation of two charges then extracts the entire first row. The remaining rectangular totals agree by induction, giving precisely the expression in row order.
-/

theorem sosExchange {A B : Type} (r : List A) (s : List B)
    (f : A → B → Rat) :
    sosTotal r (fun i => sosTotal s (f i)) =
      sosTotal s (fun j => sosTotal r (fun i => f i j)) := by
  induction r with
  | nil => exact (sosNull s (fun _ => 0) (by simp)).symm
  | cons i is ih =>
    simp only [sosTotal,ih]
    exact (sosAdd s (f i)
      (fun j => sosTotal is (fun k => f k j))).symm

/-!
# 33. A product routine with a proof

We now store a polynomial as a list of pairs. The first component is an exponent address and the second a rational coefficient. Its value is the total of coefficient times monomial value. This format allows an input file to contain several contributions at one address. Think of a large polynomial assembled from smaller blocks by different authors. Requiring all cancellations to have been carried out before verification would place an extra demand on whoever produced the file.

**Figure 33 · A product file.** Multiply every term from the first list by every term from the second. Like monomials can still occur at several positions.

## Joining two files

The output of addition will be simple concatenation. To discuss multiplication we will also need the effect of concatenating a variable number of rows. We first prove the rules for arbitrary rational charges, so that the very same code can later be read with a coefficient test in place of an evaluation.
-/

abbrev SosTerm := SosKey × Rat
abbrev SosPoly := List SosTerm

def sosEval (p : SosPoly) (x : SosPoint) :=
  sosTotal p (fun t => t.2 * sosMon t.1 x)

/-!

**Lemma 33.1 · Add a block.** For every rational charge f the total on two lists concatenated in order equals the sum of their totals.

**Proof.** Induct on the first list. Without a first block, adding zero to the second total leaves it unchanged. On a nonempty first block the first contribution is common to both descriptions. Apply induction to the shorter concatenation and associate this contribution with the remainder of the first block.
-/

theorem sosAppend {A : Type} (r s : List A) (f : A → Rat) :
    sosTotal (r ++ s) f = sosTotal r f + sosTotal s f := by
  induction r with
  | nil => exact (Rat.zero_add _).symm
  | cons i is ih => simp [sosTotal,ih,Rat.add_assoc]

/-!
For a matrix of terms the symbol map means transforming each entry once. The operation flatMap first transforms each entry of a list into a whole list and then concatenates the results. We need both to reason about a file where each pair of terms gives rise to one output term.

**Exercise 33.2 · Transform a list.** For any function g and any rational charge f on its output type, show that summing f on the mapped list gives the total of i ↦ f(g(i)) on the original list.

**Solution.** Both empty totals vanish. For a nonempty list the first mapped entry has charge f(g(i)) and the two tail totals agree by induction. Add the common first charge.
-/

theorem sosMap {A B : Type} (r : List A) (g : A → B)
    (f : B → Rat) :
    sosTotal (r.map g) f = sosTotal r (fun i => f (g i)) := by
  induction r with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,sosTotal,ih]

/-!

**Exercise 33.3 · Produce one row per entry.** Suppose g assigns a list to each entry i. Show that the total of f on the concatenation of these lists equals the total over i of the individual row totals.

**Solution.** Induct on the input list. The empty concatenation has total zero. A new first entry prefixes its entire row. By the block lemma the new total is the row total plus the old one. Substitute the induction identity for the old total.
-/

theorem sosRows {A B : Type} (r : List A) (g : A → List B)
    (f : B → Rat) :
    sosTotal (r.flatMap g) f =
      sosTotal r (fun i => sosTotal (g i) f) := by
  induction r with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,sosAppend,ih,sosTotal]

/-!
## Distributivity as an implementation contract

For each term u in p output a row of products with all terms v in q. Join the two addresses and multiply their coefficients. In particular a square uses ordered pairs. There is no test in the routine to see whether we encountered a given address before. The absence of such a test is useful for connecting a matrix calculation to this product.
-/

def sosProduct (p q : SosPoly) : SosPoly :=
  p.flatMap fun u => q.map fun v =>
    (sosJoin u.1 v.1, u.2 * v.2)

/-!

**Theorem 33.4 · Evaluation of a product.** At every rational point, the polynomial file produced from p and q by this routine evaluates to the product of their values.

**Proof.** Use the two exercises to write the evaluation as an outer sum over p of inner sums over q. The join theorem identifies the monomial in each term. Rearrange factors so that the value contributed by u stands to the left of the value contributed by v. The first is constant in the inner total and can be extracted. The entire evaluation of q is now constant on the right of the outer total. Extract it as well.
-/

theorem sosProductEval (p q : SosPoly) (x : SosPoint) :
    sosEval (sosProduct p q) x = sosEval p x * sosEval q x := by
  let f := fun t : SosTerm => t.2 * sosMon t.1 x
  have h (u v : SosTerm) :
      u.2*v.2 * sosMon (sosJoin u.1 v.1) x = f u * f v := by
    rw [sosJoinEval]
    unfold f
    grind
  unfold sosEval sosProduct
  simp only [sosRows,sosMap,h]
  have k (u : SosTerm) := (sosGain q (f u) f).1
  simp only [k]
  exact (sosGain p (sosTotal q f) f).2

/-!
# 34. Matching every relevant coefficient

A program submits two long polynomial files and a list of exponent addresses to check. At each address on this list the two recorded totals agree. Should the verifier accept? The submitted list itself needs scrutiny. In particular, the author of a faulty file might have omitted just the address where an unintended term survives.

We will use a list K of addresses as the set of columns of a ledger. Each input term supplies one row. It writes its coefficient in the appropriate column and zero elsewhere. The coefficient at an address a is the total in column a, even if the terms supplying this total have opposite signs. We ask that K have no duplicates and that every term address of both files be present. These are conditions on a proposed certificate, so there is no need to trust an address generation algorithm.

## A single row

Let hit(t,a) be the entry of row t in column a. To read the value of the polynomial, multiply each column by its monomial value. We will first reason about summation on such weighted rows and then about the corresponding columns. The initial lemma will also establish how to substitute an equality valid only on the summation list.
-/

def sosHit (t : SosTerm) (a : SosKey) : Rat :=
  if t.1 = a then t.2 else 0

def sosCoeff (p : SosPoly) (a : SosKey) :=
  sosTotal p (fun t => sosHit t a)

def sosCovers (K : List SosKey) (p : SosPoly) :=
  ∀ t ∈ p, t.1 ∈ K

/-!

**Exercise 34.1 · Local equality.** Prove that equality of two charges f and g on all entries of a list s suffices for equality of the corresponding totals.

**Solution.** Induct on s. Empty totals agree. At a new first entry the assumption identifies its two charges and restricts to the same condition on the tail. Apply induction and add the equal charges.
-/

theorem sosOn {A : Type} (s : List A) (f g : A → Rat)
    (h : ∀ t ∈ s, f t = g t) : sosTotal s f = sosTotal s g := by
  induction s with
  | nil => rfl
  | cons t ts ih =>
    rw [sosTotal,sosTotal,h t (by simp),ih]
    exact fun u p => h u (List.mem_cons_of_mem t p)

/-!

**Lemma 34.2 · Charge a term once.** If K has no duplicates and contains the address of a term t, then summing hit(t,a) times the monomial at a over K gives exactly the contribution of t to evaluation at x.

**Proof.** Induct on the list of columns. The empty case contradicts membership. If the first address is that of t, the head gives the desired value and all remaining charges vanish by absence of duplicates. Otherwise the first charge vanishes, the address is in the remaining list and induction on that list gives the desired total.
-/

theorem sosOnce (K : List SosKey) (t : SosTerm) (x : SosPoint)
    (d : K.Nodup) (m : t.1 ∈ K) :
    sosTotal K (fun a => sosHit t a * sosMon a x) =
      t.2 * sosMon t.1 x := by
  induction K with
  | nil => simp at m
  | cons a as ih =>
    rcases List.nodup_cons.mp d with ⟨r,s⟩
    rw [sosTotal]
    by_cases h : t.1 = a
    · have z := sosNull as (fun b => sosHit t b * sosMon b x)
        (by
          intro b p
          have n : t.1 ≠ b := by
            intro e
            apply r
            rw [← h,e]
            exact p
          simp [sosHit,n])
      rw [z,Rat.add_zero]
      simp [sosHit,h]
    · have p : t.1 ∈ as := (List.mem_cons.mp m).resolve_left h
      rw [ih s p]
      simp [sosHit,h,Rat.zero_add]

/-!
## Turn the ledger on its side

The product of an entire coefficient and a monomial value is a column summary. The next theorem turns these summaries back into an evaluation rule. It applies unchanged to a product file, where each ordered pair of factors made a separate entry. The proof uses no assumption about the signs of the column totals.

**Theorem 34.3 · Reconstructing a polynomial.** Let K be duplicate free and cover the addresses in p. The sum over K of the coefficient at a times its monomial value at x equals evaluation of p at x.

**Proof.** Write each weighted coefficient as a total over p by bringing the monomial value into its column as a right multiplier. Exchange the two finite totals. At every row the coverage hypothesis permits use of the previous lemma. Replace the inner total by that term's contribution to evaluation, using local equality on p.
-/

theorem sosGather (K : List SosKey) (p : SosPoly) (x : SosPoint)
    (d : K.Nodup) (c : sosCovers K p) :
    sosTotal K (fun a => sosCoeff p a * sosMon a x) =
      sosEval p x := by
  let f := fun a t => sosHit t a * sosMon a x
  have h (a : SosKey) :
      sosCoeff p a * sosMon a x = sosTotal p (f a) :=
    (sosGain p (sosMon a x) (fun t => sosHit t a)).2.symm
  simp only [h]
  rw [sosExchange K p f]
  exact sosOn p _ _ (fun t m => sosOnce K t x d (c t m))

/-!
## The certificate relation

Package the checks together. A match on K requires a duplicate free K, coverage of p and q and equality of all their coefficients indexed by K. This is a sufficient specification of a successful comparison. In particular the padding example warns us against using rejection to infer that some rational point separates two polynomials.
-/

def sosMatch (K : List SosKey) (p q : SosPoly) :=
  K.Nodup ∧ sosCovers K p ∧ sosCovers K q ∧
    ∀ a ∈ K, sosCoeff p a = sosCoeff q a

/-!

**Exercise 34.4 · Sound comparison.** If p and q match on K, prove that their evaluations agree at every rational point.

**Solution.** Reconstruct both evaluations from the same K. At each listed address the two coefficients agree by hypothesis and the monomial multiplier is common. Local equality identifies the totals.
-/

theorem sosMatchEval (K : List SosKey) (p q : SosPoly)
    (h : sosMatch K p q) (x : SosPoint) :
    sosEval p x = sosEval q x := by
  rcases h with ⟨d,c,e,m⟩
  rw [← sosGather K p x d c,← sosGather K q x d e]
  apply sosOn
  intro a ha
  rw [m a ha]

/-!
# 35. What a list of squares proves

Suppose our target is intended to measure a squared discrepancy. One candidate certificate consists of a list of residual polynomials. At each input we would like to conclude that the target is nonnegative. In an interpolation or feasibility problem we also care about the exceptional inputs where the target is exactly zero. Can these be read from the certificate without expanding the target again?

The algebraic part of verification will compare the target with the concatenation of the product files for the individual squares. The order part places a lower bound on that concatenation and describes its zero set. These two jobs use different properties of the number system. The first uses the behavior of products and sums. The second needs an order and information about when a product can be zero.

## From signs to residuals

In the next two statements a residual can be any rational number. Take particular care with a negative residual. The lower bound on its square must still account for it. Call the total of the squares of a rational function on a list its energy on the list.
-/

def sosEnergy {A : Type} (s : List A) (f : A → Rat) :=
  sosTotal s (fun u => f u * f u)

/-!

**Exercise 35.1 · A single square.** Prove that the square of any rational u is nonnegative and that it vanishes exactly when u is zero.

**Solution.** If u is nonnegative, multiply two nonnegative factors. Otherwise use the two factors −u, whose product is the same. A zero product in the rationals forces at least one of the identical factors to vanish, and zero squared is zero.
-/

theorem sosSquare (u : Rat) :
    0 ≤ u*u ∧ (u*u = 0 ↔ u = 0) := by
  constructor
  · by_cases h : 0 ≤ u
    · exact Rat.mul_nonneg h h
    · have p : 0 ≤ -u := by grind
      have q := Rat.mul_nonneg p p
      grind
  · rw [Rat.mul_eq_zero,or_self]

/-!

**Theorem 35.2 · Detect every residual.** For any list s and function f its energy is nonnegative. This energy equals zero if and only if f vanishes on every member of s.

**Proof.** Induct on the list. An empty sum is zero and the condition on its entries is vacuous. A nonempty energy is the square at its first entry plus the energy on the remaining list. Both terms are nonnegative by the exercise and induction. Their sum is zero precisely when both are zero. Substitute the individual zero criteria and combine the condition on the first entry with the condition on the tail.
-/

theorem sosEnergySpec {A : Type} (s : List A) (f : A → Rat) :
    0 ≤ sosEnergy s f ∧
    (sosEnergy s f = 0 ↔ ∀ t ∈ s, f t = 0) := by
  induction s with
  | nil => exact ⟨Rat.le_refl,by simp [sosEnergy,sosTotal]⟩
  | cons t ts ih =>
    have h := sosSquare (f t)
    change 0 ≤ f t*f t + sosEnergy ts f ∧
      (f t*f t + sosEnergy ts f = 0 ↔ _)
    refine ⟨Rat.add_nonneg h.1 ih.1,?_⟩
    rw [List.forall_mem_cons,← h.2,← ih.2]
    grind

/-!
## Expanding a certificate

Take a list F of polynomials. The file Squares(F) is obtained by computing the product of each member with itself and concatenating the resulting blocks. This describes an unweighted sum of squares. For a separate application one might want arbitrary positive rational weights in front of the squares. We keep that decision distinct from the construction of this file.
-/

def sosSquares (F : List SosPoly) : SosPoly :=
  F.flatMap fun p => sosProduct p p

/-!

**Exercise 35.3 · The value of a square file.** Prove that the evaluation of Squares(F) at x is the energy on F of the individual evaluations at x.

**Solution.** By the rule for a row per entry the file evaluation is the total of the individual product evaluations. Apply the product theorem at each entry. This gives precisely the energy formula.
-/

theorem sosFile (F : List SosPoly) (x : SosPoint) :
    sosEval (sosSquares F) x =
      sosEnergy F (fun p => sosEval p x) := by
  unfold sosSquares sosEval
  rw [sosRows]
  exact sosOn F _ _ (fun p _ => sosProductEval p p x)

/-!
## Certification and extraction

A verifier can now take a proposed address list and residual file together. The following guarantee includes both the inequality and its equality conditions. It does not require the verifier to answer whether the residual equations themselves have a common solution. For context on the separate problem of producing exact certificates, read the RealCertify paper of Magron and Safey El Din. Track which domain is used for the coefficients and which domain is used in the positivity question.

**Theorem 35.4 · A verified sum of squares.** Suppose p matches Squares(F) on K. At each rational point x its value is nonnegative and is zero exactly when every polynomial listed in F vanishes at x.

**Proof.** The matching theorem replaces the value of p by the value of the square file. The previous exercise rewrites the latter as an energy. The energy theorem gives both nonnegativity and the simultaneous vanishing test, including the case of an empty residual list.
-/

theorem sosCertified (K : List SosKey) (p : SosPoly)
    (F : List SosPoly) (h : sosMatch K p (sosSquares F))
    (x : SosPoint) :
    0 ≤ sosEval p x ∧
    (sosEval p x = 0 ↔ ∀ q ∈ F, sosEval q x = 0) := by
  rw [sosMatchEval K p _ h x,sosFile]
  exact sosEnergySpec F (fun q => sosEval q x)

/-!
# 36. The matrix behind the residuals

A long list of residuals may reuse the same few monomials. Suppose we agree on a common basis list B and write the coefficients of each residual as a row of A. What single matrix would preserve the sum of their squares? We first forget that the intended input vector consists of monomial values. Treat its coordinates as arbitrary rationals. This will expose the positive semidefinite constraint separately from the polynomial identities.

The index list B could consist of natural numbers naming columns of A. For a small hand example we might instead give each column a symbolic label. Another list R names the residual rows. We write A(r,i) for a coefficient. Define L(B,a,u) by summing a(i)u(i) over B. Define the form Q on B at u by summing Q(i,j)u(i)u(j) over all ordered pairs of entries. We will use the symbol PSD on B for the condition of symmetry together with nonnegativity of this form for every rational vector u.

## A single residual

The square contributed by a single row has a coefficient at every ordered pair of positions. We ask for a formula that will remain useful even when the same monomial arises from several different pairs. For that reason we continue to keep the two positions separate.
-/

def sosLin {I : Type} (B : List I) (a u : I → Rat) :=
  sosTotal B (fun i => a i * u i)

def sosForm {I : Type} (B : List I) (Q : I → I → Rat)
    (u : I → Rat) :=
  sosTotal B (fun i =>
    sosTotal B (fun j => Q i j * (u i * u j)))

def sosPSD {I : Type} (B : List I) (Q : I → I → Rat) :=
  (∀ i j, Q i j = Q j i) ∧ ∀ u, 0 ≤ sosForm B Q u

/-!

**Lemma 36.1 · Outer product.** For any row a and input u, the form of the matrix with entries a(i)a(j) on B is the square of L(B,a,u).

**Proof.** In the summand for i and j regroup the factors as a(i)u(i) times a(j)u(j). For fixed i the first factor is constant across the inner sum. Its extraction gives a(i)u(i) times L(B,a,u). Extract this common right factor L(B,a,u) from the outer sum. The remaining sum is L(B,a,u) itself.
-/

theorem sosOuter {I : Type} (B : List I) (a u : I → Rat) :
    sosForm B (fun i j => a i*a j) u =
      sosLin B a u * sosLin B a u := by
  let f := fun i => a i*u i
  have h (i j : I) :
      a i*a j * (u i*u j) = f i * f j := by
    unfold f
    grind
  have k (i : I) := (sosGain B (f i) f).1
  unfold sosForm
  simp only [h,k]
  exact (sosGain B (sosTotal B f) f).2

/-!

**Exercise 36.2 · Form of a sum.** Prove that the form at u of the entrywise sum of matrices P and Q equals the sum of their forms at u. Symmetry of either matrix is unnecessary.

**Solution.** Distribute the product of coordinates over the sum of the two entries. Apply separation of totals to the inner sum for each fixed i, then to the outer sum.
-/

theorem sosFormAdd {I : Type} (B : List I)
    (P Q : I → I → Rat) (u : I → Rat) :
    sosForm B (fun i j => P i j + Q i j) u =
      sosForm B P u + sosForm B Q u := by
  simp only [sosForm,Rat.add_mul,sosAdd]

/-!
## From rows to the Gram matrix

Define G(i,j) to be the total over R of A(r,i)A(r,j). There are two possible directions of a factorization argument. Here the verifier has the rows and must justify the properties of G. Inferring rational rows from a matrix presented without them would be a different task. Keeping the direction visible avoids importing an unstated square root operation into a rational calculation.
-/

def sosGram {D I : Type} (R : List D) (A : D → I → Rat)
    (i j : I) := sosTotal R (fun r => A r i * A r j)

/-!

**Exercise 36.3 · Symmetry on all indices.** For the given rows show G(i,j) = G(j,i) for arbitrary i and j, including those outside a proposed basis list.

**Solution.** Both totals use R. At each row the two products differ only in the order of the factors. Commutativity and local equality give the result.
-/

theorem sosSym {D I : Type} (R : List D) (A : D → I → Rat)
    (i j : I) : sosGram R A i j = sosGram R A j i :=
  sosOn R _ _ (fun _ _ => Rat.mul_comm _ _)

/-!

**Theorem 36.4 · A Gram certificate.** For every B, R and A the form of G at every u equals the energy on R of the residuals r ↦ L(B,A(r,·),u). The matrix G is PSD on B.

**Proof.** Induct on R for the identity. With no rows every matrix entry is zero, hence each inner sum and the outer sum vanish. With a first row the matrix is its outer product plus the Gram matrix on the tail. Use addition of forms, the outer product identity and induction. This gives the square of the first residual plus exactly the remaining energy. Symmetry follows from the preceding exercise, and the energy theorem supplies nonnegativity at every u.
-/

theorem sosGramProof {D I : Type} (B : List I) (R : List D)
    (A : D → I → Rat) :
    (∀ u, sosForm B (sosGram R A) u =
      sosEnergy R (fun r => sosLin B (A r) u)) ∧
    sosPSD B (sosGram R A) := by
  have e (u : I → Rat) : sosForm B (sosGram R A) u =
      sosEnergy R (fun r => sosLin B (A r) u) := by
    induction R with
    | nil =>
      apply sosNull
      intro i _
      apply sosNull
      intro j _
      exact Rat.zero_mul _
    | cons r rs ih =>
      change sosForm B
        (fun i j => A r i*A r j + sosGram rs A i j) u = _
      rw [sosFormAdd,sosOuter,ih]
      rfl
  refine ⟨e,sosSym R A,?_⟩
  intro u
  rw [e]
  exact (sosEnergySpec _ _).1

/-!
# 37. The linear equations of a Gram search

A basis B has been chosen. Each index i of the matrix names a monomial with address a(i). A candidate matrix Q now arrives. What are the equations imposed on its entries by the target polynomial? It is useful to separate this question from how the matrix was found. A candidate may have come from a factor search, from a rational correction to numerical data or from symmetry considerations.

**Figure 37 · A coefficient receives three entries.** The exponents in the row and column labels add to two on the marked antidiagonal. All three positions contribute to that coefficient.

Generate a polynomial file by making one term for every ordered pair i,j from B. Its address is the join of a(i) and a(j), and its coefficient is Q(i,j). Call this the image of Q. To describe a coefficient equation we will use a test that returns Q(i,j) if that join equals a given address b and zero otherwise.

## Contributions to one address

With a repeated basis element the corresponding matrix entries are still counted at their respective positions. To use a fixed address table in practice, choose an exponent length and print every variable through that position, including zero entries. Our comparison theorem asks for literal matches in the resulting files. It makes no assertion that a particular proposed basis is large enough.
-/

def sosImage {I : Type} (B : List I) (a : I → SosKey)
    (Q : I → I → Rat) : SosPoly :=
  B.flatMap fun i => B.map fun j =>
    (sosJoin (a i) (a j), Q i j)

/-!

**Lemma 37.1 · A coefficient equation.** For any address b the coefficient at b of the image equals the double total over B of Q(i,j) when the join is b and zero otherwise.

**Proof.** Compute the coefficient by summing the hit test. The rule for a row per entry puts the outer total over i. The mapping rule puts the inner total over j. On the produced pair, the hit test checks precisely the stated join and returns the corresponding matrix entry on success.
-/

theorem sosImageCoeff {I : Type} (B : List I)
    (a : I → SosKey) (Q : I → I → Rat) (b : SosKey) :
    sosCoeff (sosImage B a Q) b =
      sosTotal B (fun i => sosTotal B (fun j =>
        if sosJoin (a i) (a j) = b then Q i j else 0)) := by
  simp only [sosCoeff,sosImage,sosRows,sosMap,sosHit]

/-!
## Testing the form on a special vector

For a rational assignment x form the vector z with entry i given by the monomial at a(i) evaluated at x. The positivity requirement on Q ranges over a general input u. In a polynomial certificate it will be used on just these z vectors. Whether positivity on those special vectors is sufficient to force PSD is a separate question. We will investigate the distinction using a quartic in the next chapter.

**Exercise 37.2 · Evaluation of the image.** Prove that the value of the image at x equals the form of Q at the monomial vector z, with no positivity or symmetry hypotheses.

**Solution.** Move both totals to their source lists as for the coefficient equation. Here the test on a term is evaluation, so the summand is Q(i,j) times the value at the joined address. Use the join theorem to replace that value by z(i)z(j). This gives the form on B.
-/

theorem sosImageValue {I : Type} (B : List I)
    (a : I → SosKey) (Q : I → I → Rat) (x : SosPoint) :
    sosEval (sosImage B a Q) x =
      sosForm B Q (fun i => sosMon (a i) x) := by
  simp only [sosEval,sosImage,sosRows,sosMap,sosJoinEval,sosForm]

/-!
At this stage the verifier has two logically distinct checks. It must certify that the image matches the target and it must have a valid PSD argument for Q. A residual for an approximate coefficient comparison is outside this contract. If such a residual matters, a separate bound on its contribution at each point is needed.

**Theorem 37.3 · Soundness of the Gram search.** For any matrix Q that is PSD on B and any p matching its image on K, the value of p is nonnegative at every rational assignment.

**Proof.** Replace p at the assignment by its matched image. Evaluate that image by the preceding exercise. Apply the nonnegativity part of the PSD hypothesis to the resulting monomial vector.
-/

theorem sosGramSafe {I : Type} (B : List I) (a : I → SosKey)
    (Q : I → I → Rat) (p : SosPoly) (K : List SosKey)
    (d : sosPSD B Q) (h : sosMatch K p (sosImage B a Q))
    (x : SosPoint) : 0 ≤ sosEval p x := by
  rw [sosMatchEval K p _ h x,sosImageValue]
  exact d.2 _

/-!
## Recovering individual squares

Suppose a verifier also has rows A exhibiting a factorization. This offers more information than a test of the sign. We can ask how to recognize a point where the bound is attained. Construct each residual at the point by evaluating its row on the monomial vector, keeping the original row labels available for diagnosis.

**Exercise 37.4 · A zero test from the factor.** Let p match the image of the Gram matrix of rows R and A on K. Show that p evaluates to zero at x exactly when each listed row has zero linear value on the monomial vector at x.

**Solution.** Match evaluations and use the image formula. The Gram certificate rewrites this form as the energy of the indicated row values. Apply the zero criterion for energy. No rank assumption or removal of linearly dependent rows is required.
-/

theorem sosGramRoot {D I : Type} (B : List I) (a : I → SosKey)
    (R : List D) (A : D → I → Rat) (p : SosPoly)
    (K : List SosKey)
    (h : sosMatch K p (sosImage B a (sosGram R A)))
    (x : SosPoint) :
    sosEval p x = 0 ↔ ∀ r ∈ R,
      sosLin B (A r) (fun i => sosMon (a i) x) = 0 := by
  rw [sosMatchEval K p _ h x,sosImageValue]
  rw [(sosGramProof B R A).1]
  exact (sosEnergySpec _ _).2

/-!
# 38. An entire Gram interval for one quartic

The polynomial is 1 + 2x² + x⁴. The three basis elements in order are 1, x, x². If a solver returns a different matrix on two runs, how much freedom should we expect? We will compute an exact answer for symmetric forms on this basis. It is helpful to read this example alongside the questions about Gram spectrahedra studied by Chua, Plaumann, Sinn and Vinzant.

**Figure 38 · A Gram interval.** The three marked values lie on the same line of coefficient solutions. Only the closed segment between minus one and one passes every quadratic test.

Write the entries of a symmetric matrix by rows of the upper triangle as a,b,c followed by d,e followed by f. Define the coefficient test by the five scalar equations

a = 1,   2b = 0,   2c + d = 2,   2e = 0,   f = 1.

The middle equation records contributions from the pair of constant and quadratic terms in both orders and from the linear term paired with itself. We will study matrices satisfying this explicit test. We also verify the polynomial evaluation directly, without appealing to any converse from agreement of evaluations to equality of coefficients.

## The free entry

Use c as a parameter t. Let P(t,u,v,w) be the form u² + 2tuw + (2−2t)v² + w². In this example positive semidefiniteness of the symmetric form will mean nonnegativity for every rational triple u,v,w. This includes many tests other than a substitution from the univariate basis.
-/

def sosFive (a b c d e f : Rat) :=
  a = 1 ∧ 2*b = 0 ∧ 2*c+d = 2 ∧ 2*e = 0 ∧ f = 1

def sosPencil (t u v w : Rat) :=
  u*u + 2*t*(u*w) + (2-2*t)*(v*v) + w*w

/-!

**Exercise 38.1 · Count the free entries.** Show that the five equations hold exactly when a = f = 1, b = e = 0 and d = 2−2c. Do this for arbitrary rational entries.

**Solution.** Divide the two linear equations with zero right side by two, and solve the middle equation for d. The two endpoint equations already fix a and f. Substitution of these values in the five equations verifies the reverse implication.
-/

theorem sosFree (a b c d e f : Rat) :
    sosFive a b c d e f ↔
    a = 1 ∧ b = 0 ∧ d = 2-2*c ∧ e = 0 ∧ f = 1 := by
  unfold sosFive
  grind

/-!

**Lemma 38.2 · The monomial curve.** For all rational t and x, the form P at the triple 1,x,x² is 1 + 2x² + x⁴.

**Proof.** On this triple the product uw and the square v² both equal x². Their coefficients add to two, independent of t. The two outside squares are one and x⁴.
-/

theorem sosCurve (t x : Rat) :
    sosPencil t 1 x (x*x) = 1+2*(x*x)+(x*x)*(x*x) := by
  unfold sosPencil
  grind

/-!
## From a curve to every vector

The curve test has left t entirely free. To investigate the full matrix constraint, try vectors for which the first and last coordinates have equal magnitude and the middle coordinate is zero. Then look for a decomposition of the form in terms of their sum and difference. Retain a factor of two on the left to keep the weights on the right simple.

**Exercise 38.3 · Expose the endpoints.** Establish the identity 2P(t,u,v,w) = (1+t)(u+w)² + (1−t)((u−w)² + 4v²) for every rational parameter and every triple.

**Solution.** After distributing the weights, the coefficients of u² and w² are each two. The coefficient of uw is twice the difference between the weights and hence is 4t. The remaining term is 4(1−t)v². These are precisely the terms of 2P.
-/

theorem sosEndpoints (t u v w : Rat) :
    2*sosPencil t u v w =
      (1+t)*((u+w)*(u+w)) +
      (1-t)*((u-w)*(u-w) + 4*(v*v)) := by
  unfold sosPencil
  grind

/-!
The two weights in the last expression suggest a closed interval of candidates. An endpoint is a useful test of a verification method. A procedure that insists on strict positivity of every weight would not handle the boundary in the same way as the weak inequalities below. The reverse implication will tell us whether the suggested interval can be enlarged by a cleverer decomposition.

**Theorem 38.4 · All feasible parameters.** For a rational t the form P is nonnegative at every rational triple if and only if −1 ≤ t ≤ 1.

**Proof.** Necessity follows by testing the triples 1,0,1 and 1,0,−1. The values are 2+2t and 2−2t. Conversely the interval makes both weights in the endpoint identity nonnegative. Every square is nonnegative, so each weighted expression and their sum are nonnegative. The identity gives nonnegativity of twice P and hence of P itself.
-/

theorem sosInterval (t : Rat) :
    (∀ u v w, 0 ≤ sosPencil t u v w) ↔ -1 ≤ t ∧ t ≤ 1 := by
  constructor
  · intro h
    have a := h 1 0 1
    have b := h 1 0 (-1)
    unfold sosPencil at a b
    grind
  · intro h u v w
    have a : 0 ≤ 1+t := by grind
    have b : 0 ≤ 1-t := by grind
    have p := Rat.mul_nonneg a (sosSquare (u+w)).1
    have z := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4)
      (sosSquare v).1
    have q := Rat.mul_nonneg b
      (Rat.add_nonneg (sosSquare (u-w)).1 z)
    have e := sosEndpoints t u v w
    grind

/-!
# 39. A coefficient that a small basis cannot supply

Consider the Motzkin polynomial M(x,y) = 1 + x⁴y² + x²y⁴ − 3x²y². We will examine a proposed Gram model with just the four monomials 1, xy, x²y, xy². These choices are suggested by halving the exponents appearing in the file. We are investigating this particular choice of basis. A theorem excluding every polynomial sum of squares would also have to control all other possible supports of the summands.

The troublesome coefficient is the negative one. A negative coefficient by itself need not indicate a problem, since a Gram search can assign signed entries to off-diagonal pairs. The relevant question is which pairs in this basis can possibly supply the coefficient. The test will use ordered pairs and literal addresses of length two.

## Data for a small infeasibility certificate

We introduce four names so that each basis position can be addressed separately by a test vector. Use the labels unit, mixed, left and right in the order just specified. In particular mixed denotes the entry xy. The target file includes a constant with address zero, zero. All four addresses in the file have coefficient data, including the one we intend to test.
-/

inductive SosFour where
  | unit
  | mixed
  | left
  | right
  deriving DecidableEq

def sosFour : List SosFour := [.unit,.mixed,.left,.right]

def sosAddress : SosFour → SosKey
  | .unit => [0,0]
  | .mixed => [1,1]
  | .left => [2,1]
  | .right => [1,2]

def sosMotz (x y : Rat) :=
  1 + (x*x)*(x*x)*(y*y) + (x*x)*(y*y)*(y*y) -
    3*(x*x)*(y*y)

def sosTarget : SosPoly :=
  [([0,0],1),([4,2],1),([2,4],1),([2,2],-3)]

/-!

**Exercise 39.1 · Check the specification.** Show that the target file evaluates to M at the first two coordinates of any point, and that its coefficient at address two, two is −3.

**Solution.** The four monomial evaluations are one, x⁴y², x²y⁴ and x²y² with x and y the first two values. Multiply by the four stored coefficients and add. Only the last term passes the coefficient test at two, two.
-/

theorem sosMotzFile (x : SosPoint) :
    sosEval sosTarget x = sosMotz (x 0) (x 1) ∧
    sosCoeff sosTarget [2,2] = -3 := by
  constructor
  · simp only [sosEval,sosTarget,sosTotal,sosMon,sosMotz]
    grind
  · simp [sosCoeff,sosTarget,sosTotal,sosHit,
      Rat.zero_add,Rat.add_zero]

/-!
## Read the address table

For each possible first index i, the desired second index must have address equal to the coordinatewise difference between two, two and the address at i. Check the requested partner against the actual basis. This reasoning concerns locations only and does not use any assumptions about the entries of Q.

**Lemma 39.2 · A unique ordered pair.** For any rational matrix Q on the four names the coefficient of the image at two, two is exactly Q(mixed,mixed).

**Proof.** Apply the image coefficient equation. The required partners for unit, mixed, left and right in order have addresses two, two then one, one then zero, one then one, zero. Only the second occurs, and there it occurs once at mixed. Hence fifteen summands are zero and the remaining one is the stated entry.
-/

theorem sosOnePair (Q : SosFour → SosFour → Rat) :
    sosCoeff (sosImage sosFour sosAddress Q) [2,2] =
      Q .mixed .mixed := by
  rw [sosImageCoeff]
  simp [sosFour,sosAddress,sosJoin,sosTotal,
    Rat.zero_add,Rat.add_zero]

/-!

**Exercise 39.3 · A test vector.** If Q is PSD on these four positions, prove Q(mixed,mixed) ≥ 0.

**Solution.** Set the coordinate at mixed to one and every other coordinate to zero. In the ordered double total, each pair other than mixed with itself has a zero factor. The remaining multiplier is one. Nonnegativity on this vector gives the desired inequality.
-/

theorem sosPivot (Q : SosFour → SosFour → Rat)
    (d : sosPSD sosFour Q) : 0 ≤ Q .mixed .mixed := by
  have h := d.2 (fun i => if i = .mixed then 1 else 0)
  simpa [sosForm,sosFour,sosTotal,Rat.zero_add,Rat.add_zero] using h

/-!
## A rejection that can be explained

A generic solver might only report failure to return a matrix. Here a human can give a concise reason to reject every proposed matrix on this basis. The verifier still has to guard against an address ledger that omits the troublesome column. This is where the coverage part of matching will be used.

**Theorem 39.4 · Restricted Gram obstruction.** For every ledger K and matrix Q that is PSD on the four basis positions, the target fails to match the image of Q on K.

**Proof.** Suppose there is a match. Since the last target term must be covered, two, two belongs to K. Equality of coefficients there would give −3 = Q(mixed,mixed) by the file and ordered pair calculations. This contradicts the nonnegative pivot test.
-/

theorem sosBlocked (K : List SosKey)
    (Q : SosFour → SosFour → Rat) (d : sosPSD sosFour Q) :
    ¬ sosMatch K sosTarget (sosImage sosFour sosAddress Q) := by
  intro h
  have p : ([2,2] : SosKey) ∈ K :=
    h.2.1 ([2,2],-3) (by decide)
  have e := h.2.2.2 [2,2] p
  rw [(sosMotzFile (fun _ => 0)).2,sosOnePair] at e
  have b := sosPivot Q d
  grind

/-!
# 40. A multiplier that vanishes

The four-position Gram search failed. One response is to change the target of the search. Take a nonnegative multiplier D and attempt to certify D times the polynomial. This immediately raises a logical problem. At a point where D vanishes, even a perfect identity for the product might say nothing about the original value. A complete certificate must address those points.

**Figure 40 · A vanishing multiplier.** The product identity supplies the sign when cancellation is allowed. A separate evaluation is needed at the origin.

Suppose a solver offers D(x,y) = x² + y² for the Motzkin polynomial. In this chapter we will verify the product, supply the missing evaluation and determine the zeros of the original polynomial. No polynomial division algorithm is needed. We work with pointwise identities in rational arithmetic.

## A safe way to remove the multiplier

For a single input write d for D at that input and a for the desired target value. We have three obligations. The multiplier must be nonnegative. The product must be nonnegative. If the multiplier is zero, another argument must give the desired conclusion. These conditions can be checked by different parts of the verifier. In a problem with constraints, each might be checked only on the feasible set.

**Exercise 40.1 · The exceptional branch.** For rational d,a suppose d ≥ 0, da ≥ 0 and d = 0 implies a ≥ 0. Prove a ≥ 0.

**Solution.** If d vanishes, use the last hypothesis. Otherwise d is positive. A negative a would make −a positive, so d times −a would be positive. Its negative da would then contradict the product inequality.
-/

theorem sosCancel (d a : Rat) (h : 0 ≤ d) (p : 0 ≤ d*a)
    (z : d = 0 → 0 ≤ a) : 0 ≤ a := by
  by_cases k : d = 0
  · exact z k
  · by_cases l : 0 ≤ a
    · exact l
    · have u : 0 < d := by grind
      have v : 0 < -a := by grind
      have w := Rat.mul_pos u v
      grind

/-!
## Design of the product identity

Write r = x² + y². Consider three residuals

A = xy(r−2),   B = x(y²−1),   C = y(x²−1).

There are two clues in this choice. A factor involving r in the first residual is a candidate for the highest degree terms after multiplication by r. The last two residuals treat the two coordinates symmetrically and can contribute terms of degree two. We next verify the identity at arbitrary rational inputs.
-/

def sosAux (x y : Rat) := x*x + y*y

def sosA (x y : Rat) := x*y*(sosAux x y-2)
def sosB (x y : Rat) := x*(y*y-1)
def sosC (x y : Rat) := y*(x*x-1)

/-!

**Lemma 40.2 · The cleared identity.** For every rational x and y the product r M(x,y) equals A² + B² + C².

**Proof.** Set p = x² and q = y². The first square expands to pq(r²−4r+4). The sum of the other two expands to p(q²−2q+1) + q(p²−2p+1), which is pqr−4pq+r. Adding leaves pqr²−3pqr+r. Factor out r and use r = p+q to get the desired product.
-/

theorem sosCleared (x y : Rat) :
    sosAux x y * sosMotz x y =
      sosA x y * sosA x y + sosB x y * sosB x y +
      sosC x y * sosC x y := by
  unfold sosA sosB sosC sosMotz sosAux
  grind

/-!
A zero of r requires analysing two squares. There is no need to evaluate the set of zeros of the higher degree residuals to handle that branch. Separating the two questions makes the positive certificate shorter and leaves the description of minimizers for an independent argument.

**Theorem 40.3 · Sign of the original polynomial.** For every pair of rational numbers x,y the Motzkin polynomial M(x,y) is nonnegative.

**Proof.** The auxiliary multiplier is a sum of two nonnegative squares. Its product with M is a sum of three nonnegative squares by the cleared identity. For the exceptional branch suppose x²+y² = 0. Each square must vanish because the other square is nonnegative. Hence x = y = 0 and M is one. The cancellation exercise now applies.
-/

theorem sosMotzSign (x y : Rat) : 0 ≤ sosMotz x y := by
  have u := sosSquare x
  have v := sosSquare y
  apply sosCancel (sosAux x y) _ (Rat.add_nonneg u.1 v.1)
  · rw [sosCleared]
    exact Rat.add_nonneg
      (Rat.add_nonneg (sosSquare _).1 (sosSquare _).1)
      (sosSquare _).1
  · intro h
    unfold sosAux at h
    have hx : x = 0 := u.2.mp (by grind)
    have hy : y = 0 := v.2.mp (by grind)
    unfold sosMotz
    rw [hx,hy]
    grind

/-!
## Recovering the minimizers

The multiplier exercise is deliberately one sided. For the equality question we will go back to the identity, testing what a zero of the original polynomial implies about each residual. In solving the resulting equations, premature division by a coordinate could discard a possible solution. Address the axes before considering products with two nonzero coordinates.

**Exercise 40.4 · Which inputs give zero?** Prove that M(x,y) is zero exactly when x² and y² are both one.

**Solution.** If M is zero the three squares sum to zero, so in particular B and C vanish. Neither x nor y can vanish because setting either one to zero gives M = 1. The product equations B = C = 0 now give y²−1 = 0 and x²−1 = 0. Conversely, substituting both square values in M gives 1+1+1−3 = 0.
-/

theorem sosMotzRoots (x y : Rat) :
    sosMotz x y = 0 ↔ x*x = 1 ∧ y*y = 1 := by
  constructor
  · intro h
    have e := sosCleared x y
    rw [h,Rat.mul_zero] at e
    have a := (sosSquare (sosA x y)).1
    have b := sosSquare (sosB x y)
    have c := sosSquare (sosC x y)
    have s := b.2.mp (by grind)
    have t := c.2.mp (by grind)
    have hx : x ≠ 0 := by
      intro q
      unfold sosMotz at h
      rw [q] at h
      grind
    have hy : y ≠ 0 := by
      intro q
      unfold sosMotz at h
      rw [q] at h
      grind
    unfold sosB at s
    unfold sosC at t
    have l := (Rat.mul_eq_zero.mp s).resolve_left hx
    have m := (Rat.mul_eq_zero.mp t).resolve_left hy
    grind
  · rintro ⟨a,b⟩
    unfold sosMotz
    rw [a,b]
    grind

/-!
# 41. Certificates under inequalities and equations

An optimization team wants to prove that a performance measure stays above a threshold inside a design region. It is willing to ignore designs that violate a balance equation or exceed a resource limit. Searching for an unrestricted sum of squares for the difference between performance and threshold may be asking for a stronger property than the team needs. How should the data of the problem enter the verifier?

Use two lists of polynomial files G and H. A point is feasible if every g in G evaluates to a nonnegative number and every h in H evaluates to zero. We seek a certificate with three parts. The first is a free sum of squares. The second is a sum of products g times a sum of squares. The last is a sum of products h times arbitrary polynomials. This is the form of a quadratic module certificate with equality terms from an ideal. The choice of generators and the permitted sizes of the polynomial files are important modeling decisions.

## Paying for an inequality

Store the second part as a list of pairs. The first member of a pair names a polynomial g. The other member supplies the list of residual polynomials to be squared. A valid certificate must justify every such use of a generator. We will require literal membership in G. For the equality part we require the analogous membership in H. The two tests prevent a certificate producer from silently inserting extra assumptions.
-/

def sosFeasible (G H : List SosPoly) (x : SosPoint) :=
  (∀ g ∈ G, 0 ≤ sosEval g x) ∧
  (∀ h ∈ H, sosEval h x = 0)

abbrev SosIneq := List (SosPoly × List SosPoly)
abbrev SosEq := List (SosPoly × SosPoly)

def sosCone (L : SosIneq) : SosPoly :=
  L.flatMap fun t => sosProduct t.1 (sosSquares t.2)

def sosIdeal (J : SosEq) : SosPoly :=
  J.flatMap fun t => sosProduct t.1 t.2

/-!

**Exercise 41.1 · Sign of a finite bill.** Given a rational charge f that is nonnegative on every member of a list L, show that its total on L is nonnegative.

**Solution.** The empty total is zero. In the induction step the first contribution is nonnegative by membership of the first entry. The remaining total is nonnegative by the induction hypothesis with the premise restricted to the shorter list. Add the two inequalities.
-/

theorem sosBill {A : Type} (L : List A) (f : A → Rat)
    (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ sosTotal L f := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a L ih =>
    rw [sosTotal]
    exact Rat.add_nonneg (h a (by simp))
      (ih (fun b p => h b (List.mem_cons_of_mem a p)))

/-!

**Lemma 41.2 · Inequality generators.** Suppose x is feasible for G,H and every generator used in L occurs in G. The evaluation of the inequality file Cone(L) at x is nonnegative.

**Proof.** Use the concatenated row rule to sum over the pairs in L. For each pair the product evaluates to the generator value times the energy of the listed residual evaluations. Feasibility makes the first factor nonnegative by the membership hypothesis. The energy theorem makes the second factor nonnegative. Apply the finite bill result.
-/

theorem sosConeSign (G H : List SosPoly) (L : SosIneq)
    (x : SosPoint) (p : sosFeasible G H x)
    (m : ∀ t ∈ L, t.1 ∈ G) :
    0 ≤ sosEval (sosCone L) x := by
  unfold sosEval sosCone
  rw [sosRows]
  apply sosBill
  intro t ht
  change 0 ≤ sosEval (sosProduct t.1 (sosSquares t.2)) x
  rw [sosProductEval,sosFile]
  exact Rat.mul_nonneg (p.1 t.1 (m t ht)) (sosEnergySpec _ _).1

/-!
## The role of the equations

Suppose a generator encodes an equality on a feasible design, such as exact conservation of a component. Its coefficient in the proof need not be sign constrained. This freedom can be useful in eliminating terms that would be awkward to reproduce with squares alone. Here the multiplier is supplied as an unrestricted polynomial file. No reciprocal of the equality generator is permitted.

**Exercise 41.3 · Equality generators.** Assume x is feasible and every generator used in J belongs to H. Prove that the file Ideal(J) evaluates to zero at x.

**Solution.** Express the file value as a total of product values. In each product the first factor is the value of a listed equality generator. This is zero by feasibility, so multiplying by the other factor gives zero. A total of these zero charges is zero.
-/

theorem sosIdealZero (G H : List SosPoly) (J : SosEq)
    (x : SosPoint) (p : sosFeasible G H x)
    (m : ∀ t ∈ J, t.1 ∈ H) :
    sosEval (sosIdeal J) x = 0 := by
  unfold sosEval sosIdeal
  rw [sosRows]
  apply sosNull
  intro t ht
  change sosEval (sosProduct t.1 t.2) x = 0
  rw [sosProductEval,p.2 t.1 (m t ht),Rat.zero_mul]

/-!
## The complete file

The certificate record C consists of a list F of free residuals and the two lists L and J. Call it authorized by G,H when its generator references pass the membership tests. Its body is the concatenation of the free square file, the inequality file and the equality file. In the language of polynomial optimization, the body is the proposed representation of a polynomial known to be nonnegative on the region.

For comparison with the literature, read Parrilo on semidefinite programming relaxations for semialgebraic problems. When reading a result about the existence of certificates, mark any degree assumptions or changes to the allowed products of generators. Our current task is to justify what follows from receiving a particular finite certificate.
-/

structure SosCert where
  free : List SosPoly
  ineq : SosIneq
  eqs : SosEq

def sosAllows (G H : List SosPoly) (C : SosCert) :=
  (∀ t ∈ C.ineq, t.1 ∈ G) ∧ (∀ t ∈ C.eqs, t.1 ∈ H)

def sosBody (C : SosCert) : SosPoly :=
  sosSquares C.free ++ (sosCone C.ineq ++ sosIdeal C.eqs)

/-!

**Theorem 41.4 · Sign of an authorized body.** For every authorized certificate C and every feasible x, the value of its body at x is nonnegative.

**Proof.** Separate the three blocks using the concatenation rule twice. The free block evaluates to a nonnegative energy. Apply the inequality generator lemma to the middle block and the equality generator exercise to the last block, using the two halves of authorization. The total is the sum of two nonnegative quantities and zero.
-/

theorem sosBodySafe (G H : List SosPoly) (C : SosCert)
    (h : sosAllows G H C) (x : SosPoint) (p : sosFeasible G H x) :
    0 ≤ sosEval (sosBody C) x := by
  unfold sosBody sosEval
  rw [sosAppend,sosAppend]
  change 0 ≤ sosEval (sosSquares C.free) x +
    (sosEval (sosCone C.ineq) x + sosEval (sosIdeal C.eqs) x)
  rw [sosFile,sosIdealZero G H _ x p h.2,Rat.add_zero]
  exact Rat.add_nonneg (sosEnergySpec _ _).1
    (sosConeSign G H _ x p h.1)

/-!
# 42. Lower bounds, attainment and infeasibility

An optimization report states a lower bound c and offers a design y. It might also offer a proof that the design specifications cannot be satisfied at all. To evaluate these claims one must keep track of the quantifiers. A lower bound is a statement about every feasible point. A proposed optimal design must itself meet all constraints. An infeasibility claim asks us to exclude every possible feasible point.

We will use a common file format for the lower bound and infeasibility arguments. A proposed proof contains the objective file p, a rational lower bound c, a coefficient ledger K and a certificate C. The region is specified separately by the original problem data G,H. In particular, the party who proposes c is not allowed to redefine the region by changing a generator.

## The objective gap

The file Gap(p,c) begins with a constant term of coefficient −c followed by all terms of p. Its constant has the empty address. When constructing the ledger, remember the padding issue of Chapter 31. Either supply compatible addresses in the proof file or account for their different contributions separately. There is no hidden step in the verifier that normalizes trailing zeros.
-/

def sosGap (p : SosPoly) (c : Rat) : SosPoly := ([], -c) :: p

def sosVerify (G H : List SosPoly) (p : SosPoly) (c : Rat)
    (C : SosCert) (K : List SosKey) :=
  sosAllows G H C ∧ sosMatch K (sosGap p c) (sosBody C)

/-!

**Exercise 42.1 · The shifted objective.** For every polynomial file p, rational number c and point x, show that the gap file evaluates to the value of p minus c.

**Solution.** Its initial monomial is one. Separating the first contribution gives −c times one plus the evaluation of p. Reorder this sum to get the claimed difference.
-/

theorem sosGapEval (p : SosPoly) (c : Rat) (x : SosPoint) :
    sosEval (sosGap p c) x = sosEval p x - c := by
  unfold sosGap sosEval
  rw [sosTotal,sosMon]
  grind

/-!
## A lower bound from two checks

The verification predicate requires both authorization by the problem generators and a successful match of the gap with the body on K. These conditions specify the quantities an independent checker should inspect. The proof will use authorization only at feasible points. By contrast, the matching condition has a meaning at all input points. This division of responsibilities is also useful when debugging a rejected certificate.

**Theorem 42.2 · Verified lower bound.** If verification succeeds for G,H,p,c,C,K, then at every feasible point x the value of p is at least c.

**Proof.** At x the verified match equates the gap and the body. The gap is the objective value minus c by the preceding exercise. The body has nonnegative value by authorization and feasibility. Substitute both facts into the equality and rearrange.
-/

theorem sosLower (G H : List SosPoly) (p : SosPoly) (c : Rat)
    (C : SosCert) (K : List SosKey) (v : sosVerify G H p c C K)
    (x : SosPoint) (f : sosFeasible G H x) :
    c ≤ sosEval p x := by
  have e := sosMatchEval K _ _ v.2 x
  rw [sosGapEval] at e
  have b := sosBodySafe G H C v.1 x f
  grind

/-!
## The job of a candidate point

For an optimality claim ask for a point y, an exact feasibility check there and a value calculation. An objective that agrees with the claimed bound only to a prescribed numerical tolerance requires a different conclusion. Here all quantities supplied by the candidate are rational, so equality with c has a precise interpretation.

The optimization predicate at y requires feasibility and comparison with every feasible x in the original region. It avoids any use of an abstract infimum. In particular the design itself is part of the conclusion. We will show both optimality and a test for every other feasible point to be optimal, relative to the same c.
-/

def sosMinimum (G H : List SosPoly) (p : SosPoly)
    (y : SosPoint) :=
  sosFeasible G H y ∧
    ∀ x, sosFeasible G H x → sosEval p y ≤ sosEval p x

/-!

**Theorem 42.3 · Exact attainment.** Suppose verification succeeds and y is feasible with value c. Then y is a minimum point, and a point x is a minimum point exactly when it is feasible with value c.

**Proof.** Every feasible comparison point has value at least c by the lower bound theorem. Substitution shows that y and any other feasible point with value c meet the minimum predicate. Conversely a minimum point x is feasible by definition. Comparison with y gives a value at most c. Apply the verified lower bound to x for the other direction and conclude equality.
-/

theorem sosAttain (G H : List SosPoly) (p : SosPoly) (c : Rat)
    (C : SosCert) (K : List SosKey) (v : sosVerify G H p c C K)
    (y : SosPoint) (fy : sosFeasible G H y) (ey : sosEval p y = c) :
    sosMinimum G H p y ∧
    ∀ x, sosMinimum G H p x ↔
      sosFeasible G H x ∧ sosEval p x = c := by
  have a (z : SosPoint) (f : sosFeasible G H z)
      (e : sosEval p z = c) : sosMinimum G H p z := by
    refine ⟨f,?_⟩
    intro u fu
    rw [e]
    exact sosLower G H p c C K v u fu
  refine ⟨a y fy ey,?_⟩
  intro x
  constructor
  · intro m
    refine ⟨m.1,?_⟩
    have u := m.2 y fy
    have l := sosLower G H p c C K v x m.1
    grind
  · intro h
    exact a x h.1 h.2

/-!
## An impossible bound on a constant

To use the same format for infeasibility, replace the objective by the empty file and request a strictly positive lower bound. In practice this choice of objective is a bookkeeping device. The real content is a certificate for a negative constant obtained from the generators.

**Exercise 42.4 · Refuting feasibility.** Suppose verification succeeds with the empty objective file and lower bound one. Prove there exists no feasible point.

**Solution.** Assume a feasible point is given. The lower bound theorem would give one at most the value of the empty file there. This value is zero, a contradiction. The argument does not require the region to have any boundedness property.
-/

theorem sosImpossible (G H : List SosPoly) (C : SosCert)
    (K : List SosKey) (v : sosVerify G H [] 1 C K) :
    ¬ ∃ x, sosFeasible G H x := by
  rintro ⟨x,h⟩
  have e := sosLower G H [] 1 C K v x h
  change (1 : Rat) ≤ 0 at e
  exact (by decide : ¬ (1 : Rat) ≤ 0) e

/-!
# 43. An interval certificate from start to finish

A device mixes two inputs with shares x and 1−x. Both must be nonnegative. Suppose the cost to minimize is the product of their shares. There is a short argument for the sign of this cost, but the algebraic verifier of Chapter 41 has a specific interface. It accepts squares and individual generators times squares, with no field for a product of two different inequalities. Can we satisfy that interface using just the original generators?

This small instance will exercise every part of the lower bound verification. We will give the files, justify the constraint interpretation, check the coefficient ledger and extract the entire set of minimizers. In the formal model only coordinate zero of a point matters to the instance. Keep the remaining coordinates free when describing the answer.

## Encoding the two shares

Use a single exponent one for the first power of the variable and the empty address for a constant. The two generator files are U for x and V for 1−x. The list G consists of these two files in order. There are no equality generators. For the objective p use two terms, the first with address one and coefficient one, the second with address two and coefficient minus one.
-/

def sosU : SosPoly := [([1],1)]
def sosV : SosPoly := [([],1),([1],-1)]
def sosLine : List SosPoly := [sosU,sosV]
def sosCost : SosPoly := [([1],1),([2],-1)]

/-!

**Exercise 43.1 · Audit the encoding.** Prove that a point z is feasible for these lists precisely when x = z(0) lies between zero and one inclusive. Also show that the objective file has value x(1−x) at every z.

**Solution.** The evaluations of U and V are x and 1−x by the monomial rule. Nonnegativity of these two numbers is exactly the interval test. The equality list is empty. The objective evaluates to x−x², which factors as x(1−x).
-/

theorem sosLineModel (z : SosPoint) :
    (sosFeasible sosLine [] z ↔ 0 ≤ z 0 ∧ z 0 ≤ 1) ∧
    sosEval sosCost z = z 0 * (1-z 0) := by
  simp [sosFeasible,sosLine,sosCost,sosU,sosV,sosEval,
    sosTotal,sosMon,Rat.add_zero]
  grind

/-!
## Two residual blocks

A possible certificate uses U times the square of V and V times the square of U. The motivation is the expression x(1−x) times the sum of the shares. We do not need an additional polynomial equation saying that the shares sum to one because the second share was entered in expanded form. The file has neither a free residual nor an equality term.

The two products suggest checking through exponent three, even though the objective stops at exponent two. A certificate that chose the ledger solely by looking at the objective could miss a need to verify cancellation of a cubic contribution. Include the empty address as well because the objective gap is constructed with a constant even at lower bound zero.
-/

def sosShares : SosCert :=
  ⟨[],[(sosU,[sosV]),(sosV,[sosU])],[]⟩

def sosLedger : List SosKey := [[],[1],[2],[3]]

/-!

**Lemma 43.2 · Verification on four addresses.** The certificate with these two residual blocks verifies the objective file with lower bound zero, generator list G, no equality generators and the displayed four-address ledger.

**Proof.** Both referenced generators occur in G and there are no equality references. The ledger is duplicate free. The gap uses the constant and the first two powers. In the body, U times V squared contributes coefficients 1, −2, 1 at powers one through three. V times U squared contributes 1, −1 at powers two and three. Every address is covered. The aggregate coefficients starting at the constant are 0, 1, −1, 0 in both files. All comparisons are finite and the proof checks them by reduction.
-/

theorem sosSharesCheck :
    sosVerify sosLine [] sosCost 0 sosShares sosLedger := by
  unfold sosVerify sosAllows sosMatch sosCovers
  decide +kernel

/-!
## Drawing consequences of the verified file

The verification above is a statement about finite data. For an arbitrary rational assignment the verification theorem now supplies the sign. To detect the zeros we can use the short factored form of the original objective. A proof of its zeros should identify a condition on the input, since the value zero alone does not distinguish between the two pure choices.

**Theorem 43.3 · Sign and its equality cases.** At any feasible z the value of the cost file is nonnegative. It is zero if and only if coordinate zero is either zero or one.

**Proof.** Apply the verified lower bound using the checked file and the feasibility of z. For the equality test use the factored objective in the encoding exercise. A product of rationals is zero exactly when the first factor is zero or the second factor is zero. The latter equation reads 1−x = 0.
-/

theorem sosPure (z : SosPoint) (f : sosFeasible sosLine [] z) :
    0 ≤ sosEval sosCost z ∧
    (sosEval sosCost z = 0 ↔ z 0 = 0 ∨ z 0 = 1) := by
  refine ⟨sosLower _ _ _ _ _ _ sosSharesCheck z f,?_⟩
  rw [(sosLineModel z).2,Rat.mul_eq_zero]
  grind

/-!
Why check attainment separately when we already have a lower bound and a characterization of zero cost? For a general instance there may be no feasible point satisfying the zero conditions. We should give a witness and connect its value to optimality. The following exercise also asks for the converse, which requires comparing a proposed minimizer with an actual design.

**Exercise 43.4 · All optimal designs.** For any rational assignment z prove that z is a minimum point for this problem exactly when its first coordinate is zero or one.

**Solution.** Choose the all-zero assignment y. The interval characterization makes it feasible and the factored cost there vanishes. By exact attainment, a minimum point is precisely a feasible point of zero cost. The preceding theorem therefore gives the endpoint condition in the forward direction. Conversely either endpoint satisfies the interval constraints and gives zero cost by the same theorem. Apply the attainment criterion in reverse.
-/

theorem sosDesign (z : SosPoint) :
    sosMinimum sosLine [] sosCost z ↔ z 0 = 0 ∨ z 0 = 1 := by
  let y : SosPoint := fun _ => 0
  have f := (sosLineModel y).1.mpr (by
    dsimp [y]
    grind)
  have e := (sosPure y f).2.mpr (Or.inl rfl)
  have t := sosAttain _ _ _ _ _ _ sosSharesCheck y f e
  rw [t.2 z]
  constructor
  · rintro ⟨hz,hv⟩
    exact (sosPure z hz).2.mp hv
  · intro h
    have p := (sosLineModel z).1.mpr (by grind)
    exact ⟨p,(sosPure z p).2.mpr h⟩

/-!
# 44. A circle constraint and a rational normal

A directional measurement a x + b y is to be made at a point on the unit circle. We are given rational a and b together with a positive rational t satisfying a² + b² = t². The third number is part of the instance. It lets us ask for an exact rational point at which the proposed maximum t is attained. There is no assumption that every pair of rationals can be supplied with such a t.

**Figure 44 · A directional certificate.** For normal vector (3,4), the maximizing point on the unit circle is (3/5,4/5). The tangent line is perpendicular to the radius.

This chapter uses a symbolic family of identities. Instead of constructing a separate coefficient file for each numerical instance, we work directly at arbitrary rational inputs. The same distinction between equality multipliers and squares will appear in the proof. For a maximum use the gap t−(a x + b y), with the proposed upper bound on the left of the subtraction.

## Put the denominator on the left

If we expect the normal direction to solve the problem, natural residuals at a test point are t x−a and t y−b. Their squared values can be used without dividing the inputs by t. Write N(x,y) for x²+y² and L(x,y) for a x+b y. We will use a multiple of the gap and an equality correction involving 1−N(x,y). The choice of sign is worth checking even though the equality vanishes on the circle. The identity itself will be established on the entire rational plane.
-/

def sosRad (x y : Rat) := x*x + y*y
def sosScore (a b x y : Rat) := a*x + b*y

/-!

**Lemma 44.1 · A scaled gap identity.** If N(a,b) = t² then for every x,y one has 2t(t−L(x,y)) = (tx−a)² + (ty−b)² + t²(1−N(x,y)).

**Proof.** The two residual squares add to t²N(x,y) − 2tL(x,y) + N(a,b). The correction removes the first term and adds t². Substitute N(a,b) = t² to obtain the stated expression on the left. This identity does not need a sign assumption on t.
-/

theorem sosRadial (a b t x y : Rat) (h : sosRad a b = t*t) :
    2*t*(t-sosScore a b x y) =
      (t*x-a)*(t*x-a) + (t*y-b)*(t*y-b) +
      t*t*(1-sosRad x y) := by
  unfold sosRad at h
  unfold sosScore sosRad
  grind

/-!
## Producing a feasible witness

It is tempting to identify the extremizer just by setting the two residuals to zero. A certificate of attainment should verify that the proposed point is on the circle and that its actual score agrees with the bound. We prove these facts for any nonzero rational t satisfying the squared norm equation. Later the choice of its sign will matter to the direction of the bound.

**Exercise 44.2 · Normalize a direction.** For nonzero t satisfying N(a,b) = t², prove N(a/t,b/t) = 1 and L(a/t,b/t) = t.

**Solution.** Put u = a/t and v = b/t. Then ut = a and vt = b. Multiply the proposed norm equation by t². The left side becomes (ut)²+(vt)² and the right side is t², giving the known equality. For the score equation multiply by t. The left side becomes a(ut)+b(vt) and the right side t². Both multipliers can be cancelled because t is nonzero.
-/

theorem sosNormal (a b t : Rat) (p : t ≠ 0)
    (h : sosRad a b = t*t) :
    sosRad (a/t) (b/t) = 1 ∧ sosScore a b (a/t) (b/t) = t := by
  have u : a/t*t = a := Rat.div_mul_cancel p
  have v : b/t*t = b := Rat.div_mul_cancel p
  have q : t*t ≠ 0 := fun e =>
    (Rat.mul_eq_zero.mp e).elim p p
  unfold sosRad at h
  constructor
  · have e : (sosRad (a/t) (b/t)-1)*(t*t) = 0 := by
      unfold sosRad
      grind
    have z := (Rat.mul_eq_zero.mp e).resolve_right q
    grind
  · have e : (sosScore a b (a/t) (b/t)-t)*t = 0 := by
      unfold sosScore
      grind
    have z := (Rat.mul_eq_zero.mp e).resolve_right p
    grind

/-!
## A directional bound with its equality conditions

In applying a scaled identity to optimization, cancellation of a positive quantity preserves a sign. For a zero test, multiplication by a nonzero number is enough. Keep the two operations separate. The equality generator now disappears using feasibility, while the two residual squares remain available to diagnose equality.

**Theorem 44.3 · The circle certificate.** Suppose t is positive, N(a,b) = t² and N(x,y) = 1. Then L(x,y) ≤ t, with equality if and only if tx = a and ty = b.

**Proof.** The equality correction in the gap identity vanishes on the circle. The two squares are nonnegative, so 2t times the gap is nonnegative. Since 2t is positive the gap is nonnegative. If the score equals t, the two squares sum to zero. They are both zero, which yields the two coordinate equations. Conversely, those equations annihilate the two squares. The product of 2t with the gap is then zero and its first factor is nonzero, so the score is t.
-/

theorem sosCircle (a b t x y : Rat) (p : 0 < t)
    (h : sosRad a b = t*t) (f : sosRad x y = 1) :
    sosScore a b x y ≤ t ∧
    (sosScore a b x y = t ↔ t*x = a ∧ t*y = b) := by
  have e := sosRadial a b t x y h
  rw [f] at e
  have u := sosSquare (t*x-a)
  have v := sosSquare (t*y-b)
  have r : 0 < 2*t := by grind
  have s : 0 ≤ 2*t*(t-sosScore a b x y) := by grind
  have k := sosCancel _ _ (Rat.le_of_lt r) s (by grind)
  constructor
  · grind
  · constructor
    · intro z
      rw [z] at e
      have i := u.2.mp (by grind)
      have j := v.2.mp (by grind)
      grind
    · rintro ⟨i,j⟩
      rw [i,j] at e
      have z : 2*t*(t-sosScore a b x y) = 0 := by grind
      have l := (Rat.mul_eq_zero.mp z).resolve_left (Rat.ne_of_gt r)
      grind

/-!
The optimization problem includes the constraint, so a statement about maximizers should explicitly mention feasibility. A point off the circle could otherwise pass a comparison with every feasible score. We now give an equivalence on arbitrary rational points, with feasibility included on just one side of the equivalence.

**Exercise 44.4 · Identify the maximizer.** For positive t with N(a,b) = t² prove that x,y is feasible and has score at least the score of every feasible pair if and only if x = a/t and y = b/t.

**Solution.** The normalized point is feasible with value t by the normalization exercise. A feasible maximizing pair therefore has score at least t, and the upper bound forces equality. The two equality conditions imply the displayed coordinates by cancellation of t. Conversely, at the normalized coordinates use the feasibility and score checks once more and apply the upper bound to any competitor.
-/

theorem sosDirection (a b t x y : Rat) (p : 0 < t)
    (h : sosRad a b = t*t) :
    (sosRad x y = 1 ∧ ∀ u v, sosRad u v = 1 →
      sosScore a b u v ≤ sosScore a b x y) ↔
      x = a/t ∧ y = b/t := by
  have n := Rat.ne_of_gt p
  have d := sosNormal a b t n h
  constructor
  · rintro ⟨f,m⟩
    have c := sosCircle a b t x y p h f
    have l := m _ _ d.1
    rw [d.2] at l
    have e := c.2.mp (by grind)
    rw [← e.1,← e.2]
    rw [Rat.mul_comm t x,Rat.mul_comm t y]
    rw [Rat.mul_div_cancel n,Rat.mul_div_cancel n]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨d.1,?_⟩
    intro u v f
    rw [d.2]
    exact (sosCircle a b t u v p h f).1

/-!
# 45. Products of generators on a box

A process has a sequence of mixing decisions. The first control x₀ chooses weights 1−x₀ and x₀ for the outputs of two subassemblies. Both subassemblies use the same subsequent controls x₁, x₂ and so on. The terminal costs are rational numbers. Given such a tree and a threshold c, can we certify a lower bound on all settings of the controls in the unit box? If the threshold is too high, can we return a violating choice with every coordinate at an endpoint?

Allow a leaf at any depth. A leaf with value a returns a for every input. An internal node blends the two child values at the shifted input with weights from the first coordinate. This is a recursive way to specify polynomials with a separate variable at each level. We will use two related trees. The first computes the cost. The second replaces a leaf a by a−c and makes the same blends. Each step in the second calculation is allowed to multiply the certificate below it by a box generator. This proof format therefore permits products of generators along a branch, unlike the list of single generator blocks in Chapter 41.

## Two controls and a cross term

For a point z write x and y for the first two coordinates. In a design problem it is common to have a baseline a, two linear effects b and c and a joint effect d. Consider the cost a + bx + cy + dxy. A two-level tree can use the four costs proposed for the corners of the control square. The following calculation tests the order in which the corners must be entered.
-/

inductive SosTree where
  | leaf : Rat → SosTree
  | node : SosTree → SosTree → SosTree

def sosTail (z : SosPoint) : SosPoint := fun i => z (i+1)

def sosTree : SosTree → SosPoint → Rat
  | .leaf a, _ => a
  | .node l r, z =>
    (1-z 0)*sosTree l (sosTail z) + z 0*sosTree r (sosTail z)

def sosPanel (a b c d : Rat) : SosTree :=
  .node (.node (.leaf a) (.leaf (a+c)))
    (.node (.leaf (a+b)) (.leaf (a+b+c+d)))

/-!

**Exercise 45.1 · A two-control representation.** Prove that the displayed panel with leaves a, a+c, a+b, a+b+c+d has value a + bx + cy + dxy for all rational inputs, even outside the box.

**Solution.** At the first child the blend in the second variable gives a + cy. At the second child it gives a + b + (c+d)y. Multiply the first expression by 1−x and the second by x and add. The two contributions involving a x cancel, as do those involving c x y, leaving the required expression.
-/

theorem sosPanelEval (a b c d : Rat) (z : SosPoint) :
    sosTree (sosPanel a b c d) z =
      a+b*z 0+c*z 1+d*z 0*z 1 := by
  simp only [sosPanel,sosTree,sosTail]
  grind

/-!
## A certificate by successive multiplications

Define the price of a leaf to be its cost. At an internal node compare the two child prices and retain the smaller, favoring the left one on a tie. To test a lower bound c we will compare it with the price. Define the gap tree evaluation recursively as described above. The region Box consists of rational assignments all of whose coordinates lie in the closed unit interval. We use the name corner for an assignment with every coordinate either zero or one.

This construction gives a different way to organize a proof file when the original objective has already been expressed as a tree of blends. When c is at most the price, the gap calculation starts with nonnegative rational leaf values and repeatedly multiplies by individual box constraints. There is no claim here about an automatic conversion of this proof to a prescribed degree of a quadratic module.
-/

def sosPrice : SosTree → Rat
  | .leaf a => a
  | .node l r =>
    if sosPrice l ≤ sosPrice r then sosPrice l else sosPrice r

def sosSlack (c : Rat) : SosTree → SosPoint → Rat
  | .leaf a, _ => a-c
  | .node l r, z =>
    (1-z 0)*sosSlack c l (sosTail z) +
      z 0*sosSlack c r (sosTail z)

def sosBox (z : SosPoint) := ∀ i, 0 ≤ z i ∧ z i ≤ 1
def sosCorner (z : SosPoint) := ∀ i, z i = 0 ∨ z i = 1

/-!

**Theorem 45.2 · A product certificate.** At every assignment z the gap tree of T at threshold c evaluates to the cost of T minus c. If z lies in the box and c is at most the price of T, this gap evaluation is nonnegative.

**Proof.** Induct on T with an arbitrary assignment. At a leaf the gap is a−c and the price condition gives its sign. At a node substitute the two child identities at the shifted input. The subtracted terms combine to c because the weights add to one. For the inequality, the shifted assignment lies in the box and both child prices are at least c by the comparison defining the parent price. Hence the two child gaps are nonnegative by induction. Multiply them by the corresponding nonnegative weights and add.
-/

theorem sosSlackProof (T : SosTree) (c : Rat) (z : SosPoint) :
    sosSlack c T z = sosTree T z - c ∧
    (sosBox z → c ≤ sosPrice T → 0 ≤ sosSlack c T z) := by
  induction T generalizing z with
  | leaf a =>
    simp only [sosSlack,sosPrice,sosTree]
    grind
  | node l r il ir =>
    have a := il (sosTail z)
    have b := ir (sosTail z)
    rw [sosSlack,sosTree]
    constructor
    · rw [a.1,b.1]
      grind
    · intro f h
      have g : sosBox (sosTail z) := fun i => f (i+1)
      have q := f 0
      rw [sosPrice] at h
      have p : c ≤ sosPrice l ∧ c ≤ sosPrice r := by
        split at h <;> grind
      exact Rat.add_nonneg
        (Rat.mul_nonneg (by grind) (a.2 g p.1))
        (Rat.mul_nonneg q.1 (b.2 g p.2))

/-!
## Following a least cost branch

A lower bound supplied by this certificate is only half the optimization story. The child costs are correlated through the shared controls. Could this prevent simultaneous attainment of the lower price at the parent? An endpoint setting of the first control gives a way to avoid any need to optimize both children at once. The next exercise constructs a corner by prepending such settings.

A point constructed recursively in this way is still a total assignment on natural indices. Beyond the depth of a selected terminal branch we will use zero for every unused coordinate. No dimension parameter is needed in the recursion.
-/

def sosHead (u : Rat) (z : SosPoint) : SosPoint
  | 0 => u
  | i+1 => z i

/-!

**Exercise 45.3 · Construct a corner.** For every finite blend tree T prove that there exists a corner z in the box whose cost equals the price of T.

**Solution.** At a leaf take the all-zero assignment. At a node compare the child prices. If the left is no larger, prepend zero to a corner realizing the left price from induction. Otherwise prepend one to the corresponding right corner. The new first coordinate satisfies both the box and the corner conditions, and all remaining coordinates inherit these properties. The new weights select exactly the chosen child, giving the parent price.
-/

theorem sosCheapest (T : SosTree) :
    ∃ z, sosCorner z ∧ sosBox z ∧ sosTree T z = sosPrice T := by
  induction T with
  | leaf a =>
    exact ⟨fun _ => 0,fun _ => Or.inl rfl,
      fun _ => ⟨Rat.le_refl,(by decide : (0 : Rat) ≤ 1)⟩,rfl⟩
  | node l r il ir =>
    rw [sosPrice]
    split
    · obtain ⟨z,k,f,e⟩ := il
      refine ⟨sosHead 0 z,?_,?_,?_⟩
      · rintro (_|i)
        · exact Or.inl rfl
        · exact k i
      · rintro (_|i)
        · exact ⟨Rat.le_refl,(by decide : (0 : Rat) ≤ 1)⟩
        · exact f i
      · change (1-0)*sosTree l z + 0*sosTree r z = sosPrice l
        grind
    · obtain ⟨z,k,f,e⟩ := ir
      refine ⟨sosHead 1 z,?_,?_,?_⟩
      · rintro (_|i)
        · exact Or.inr rfl
        · exact k i
      · rintro (_|i)
        · exact ⟨(by decide : (0 : Rat) ≤ 1),Rat.le_refl⟩
        · exact f i
      · change (1-1)*sosTree l z + 1*sosTree r z = sosPrice r
        grind

/-!
## When the certificate is also necessary

The last result addresses a question one should ask of every proposed certificate format. On the given class of instances, does the acceptance test lose any valid bounds? Here the class is defined by the tree representation itself. There is no quantification over general polynomials on the box. Necessity will be supplied by a concrete feasible test, an idea that can guide searches for lower bounds in other representations.

**Theorem 45.4 · Exact threshold test.** For any tree T and rational c the inequality c ≤ cost holds on the whole box if and only if c is at most the price of T.

**Proof.** If the inequality holds throughout the box, apply it to the feasible corner realizing the price and substitute its cost. Conversely, for a feasible point use the product certificate at the given price threshold. Its nonnegative gap equals the cost minus c, giving the desired inequality.
-/

theorem sosThreshold (T : SosTree) (c : Rat) :
    (∀ z, sosBox z → c ≤ sosTree T z) ↔ c ≤ sosPrice T := by
  constructor
  · intro h
    obtain ⟨z,_,f,e⟩ := sosCheapest T
    rw [← e]
    exact h z f
  · intro p z f
    have k := sosSlackProof T c z
    have b := k.2 f p
    rw [k.1] at b
    grind

/-!
# 46. Polynomials as observables on a cube

An optimization variable can represent an entire cut of a graph. Label each vertex false or true according to its side. A function of the labeling is an observable. It could count cut edges, reward agreement with a preferred sign, or test a complete local pattern. We shall ask which properties of a probability distribution on cuts are visible through observables of bounded degree.

Write a world x for an assignment of a Boolean value to each index in a type I. Even if I is large, a particular expression will inspect only finitely many coordinates. Our observables take integer values. A gate at i with setting b passes its input if x i equals b and otherwise outputs zero. Read a gate as multiplication by the indicator of a literal, either the coordinate or its complement.
-/

abbrev MoWorld (I : Type) := I → Bool
abbrev MoFn (I : Type) := MoWorld I → Int

def moGate {I : Type} (i : I) (b : Bool) (f : MoFn I) :
    MoFn I := fun x => if x i = b then f x else 0

def moLit {I : Type} (i : I) (b : Bool) : MoFn I :=
  moGate i b (fun _ => 1)

/-!
## Equality on the domain

Where a polynomial is used only on the cube, two expressions agreeing on every assignment describe the same object. We use equality of functions, proved by testing an arbitrary world. We have no need to simplify one expression to a unique string of monomials. This choice will be important when a degree certificate for a short expression is used to replace a longer one.

**Lemma 46.1 · Partition of an observable.** For any index and observable, adding the false gate and the true gate gives the original observable.

**Proof.** Fix a world. Its coordinate has one of the two Boolean values. In one case the first term passes the whole value, in the other the second does. The complementary summand vanishes.
-/

theorem moPartition {I : Type} (i : I) (f : MoFn I) :
    (fun x => moGate i false f x + moGate i true f x) = f := by
  funext x
  cases h : x i <;> simp [moGate,h]

/-!

**Lemma 46.2 · Squaring a gate.** The pointwise square of a gated function equals the gated square. In particular the square of a literal equals that literal.

**Proof.** If the gate is closed, both squares are zero. If open, both use the same value. For the literal the value passing through the gate is one. Its square is one.
-/

theorem moGateSq {I : Type} (i : I) (b : Bool) (f : MoFn I) :
    (fun x => moGate i b f x * moGate i b f x) =
      moGate i b (fun x => f x * f x) ∧
    (fun x => moLit i b x * moLit i b x) = moLit i b := by
  constructor <;> funext x <;> by_cases h : x i = b
  · simp [moGate,h]
  · simp [moGate,h]
  · simp [moLit,moGate,h]
  · simp [moLit,moGate,h]

/-!
## Counting degree

A proof of degree at most d is a construction. Constants are available at every level. Sums at a common level and integer rescaling preserve the level. Applying a gate costs one extra level. We use the name low for this predicate. A function may have many such constructions. To bound its degree it suffices to give one. An assertion that no shorter construction exists requires a separate argument.
-/

inductive MoLow {I : Type} : Nat → MoFn I → Prop where
  | const (d : Nat) (k : Int) : MoLow d (fun _ => k)
  | add {d : Nat} {f g : MoFn I} :
      MoLow d f → MoLow d g → MoLow d (fun x => f x + g x)
  | scale {d : Nat} {f : MoFn I} (k : Int) :
      MoLow d f → MoLow d (fun x => k * f x)
  | gate {d : Nat} {f : MoFn I} (i : I) (b : Bool) :
      MoLow d f → MoLow (d+1) (moGate i b f)

/-!

**Exercise 46.3 · One literal.** Give a level-one construction for the literal at any index and either setting.

**Solution.** Use the level-zero constant one as the input to the gate. The single gate produces the desired indicator and raises the level to one.
-/

theorem moLiteral {I : Type} (i : I) (b : Bool) :
    MoLow 1 (moLit i b) := by
  exact MoLow.gate i b (.const 0 1)

/-!

**Exercise 46.4 · A conflicting pair.** Apply the false gate at i to the true literal at the very same index. Prove that this apparently quadratic expression admits a construction at level zero.

**Solution.** No coordinate is both false and true. First identify the function with the zero observable by inspecting its value at an arbitrary world. Then use the constant constructor. This is a degree reduction using equality on the cube.
-/

theorem moConflict {I : Type} (i : I) :
    MoLow 0 (moGate i false (moLit i true)) := by
  have h : moGate i false (moLit i true) = fun _ => 0 := by
    funext x
    cases e : x i <;> simp [moLit,moGate,e]
  rw [h]
  exact .const 0 0

/-!
# 47. A calculus of degree bounds

A proof of positivity often uses several degree budgets at once. A row of the moment matrix might be indexed by a linear function while its entry against another row is quadratic. A decomposition of a slack into squares of affine functions may be padded to include additional coordinates. Which of these operations changes the budget?

We begin with two structural rules. Their proofs proceed along the construction of an observable. This is different from induction over worlds. Even when there are infinitely many possible coordinates the evidence for a particular degree bound has a last step which can be inspected.

**Lemma 47.1 · One level of padding.** Every construction at level d also gives a construction at level d+1.

**Proof.** A constant is available at the larger level. For a sum raise both summands, and for a multiple raise the input of the scaling operation. For a gate raise its input before reapplying the same gate. In each case the resulting function has exactly its original values.
-/

theorem moRaise {I : Type} {d : Nat} {f : MoFn I}
    (h : MoLow d f) : MoLow (d+1) f := by
  induction h with
  | const d k => exact .const _ k
  | add _ _ hf hg => exact .add hf hg
  | scale k _ hf => exact .scale k hf
  | gate i b _ hf => exact .gate i b hf

/-!

**Theorem 47.2 · Product budget.** The pointwise product of observables with levels d and e admits a construction at level d+e.

**Proof.** Induct over the construction of the first factor. For a constant at level d, scale the second factor at level e and apply the padding lemma d times to reach e+d = d+e. Distribute a sum against that factor and move an existing scalar outside the product. Finally a gate can be applied to the product of its input and the second factor. At a closed gate both products vanish. At an open gate both evaluate the same two inputs. Account for the gate by adding one to the sum of the levels.
-/

theorem moProduct {I : Type} {d e : Nat} {f g : MoFn I}
    (h : MoLow d f) (k : MoLow e g) :
    MoLow (d+e) (fun x => f x * g x) := by
  induction h with
  | const d n =>
    rw [Nat.add_comm]
    induction d with
    | zero => exact .scale n k
    | succ d ih => exact moRaise ih
  | add _ _ hf hg =>
    simp only [Int.add_mul]
    exact .add hf hg
  | scale n _ hf =>
    simp only [Int.mul_assoc]
    exact .scale n hf
  | @gate d f i b _ hf =>
    have a : (fun x => moGate i b f x * g x) =
        moGate i b (fun x => f x * g x) := by
      funext x
      by_cases u : x i = b <;> simp [moGate,u]
    rw [a,Nat.succ_add]
    exact .gate i b hf

/-!
## From bits to spins

Here the sign convention sends false to one and true to minus one. These are the negatives of the spins in Chapter 26, with the same pairwise products. A sign is sometimes called a spin. A pairwise product then tracks agreement without naming either side. This representation gives an affine expression for one sign and a particularly short expression for its square.
-/

def moSpin {I : Type} (i : I) : MoFn I :=
  fun x => 1 + (-2)*moLit i true x

/-!

**Exercise 47.3 · A sign and its square.** Prove that the spin at i has level one and that its square is the constant one on all worlds.

**Solution.** Combine the level-one constant with minus twice a literal at the same level. On the two possible inputs the values are one and minus one. Squaring gives one in both cases.
-/

theorem moSign {I : Type} (i : I) :
    MoLow 1 (moSpin i) ∧
    (fun x => moSpin i x * moSpin i x) = (fun _ => 1) := by
  refine ⟨.add (.const _ _) (.scale _ (moLiteral i true)),?_⟩
  funext x
  cases h : x i <;> simp [moSpin,moLit,moGate,h]

/-!

**Exercise 47.4 · An edge in sign coordinates.** For indices i,j and any world x show that twice the disagreement indicator plus the product of the two spins equals one. Allow i and j to coincide.

**Solution.** When the bits agree the product is one and the disagreement term vanishes. When they differ the product is minus one and the disagreement term supplies two. Case analysis requires no assumption about distinct indices.
-/

theorem moEdge {I : Type} (i j : I) (x : MoWorld I) :
    (if x i = x j then (0 : Int) else 2) +
      moSpin i x * moSpin j x = 1 := by
  cases hi : x i <;> cases hj : x j <;>
    simp [moSpin,moLit,moGate,hi,hj]

/-!
# 48. What is a pseudoexpectation allowed to see?

A distribution on worlds can evaluate a wide variety of observables at once. An SDP relaxation tries to imitate part of that ability using fewer consistency tests. If it accepts too many tables of putative expectations, a maximization problem may acquire an unattainable value. A useful way to locate the discrepancy is to ask exactly which squares have been tested.

We use an integer linear functional L with an operation called ev. It respects addition and multiplication by any integer constant. Write mass for its value on the constant one. With positive mass, dividing a reported value by mass gives the normalized reading. We do not require mass one. This convention accommodates rational data after clearing denominators and keeps zero-mass branches available during conditioning.
-/

structure MoLin (I : Type) where
  ev : MoFn I → Int
  plus : ∀ f g, ev (fun x => f x + g x) = ev f + ev g
  times : ∀ (k : Int) f, ev (fun x => k*f x) = k*ev f

def moMass {I : Type} (L : MoLin I) := L.ev (fun _ => 1)

def MoPos {I : Type} (L : MoLin I) (d : Nat) :=
  ∀ f, MoLow d f → 0 ≤ L.ev (fun x => f x * f x)

/-!
## The scope of the functional

A positive-mass functional passing MoPos at level d is our model of an unnormalized pseudoexpectation. It gives values even outside the tested degree range. We impose positivity only on squares of functions built at level d. This is a full linear extension as input. A problem in which one is given only a few unrelated numbers would require an additional consistency argument. In the examples the extension will be specified explicitly by a signed list of evaluations.

**Lemma 48.1 · Constants record the scale.** For any integer k the reading of the constant k equals k times the mass.

**Proof.** Apply the scaling rule to the constant one. Multiplication by one leaves k, and the definition of mass accounts for the other side.
-/

theorem moConst {I : Type} (L : MoLin I) (k : Int) :
    L.ev (fun _ => k) = k * moMass L := by
  simpa only [Int.mul_one,moMass] using L.times k (fun _ => 1)

/-!

**Proposition 48.2 · Mass and nesting.** Every functional positive at level d+1 has nonnegative mass and is positive at level d.

**Proof.** Test the square of the constant one at the available level. To test an arbitrary lower-level square first pad its construction by one. Neither operation needs a division by mass.
-/

theorem moNested {I : Type} (L : MoLin I) (d : Nat)
    (h : MoPos L (d+1)) : 0 ≤ moMass L ∧ MoPos L d := by
  constructor
  · exact h _ (.const _ 1)
  · intro f hf
    exact h f (moRaise hf)

/-!
## Feasible witnesses

The first candidate for a legal functional comes from an ordinary cut. Fix a world and evaluate at it. Later we shall compare upper certificates with just such lower witnesses. An upper bound that contradicts evaluation at a known world has failed before any comparison with a solver.
-/

def moPoint {I : Type} (x : MoWorld I) : MoLin I where
  ev f := f x
  plus _ _ := rfl
  times _ _ := rfl

def moSum {I : Type} (L K : MoLin I) : MoLin I where
  ev f := L.ev f + K.ev f
  plus f g := by rw [L.plus,K.plus]; omega
  times k f := by rw [L.times,K.times,Int.mul_add]

/-!

**Exercise 48.3 · Point mass.** Show that evaluation at any world has mass one, and that it passes positivity at any specified level.

**Solution.** The constant one evaluates to one. The value of a square is the square of the integer observed at the world, which is nonnegative. This argument works without inspecting the degree evidence.
-/

theorem moPointPos {I : Type} (x : MoWorld I) (d : Nat) :
    moMass (moPoint x) = 1 ∧ MoPos (moPoint x) d := by
  refine ⟨rfl,?_⟩
  intro f _
  change 0 ≤ f x * f x
  have h := Int.sq_nonneg (f x)
  rw [show f x ^ 2 = f x * f x by grind] at h
  exact h

/-!

**Exercise 48.4 · Combining readings.** Prove that summing two level-d positive functionals preserves level-d positivity and adds their masses.

**Solution.** On the constant one this is the definition of the sum. For a proposed square use the same construction in both positivity tests. Add their nonnegative outputs.
-/

theorem moSumPos {I : Type} (L K : MoLin I) (d : Nat)
    (h : MoPos L d) (k : MoPos K d) :
    MoPos (moSum L K) d ∧
      moMass (moSum L K) = moMass L + moMass K := by
  refine ⟨?_,rfl⟩
  intro f hf
  exact Int.add_nonneg (h f hf) (k f hf)

/-!
# 49. The moment matrix in a chosen basis

A reader used to SDPs might reasonably ask where the matrix went. Choose a finite list of observables and let entry i,j be the reading of the product of the two observables. A vector of coefficients produces a quadratic test of this matrix. In this chapter we build the quadratic test from its individual entries and compare it with the square evaluated by the functional.

**Figure 49 · Moment entries.** Each table entry is a reading of a product. The first row and column use the constant observable.

The list called a basis need not be independent. Each record in it carries an integer coefficient and an observable. Varying the coefficients supplies the test vectors. Using lists lets us include a repeated coordinate or no coordinates at all. The list of records alone does not certify a degree bound. That will enter as a separate hypothesis on every record.
-/

abbrev MoTerms (I : Type) := List (Int × MoFn I)

def moCombine {I : Type} : MoTerms I → MoFn I
  | [] => fun _ => 0
  | (c,f) :: t => fun x => c * f x + moCombine t x

def moRow {I : Type} (L : MoLin I) (f : MoFn I) :
    MoTerms I → Int
  | [] => 0
  | (c,g) :: t => c * L.ev (fun x => f x * g x) + moRow L f t

def moMatrix {I : Type} (L : MoLin I) (ys : MoTerms I) :
    MoTerms I → Int
  | [] => 0
  | (c,f) :: t => c * moRow L f ys + moMatrix L ys t

/-!

**Lemma 49.1 · A row against a vector.** The row sum for f against the list ys equals the reading of f times the combined observable of ys.

**Proof.** For an empty list the reading of zero vanishes by the constant formula. For a nonempty list distribute f over the first weighted term and the remaining sum. Move the first coefficient outside the reading. Use the induction identity on the remaining sum.
-/

theorem moRowId {I : Type} (L : MoLin I) (f : MoFn I)
    (ys : MoTerms I) :
    moRow L f ys = L.ev (fun x => f x * moCombine ys x) := by
  induction ys with
  | nil => simp [moRow,moCombine,moConst]
  | cons y ys ih =>
    obtain ⟨c,g⟩ := y
    simp only [moRow,moCombine,Int.mul_add]
    rw [L.plus,ih]
    have e : (fun x => f x * (c*g x)) =
        (fun x => c * (f x*g x)) := by
      funext x
      exact Int.mul_left_comm _ _ _
    rw [e,L.times]

/-!

**Lemma 49.2 · The whole matrix.** The double sum with row list xs and column list ys equals the reading of the product of their combined observables.

**Proof.** Induct on the row list with columns fixed. Expanding the first term of the combined observable on the left gives one row multiplied by its coefficient. The row identity accounts for this term. The induction hypothesis accounts for the remaining rows. The empty case uses the constant zero again.
-/

theorem moMatrixId {I : Type} (L : MoLin I) (ys xs : MoTerms I) :
    moMatrix L ys xs =
      L.ev (fun x => moCombine xs x * moCombine ys x) := by
  induction xs with
  | nil => simp [moMatrix,moCombine,moConst]
  | cons y xs ih =>
    obtain ⟨c,f⟩ := y
    simp only [moMatrix,moCombine,Int.add_mul,Int.mul_assoc]
    rw [L.plus,L.times,moRowId,ih]

/-!
## Which matrix is being tested?

A single matrix built from a hand-picked list is a finite restriction. Testing all such lists is a different demand. The last exercise isolates the distinction. In particular, an algorithm that checks a short list must still justify why the selected features suffice for its claim.

**Exercise 49.3 · Combine the degree evidence.** When every term has an observable of level d, prove that its combined observable has level d as well.

**Solution.** On an empty list build the constant zero. On a nonempty list apply the scalar constructor to the first observable. The tail inherits the same level hypothesis. Combine the two constructions with the addition rule.
-/

theorem moCombinedLow {I : Type} (xs : MoTerms I) (d : Nat)
    (h : ∀ y ∈ xs, MoLow d y.2) : MoLow d (moCombine xs) := by
  induction xs with
  | nil => exact .const _ 0
  | cons y xs ih =>
    obtain ⟨c,f⟩ := y
    simp only [List.mem_cons] at h
    exact .add (.scale c (h _ (.inl rfl)))
      (ih fun z hz => h z (.inr hz))

/-!

**Exercise 49.4 · A full family of PSD tests.** Prove that level-d positivity is equivalent to nonnegativity of the matrix quadratic sum on every list of weighted level-d observables, using the same list on both sides.

**Solution.** For the forward implication, replace the matrix sum by the reading of the square of the combined observable and apply the preceding exercise. For the converse use a singleton list with coefficient one containing the proposed observable. Its combination is the observable itself.
-/

theorem moAllMatrices {I : Type} (L : MoLin I) (d : Nat) :
    MoPos L d ↔ ∀ xs : MoTerms I,
      (∀ y ∈ xs, MoLow d y.2) → 0 ≤ moMatrix L xs xs := by
  constructor
  · intro h xs hx
    rw [moMatrixId]
    exact h _ (moCombinedLow xs d hx)
  · intro h f hf
    have e := h [(1,f)] (by simpa using hf)
    rw [moMatrixId] at e
    simpa [moCombine] using e

/-!
# 50. Conditioning without dividing

Suppose an analyst wants to inspect the portion of a pseudoexpectation corresponding to one side of a cut. For a genuine probability distribution one might divide by the probability of that event. This can fail even for an ordinary distribution concentrated on the opposite side. We split the numerator first and retain the branch masses explicitly.

**Figure 50 · A single decision.** The parent receives the sum of the two unnormalized readings. Each child inherits one fewer degree of square tests.

For a fixed index i and Boolean b, define the branch reading of an observable f by applying the original functional to the gated version of f. The branch keeps the same space of observables. It is a new linear functional because a gate distributes over addition and commutes with integer scaling. The fields of the following definition check both identities at every world, including the closed side of the gate.
-/

def moBranch {I : Type} (L : MoLin I) (i : I) (b : Bool) :
    MoLin I where
  ev f := L.ev (moGate i b f)
  plus f g := by
    rw [← L.plus]
    apply congrArg L.ev
    funext x
    by_cases h : x i = b <;> simp [moGate,h]
  times k f := by
    rw [← L.times]
    apply congrArg L.ev
    funext x
    by_cases h : x i = b <;> simp [moGate,h]

/-!

**Lemma 50.1 · Add the branches.** On every observable the two branch readings add to the original reading.

**Proof.** Combine the gated readings using linearity. The pointwise sum of the two gated functions is the original function by the partition identity. Apply the functional to this equality.
-/

theorem moSplit {I : Type} (L : MoLin I) (i : I) (f : MoFn I) :
    (moBranch L i false).ev f + (moBranch L i true).ev f =
      L.ev f := by
  change L.ev (moGate i false f) + L.ev (moGate i true f) = _
  rw [← L.plus,moPartition]

/-!

**Theorem 50.2 · Spending one level.** A functional positive at level d+1 gives two branches each positive at level d.

**Proof.** Consider a proposed square of a level-d function f. The gated f has level d+1. Test its square in the parent and use the fact that a gated square equals the square of the gated function. The resulting reading is exactly the one demanded for the branch. The argument is uniform in the chosen Boolean.
-/

theorem moBranchPos {I : Type} (L : MoLin I) (i : I)
    (b : Bool) (d : Nat) (h : MoPos L (d+1)) :
    MoPos (moBranch L i b) d := by
  intro f hf
  have e := h _ (.gate i b hf)
  rw [(moGateSq i b f).1] at e
  exact e

/-!
## What the branch knows

An event of interest might be a repetition of the coordinate already exposed. Repeating the same question is a useful test of whether the branch construction has changed the meaning of the remaining observables. In particular no further assumption about positivity should be needed for the following identities.

**Exercise 50.3 · A repeated question.** Under the branch at i with setting b, show that applying the same gate again leaves the reading unchanged, and the gate for the other setting gives zero.

**Solution.** Applying the gate twice either passes the value twice or blocks it twice. Opposite settings cannot both pass, so the corresponding gated observable is identically zero. Use linearity on the zero constant for its reading.
-/

theorem moAgain {I : Type} (L : MoLin I) (i : I)
    (b : Bool) (f : MoFn I) :
    let K := moBranch L i b
    K.ev (moGate i b f) = K.ev f ∧
    K.ev (moGate i (!b) f) = 0 := by
  have u : moGate i b (moGate i b f) = moGate i b f := by
    funext x
    by_cases h : x i = b <;> simp [moGate,h]
  have v : moGate i b (moGate i (!b) f) = fun _ => 0 := by
    funext x
    cases b <;> cases e : x i <;> simp [moGate,e]
  simp only [moBranch,u,v,moConst,Int.zero_mul,and_self]

/-!

**Exercise 50.4 · Branch masses.** If the parent passes level d+1, prove that each branch mass is nonnegative and their sum is the parent mass.

**Solution.** In each branch, test the square of the constant one at level d. The sum identity is the splitting lemma on that same constant. No strictly positive mass is needed. A branch with mass zero participates in the equality on the same terms as any other branch.
-/

theorem moWeights {I : Type} (L : MoLin I) (i : I)
    (d : Nat) (h : MoPos L (d+1)) :
    0 ≤ moMass (moBranch L i false) ∧
    0 ≤ moMass (moBranch L i true) ∧
    moMass (moBranch L i false) +
      moMass (moBranch L i true) = moMass L := by
  refine ⟨?_,?_,moSplit L i (fun _ => 1)⟩
  · exact moBranchPos L i false d h _ (.const _ 1)
  · exact moBranchPos L i true d h _ (.const _ 1)

/-!
# 51. Forgetting a coordinate

A dynamic program for a problem on a cube can keep a list of unresolved coordinates. The list may contain duplicates or irrelevant indices. The relevant invariant is that agreement on all listed positions forces equality of the observable. Call this a support certificate. The certificate is an upper bound on what must be inspected, not an assertion that every listed coordinate is essential.

Fix a decidable equality on indices so that a coordinate update can be computed. The operation below sets coordinate i to b and keeps all other coordinates fixed. Substituting such a world into f produces a new observable. Compare this substitution with the gate of the last chapter. Substitution changes the input, whereas a gate can suppress the output entirely.
-/

def MoUses {I : Type} (is : List I) (f : MoFn I) :=
  ∀ x y, (∀ i ∈ is, x i = y i) → f x = f y

def moSet {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (x : MoWorld I) : MoWorld I := fun j => if j = i then b else x j

def moSub {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (f : MoFn I) : MoFn I := fun x => f (moSet i b x)

/-!

**Lemma 51.1 · Shrink the list.** If f uses the list with head i and tail is, then either substitution at i gives an observable using the tail.

**Proof.** Take worlds agreeing on the tail. After the two updates the new worlds agree at i because they received the same Boolean. At each remaining index, either it too equals i and both were overwritten, or the old agreement still applies. Use the support certificate of f on the updated worlds.
-/

theorem moShrink {I : Type} [DecidableEq I] (i : I) (b : Bool)
    (is : List I) (f : MoFn I) (h : MoUses (i::is) f) :
    MoUses is (moSub i b f) := by
  intro x y e
  apply h
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · simp [moSet]
  · simp [moSet,e j hj]

/-!

**Lemma 51.2 · Split with substitution.** The sum of the false branch applied to the false substitution and the true branch applied to the true substitution equals the parent reading of the original observable.

**Proof.** Combine the branch readings under the parent. At any world, exactly one gated term survives. In that term the substitution writes the value already present in the world. The updated world is equal to the original by equality at each coordinate. This gives the identity without a support or positivity hypothesis.
-/

theorem moCondition {I : Type} [DecidableEq I] (L : MoLin I)
    (i : I) (f : MoFn I) :
    (moBranch L i false).ev (moSub i false f) +
    (moBranch L i true).ev (moSub i true f) = L.ev f := by
  simp only [moBranch]
  rw [← L.plus]
  apply congrArg L.ev
  funext x
  have e : moSet i (x i) x = x := by
    funext j
    by_cases u : j = i <;> simp [moSet,u]
  cases h : x i <;> rw [h] at e <;> simp [moGate,moSub,h,e]

/-!
## The bottom of the recursion

The two following exercises will serve as the base case for extracting a discrete solution. Even an empty index type admits the all-false assignment. There is no need to postulate a populated domain or to select a witness by an external choice rule.

**Exercise 51.3 · No coordinates left.** If f uses the empty list, prove that it is the constant function with value at the all-false world.

**Solution.** Apply the support certificate to an arbitrary world and the specified all-false world. Agreement on the empty list is vacuous. Use function extensionality to identify the two observables.
-/

theorem moEmpty {I : Type} (f : MoFn I) (h : MoUses [] f) :
    f = (fun _ => f (fun _ => false)) := by
  funext x
  exact h x _ (by simp)

/-!

**Exercise 51.4 · Reading a leaf.** Under any functional and the empty support condition, evaluate the reading as the value at the all-false world times the mass.

**Solution.** Apply the functional to the equality from the preceding exercise. Evaluate the constant side by the scaling rule. Even a signed functional with negative mass satisfies this identity.
-/

theorem moLeaf {I : Type} (L : MoLin I) (f : MoFn I)
    (h : MoUses [] f) :
    L.ev f = f (fun _ => false) * moMass L := by
  exact (congrArg L.ev (moEmpty f h)).trans (moConst L _)

/-!
# 52. Exactness at the size of the support

A natural ceiling on the cost of a hierarchy is the number of variables one must actually inspect. If a function needs just five coordinates among a million, spending a million levels on this function would miss an opportunity. The support list of the previous chapter measures the available shortcut. We start with a theorem about an upper bound B already known on every world.

## The same bound for a functional

We seek an inequality involving no division. Use the full mass multiplied by B on the right. This stronger bookkeeping convention demands a conclusion even on a branch with no mass. The base case below is where positivity of mass matters, especially if the bound itself is negative.

**Proposition 52.1 · The leaf inequality.** For an empty support list, a functional positive at level zero and an upper bound B holding at every world, the reading is at most B times the mass.

**Proof.** Test the constant one to establish nonnegative mass. Evaluate the observable by the leaf formula and multiply the bound at the all-false world by the mass. This does not use any sign condition on B.
-/

theorem moLeafUpper {I : Type} (L : MoLin I) (f : MoFn I)
    (u : MoUses [] f) (B : Int) (h : MoPos L 0)
    (g : ∀ x, f x ≤ B) : L.ev f ≤ B * moMass L := by
  have p : 0 ≤ moMass L := h _ (.const _ 1)
  rw [moLeaf L f u]
  exact Int.mul_le_mul_of_nonneg_right (g _) p

/-!

**Theorem 52.2 · Exact upper comparison.** Take any list of indices with decidable equality and an observable using that list. If L is positive at level equal to the list length and f is at most B everywhere, then L applied to f is at most B times the mass of L.

**Proof.** Induct over the list. Use the leaf inequality for an empty list. At a head i, substitute each of its two settings in f and send the matching functional to that branch. The tail is a support for the new observable, the parent positivity pays for the required tail level and the bound holds at the updated worlds. Apply induction twice. The sum of the branch readings is the parent reading and the masses add to the parent mass. Distribute B to conclude.
-/

theorem moExact {I : Type} [DecidableEq I] (is : List I)
    (L : MoLin I) (f : MoFn I) (B : Int) (u : MoUses is f)
    (h : MoPos L is.length) (g : ∀ x, f x ≤ B) :
    L.ev f ≤ B * moMass L := by
  induction is generalizing L f with
  | nil => exact moLeafUpper L f u B h g
  | cons i is ih =>
    have step (b : Bool) :=
      ih (moBranch L i b) (moSub i b f) (moShrink i b is f u)
        (moBranchPos L i b is.length h) (fun x => g (moSet i b x))
    have e := Int.add_le_add (step false) (step true)
    rw [moCondition,← Int.mul_add,(moWeights L i is.length h).2.2]
      at e
    exact e

/-!
## Do point witnesses suffice?

The theorem is only one direction of the relationship between the discrete and relaxed questions. For the reverse direction one can use a functional concentrated on a single assignment. The argument is instructive because the assignment can be chosen after a claim about every admissible functional has been made.

**Exercise 52.3 · A converse.** At any fixed level d, suppose every positive-at-d functional of mass one reads f at most B. Prove f is at most B at every world.

**Solution.** Pick any world and use point evaluation as the functional. Its mass and positivity are already known. The reading in the hypothesis then reduces to the value at that world.
-/

theorem moConverse {I : Type} (f : MoFn I) (B : Int) (d : Nat)
    (h : ∀ L : MoLin I, MoPos L d → moMass L = 1 → L.ev f ≤ B) :
    ∀ x, f x ≤ B := by
  intro x
  exact h (moPoint x) (moPointPos x d).2 rfl

/-!

**Exercise 52.4 · A high ambient dimension.** Fix an index i in any type with decidable equality. Suppose the two integer payoffs a and b are at most B. Prove that a level-one positive functional reads the payoff choosing a on true and b on false at most B times mass.

**Solution.** Use the one-element support list. Agreement at i makes the payoff identical at both worlds. The pointwise upper bound follows by splitting the bit. Apply the exact comparison theorem at list length one.
-/

theorem moOneBit {I : Type} [DecidableEq I] (L : MoLin I)
    (i : I) (a b B : Int) (ha : a ≤ B) (hb : b ≤ B)
    (h : MoPos L 1) :
    L.ev (fun x => if x i then a else b) ≤ B * moMass L := by
  apply moExact [i] L _ B _ h
  · intro x
    split <;> assumption
  · intro x y e
    simp only [e i (by simp)]

/-!
# 53. A constructive witness for the upper bound

An exactness theorem with an unknown constant is only part of an optimization result. To obtain a pair of certificates, we also want a world whose value reaches the proposed bound. The procedure in this chapter constructs such a world from a support list and an evaluation function. It never inspects a moment functional. This makes it useful as a reference for testing small relaxations.

Given two worlds, keep the first if its payoff is at least the other one and keep the second otherwise. On a nonempty support list, recursively solve the two subproblems obtained by fixing the head. Restore the selected bit in each candidate and compare the resulting worlds using the original payoff. On an empty list use the all-false world.
-/

def moBetter {I : Type} (f : MoFn I) (x y : MoWorld I) :=
  if f y ≤ f x then x else y

def moPick {I : Type} [DecidableEq I] :
    List I → MoFn I → MoWorld I
  | [], _ => fun _ => false
  | i::is, f =>
    moBetter f
      (moSet i false (moPick is (moSub i false f)))
      (moSet i true (moPick is (moSub i true f)))

/-!

**Lemma 53.1 · Both candidates are covered.** The payoff at the result of the comparison dominates the payoffs at both its inputs.

**Proof.** Split the definition at its single comparison. In the first branch the left value is retained and the tested inequality covers the right value. In the second branch the strict reverse comparison covers the left value.
-/

theorem moBetterBoth {I : Type} (f : MoFn I) (x y : MoWorld I) :
    f x ≤ f (moBetter f x y) ∧ f y ≤ f (moBetter f x y) := by
  unfold moBetter
  split <;> omega

/-!

**Theorem 53.2 · A maximizing assignment.** For any valid support list the chosen world attains a value at least that of each given world.

**Proof.** Fix a comparison world x. Induct on the support list while allowing the payoff to change. In the empty case all worlds have the same payoff. Otherwise take the child corresponding to x at the head index. The child objective uses the tail. Its optimum dominates its value at x, and substituting the bit already present in x leaves the assignment unchanged. The last comparison dominates that child after its bit has been restored.
-/

theorem moPickBest {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (x : MoWorld I) :
    f x ≤ f (moPick is f) := by
  induction is generalizing f with
  | nil =>
    exact Int.le_of_eq (h x _ (by simp))
  | cons i is ih =>
    have u := ih (moSub i (x i) f) (moShrink i (x i) is f h)
    have r : moSet i (x i) x = x := by
      funext j
      by_cases e : j = i <;> simp [moSet,e]
    unfold moSub at u
    rw [r] at u
    rw [moPick]
    refine Int.le_trans u ?_
    cases e : x i
    · exact (moBetterBoth f _ _).1
    · exact (moBetterBoth f _ _).2

/-!
## An explicit pair

For a maximization objective the discrete solution gives a lower bound, while an upper comparison controls every level-feasible functional. This pair can be checked without any assumption that an algorithm for numerical SDP has terminated. In larger problems enumerating all branches may be much less attractive than using local certificates.

**Exercise 53.3 · Attainment and domination together.** Given a valid support list for f, let y be the chosen world. Show that point evaluation at y passes the list-length level with unit mass, and every functional positive at that level reads f at most f(y) times its own mass.

**Solution.** Use the point evaluation test for the first clause. For the second, use the maximizing property to discharge the pointwise hypothesis in the exact comparison theorem.
-/

theorem moOptimal {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) :
    let y := moPick is f
    (moMass (moPoint y) = 1 ∧ MoPos (moPoint y) is.length) ∧
    ∀ L : MoLin I, MoPos L is.length →
      L.ev f ≤ f y * moMass L := by
  intro y
  exact ⟨moPointPos y _,fun L p =>
    moExact is L f (f y) h p (moPickBest is f h)⟩

/-!

**Exercise 53.4 · An incomplete support.** Give a one-bit example on which an empty support list returns zero while value one is attainable.

**Solution.** Use a single index of type Unit. Reward a true bit by one. The empty list returns the all-false world regardless of the payoff. The all-true world has payoff one. These worlds also witness failure of the support claim.
-/

theorem moIncomplete :
    let f : MoFn Unit := moLit () true
    f (moPick [] f) = 0 ∧ f (fun _ => true) = 1 ∧
    ¬MoUses [] f := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have e := h (fun _ => false) (fun _ => true) (by simp)
  exact absurd e (by decide)

/-!
# 54. A second proof language for the cube

A moment relaxation supplies upper bounds by testing a linear functional. The other side of the argument constructs a certificate for the slack itself. On a cube the slack is a function, so an identity only needs to hold on assignments. For example the square of a literal can be replaced by the literal even though a real variable away from the cube would not satisfy the same equation.

A weighted sum-of-squares certificate at level d is built by three rules. Take a square of a level-d observable. Add two certified expressions. Multiply an existing certificate by a nonnegative integer. We record the presented expression as an index of the predicate. A proposed equality can therefore be used to change the target of a derivation.
-/

inductive MoSOS {I : Type} (d : Nat) : MoFn I → Prop where
  | square {f : MoFn I} :
      MoLow d f → MoSOS d (fun x => f x * f x)
  | add {f g : MoFn I} : MoSOS d f → MoSOS d g →
      MoSOS d (fun x => f x + g x)
  | weight {f : MoFn I} (k : Int) :
      0 ≤ k → MoSOS d f → MoSOS d (fun x => k * f x)

/-!

**Theorem 54.1 · Evaluation of a certificate.** If f has a certificate at level d then every level-d positive functional reads f as a nonnegative integer.

**Proof.** Induct on the certificate. The square case is the positivity assumption. In the addition case linearity gives the sum of the two nonnegative readings. In the weighted case linearity gives the product of the nonnegative coefficient and the prior reading.
-/

theorem moSound {I : Type} (d : Nat) (L : MoLin I)
    (h : MoPos L d) (f : MoFn I) (s : MoSOS d f) :
    0 ≤ L.ev f := by
  induction s with
  | square e => exact h _ e
  | add _ _ u v =>
    rw [L.plus]
    exact Int.add_nonneg u v
  | weight k hk _ u =>
    rw [L.times]
    exact Int.mul_nonneg hk u

/-!

**Lemma 54.2 · A gated certificate.** Applying a gate to a certified observable produces a certificate at the next level.

**Proof.** Induct over the construction. For a square use the square of the gated root and spend one additional degree. For addition the gate distributes over the sum. For a weight it commutes with the scalar. Both identities follow by fixing a world and asking whether the gate passes. The two recursive rules retain the extra level already paid.
-/

theorem moGateCert {I : Type} (i : I) (b : Bool)
    (d : Nat) (f : MoFn I) (s : MoSOS d f) :
    MoSOS (d+1) (moGate i b f) := by
  induction s with
  | @square f e =>
    rw [← (moGateSq i b f).1]
    exact .square (.gate _ _ e)
  | @add f g _ _ u v =>
    have eq : moGate i b (fun x => f x + g x) =
        fun x => moGate i b f x + moGate i b g x := by
      funext x
      by_cases h : x i = b <;> simp [moGate,h]
    rw [eq]
    exact .add u v
  | @weight f k hk _ u =>
    have eq : moGate i b (fun x => k * f x) =
        fun x => k * moGate i b f x := by
      funext x
      by_cases h : x i = b <;> simp [moGate,h]
    rw [eq]
    exact .weight k hk u

/-!
## What a coefficient buys

Integer coefficients make the following base case cheap. The certificate for a large nonnegative number need not store a long repeated list of identical squares. The weight rule places the number directly next to a unit square. On the dual side, the sign of that weight is precisely the assumption used to preserve a lower bound of zero.

**Exercise 54.3 · A constant slack.** Prove that any nonnegative integer constant admits a certificate at every level.

**Solution.** Use the square of the constant one and give it the specified weight. Simplify the two products with one.
-/

theorem moPositiveConst {I : Type} (k : Int) (hk : 0 ≤ k)
    (d : Nat) : MoSOS (I := I) d (fun _ => k) := by
  have e : MoSOS (I := I) d (fun _ => 1*1) :=
    .square (.const d 1)
  simpa using MoSOS.weight k hk e

/-!

**Exercise 54.4 · A negative evaluation rules out every level.** If f has a negative value at a given assignment x, show that no level-d certificate can exist, for arbitrary d.

**Solution.** Use evaluation at x as the positive functional. A certificate would give a nonnegative reading there, which is incompatible with the strict inequality. This refutation does not need a bound on the degree of f.
-/

theorem moNegative {I : Type} (d : Nat) (f : MoFn I)
    (x : MoWorld I) (h : f x < 0) : ¬MoSOS d f := by
  intro s
  have e := moSound d (moPoint x) (moPointPos x d).2 f s
  exact Int.not_le_of_gt h e

/-!
# 55. A local completeness theorem

A proof of nonnegativity on a finite table could be given by writing every entry down. Can one turn such a case analysis into an algebraic certificate with controlled degree? A support list provides the decision tree. We shall splice the two child certificates with gates, so a degree increase depends on how many decisions are made along a path.

**Figure 55 · Joining two certificates.** After evaluating both child slacks, gate them by the two settings and add. A path through the tree spends one degree at this decision.

## The branching identity

This time work on the observable itself before any evaluation by a linear functional. The two children are the restrictions to a false or true head bit. The gates restore the original dependence on that bit. Although substitution and gating have different roles, using them in this order is exactly what allows a local tree of decisions to become a global sum of squares.

**Lemma 55.1 · Joining two children.** Gate each substituted observable by its matching setting. The sum of these two observables equals the original function.

**Proof.** Evaluate at an arbitrary world by the point functional. The split with substitution lemma gives the required identity at that world. Function extensionality turns the pointwise statement into equality of the two functions.
-/

theorem moJoin {I : Type} [DecidableEq I] (i : I) (f : MoFn I) :
    (fun x => moGate i false (moSub i false f) x +
      moGate i true (moSub i true f) x) = f := by
  funext x
  exact moCondition (moPoint x) i f

/-!

**Theorem 55.2 · Completeness on a support.** For indices with decidable equality, every everywhere nonnegative integer observable using a list of length n admits a weighted sum-of-squares certificate at level n.

**Proof.** Induct on the list. At the empty list replace the function by its value at the all-false world and use the constant certificate. At a head i, each substitution is nonnegative because every updated world is a valid input. Each uses the tail, so induction supplies the certificates on both sides. Gate the two results and add them. The joining identity gives the desired observable and the increased level is exactly the new list length.
-/

theorem moComplete {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (p : ∀ x, 0 ≤ f x) :
    MoSOS is.length f := by
  induction is generalizing f with
  | nil =>
    rw [moEmpty f h]
    exact moPositiveConst _ (p _) _
  | cons i is ih =>
    have c (b : Bool) := ih (moSub i b f) (moShrink i b is f h)
      (fun x => p (moSet i b x))
    have u := moGateCert i false _ _ (c false)
    have v := moGateCert i true _ _ (c true)
    have e := MoSOS.add u v
    rw [moJoin] at e
    exact e

/-!
## A common target for both proof languages

Define the upper slack of a bound B to be B minus the objective. Certifying the slack proves an upper bound, while representing the objective minus B would be appropriate for a lower bound. The following two exercises track the sign all the way through to a witness of tightness.
-/

def moSlack {I : Type} (B : Int) (f : MoFn I) : MoFn I :=
  fun x => B + (-1) * f x

/-!

**Exercise 55.3 · Upper slack.** Under a valid support hypothesis, prove that the upper slack has a certificate at the support length if and only if the objective is at most B at every world.

**Solution.** A certificate gives nonnegativity on evaluating at each world. Rearrange the scalar inequality. Conversely an upper bound makes the slack nonnegative. Subtracting from a constant preserves agreement on the support, so completeness applies to that slack.
-/

theorem moSlackIff {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) (B : Int) :
    MoSOS is.length (moSlack B f) ↔ ∀ x, f x ≤ B := by
  constructor
  · intro s x
    have e : 0 ≤ moSlack B f x :=
      moSound _ _ (moPointPos x _).2 _ s
    unfold moSlack at e
    omega
  · intro p
    apply moComplete
    · intro x y e
      unfold moSlack
      rw [h x y e]
    · intro x
      have e := p x
      unfold moSlack
      omega

/-!

**Exercise 55.4 · Zero residual.** Given a valid support list for f, take the value at the world returned by the search as B. Prove existence of the upper slack certificate at the support length and show that its value at the returned world is zero.

**Solution.** The maximizing assignment theorem supplies the inequality needed for the slack equivalence. At the returned assignment, subtraction of its own value leaves zero. This provides a discrete lower witness and a matching upper certificate in the same statement.
-/

theorem moTight {I : Type} [DecidableEq I] (is : List I)
    (f : MoFn I) (h : MoUses is f) :
    let y := moPick is f
    MoSOS is.length (moSlack (f y) f) ∧ moSlack (f y) f y = 0 := by
  refine ⟨(moSlackIff is f h _).mpr (moPickBest is f h),?_⟩
  unfold moSlack
  omega

/-!
# 56. Sparse objectives and local budgets

A graph with a million vertices may have its edges divided into tiny clusters. If one could certify an upper bound separately on each cluster and add the bounds, a short local proof might replace an unmanageable global one. The danger lies in tightness. The assignments attaining the separate bounds might disagree on shared vertices.

The present chapter studies soundness. Every local certificate must be readable at a common level, and the sum of the local slacks must be the slack for the sum of the rewards. At this stage there is no hypothesis concerning the intersections of clusters. Such a hypothesis would become relevant if we tried to build one optimizer out of different local ones.

**Lemma 56.1 · Raising a certificate.** A certificate at level d can be used at any level e with d at most e.

**Proof.** First raise every root by a single level using the padding rule, preserving addition and weights. This gives a one-step increase for any certificate. Induct on the comparison of natural numbers to repeat that operation until the required level is reached.
-/

theorem moPad {I : Type} (d e : Nat) (f : MoFn I)
    (s : MoSOS d f) (h : d ≤ e) : MoSOS e f := by
  have one (k : Nat) (g : MoFn I) (c : MoSOS k g) :
      MoSOS (k+1) g := by
    induction c with
    | square a => exact .square (moRaise a)
    | add _ _ a b => exact .add a b
    | weight n hn _ a => exact .weight n hn a
  induction h with
  | refl => exact s
  | step _ ih => exact one _ _ ih

/-!

**Proposition 56.2 · Add two upper certificates.** Suppose f and g have certified upper slacks for bounds B and C at a common level. Then the sum of the objectives has a certified upper slack for bound B+C at the same level.

**Proof.** Add the two certificates. The represented function is the sum of B minus f and C minus g. Distribute the minus sign and rearrange to obtain the slack for the joint problem. Equality is evaluated pointwise on the original domain.
-/

theorem moAddUpper {I : Type} (d : Nat) (f g : MoFn I)
    (B C : Int) (s : MoSOS d (moSlack B f))
    (t : MoSOS d (moSlack C g)) :
    MoSOS d (moSlack (B+C) (fun x => f x + g x)) := by
  have e : moSlack (B+C) (fun x => f x + g x) =
      fun x => moSlack B f x + moSlack C g x := by
    funext x
    simp only [moSlack]
    omega
  rw [e]
  exact .add s t

/-!
## Translate a certificate back to a matrix bound

A useful verification interface takes a proposed upper number, the slack identity and a cost for the largest square root used. The verifier can then state a bound for every admissible functional even if no functional has yet been supplied. An application can separately look for a high-scoring assignment to close the gap.

**Exercise 56.3 · Read the slack.** Show that level-d positivity and a level-d upper certificate imply that the reading of the objective is at most B times the mass.

**Solution.** Apply soundness to the slack. Open the reading of its sum, evaluate the constant part and pull minus one outside the second reading. Move that negative term to the other side.
-/

theorem moUpper {I : Type} (d : Nat) (L : MoLin I)
    (f : MoFn I) (B : Int) (h : MoPos L d)
    (s : MoSOS d (moSlack B f)) :
    L.ev f ≤ B * moMass L := by
  have e := moSound d L h _ s
  unfold moSlack at e
  rw [L.plus,moConst,L.times] at e
  omega

/-!

**Exercise 56.4 · Simultaneous saturation.** Suppose the two individual payoffs at a given world are at most their respective bounds. Prove that the total value equals the total bound precisely when both individual equalities hold.

**Solution.** Each difference between bound and payoff is nonnegative. If either difference were positive their sum would also be positive. Conversely, adding the two equalities suffices. This scalar observation localizes a failed attempt to prove sharpness.
-/

theorem moSaturate {I : Type} (f g : MoFn I) (x : MoWorld I)
    (B C : Int) (a : f x ≤ B) (b : g x ≤ C) :
    f x + g x = B+C ↔ f x = B ∧ g x = C := by
  omega

/-!
# 57. Many clusters and a shared bit

Package a local problem as a support list, a payoff and a cap. This is a proposal for a certificate. The actual proof obligations are separate. On each cluster the listed coordinates must suffice, the local payoff must be bounded by its cap, and the support length must fit the common budget. The global list may contain repeated clusters. Such a repetition contributes twice to the objective and twice to the cap.
-/

structure MoBlock (I : Type) where
  scope : List I
  reward : MoFn I
  cap : Int

def moReward {I : Type} : List (MoBlock I) → MoFn I
  | [] => fun _ => 0
  | r::rs => fun x => r.reward x + moReward rs x

def moCap {I : Type} : List (MoBlock I) → Int
  | [] => 0
  | r::rs => r.cap + moCap rs

def MoCheck {I : Type} (d : Nat) (r : MoBlock I) :=
  r.scope.length ≤ d ∧ MoUses r.scope r.reward ∧
    ∀ x, r.reward x ≤ r.cap

/-!

**Theorem 57.1 · One level for the entire list.** If every listed cluster passes the three checks at budget d, the sum of the cluster caps is a level-d certified upper bound for the sum of the rewards.

**Proof.** The empty list has zero slack. For the head cluster use completeness on its support and pad the resulting certificate to the common level. Apply induction to the tail, which inherits all the checks. Combine the two bounds by addition at this common level. The number of clusters does not enter the level expression.
-/

theorem moSparse {I : Type} [DecidableEq I]
    (rs : List (MoBlock I)) (d : Nat)
    (h : ∀ r ∈ rs, MoCheck d r) :
    MoSOS d (moSlack (moCap rs) (moReward rs)) := by
  induction rs with
  | nil =>
    exact moPositiveConst (I := I) 0 (by decide) d
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    obtain ⟨n,u,v⟩ := h r (.inl rfl)
    have s := (moSlackIff r.scope r.reward u r.cap).mpr v
    have t := ih fun a ha => h a (.inr ha)
    exact moAddUpper d _ _ _ _ (moPad _ d _ s n) t

/-!

**Lemma 57.2 · A common witness.** If one world attains every listed cap, its global reward is the sum of those caps.

**Proof.** For an empty list both values are zero. Otherwise use equality at the first cluster and apply the same argument to every later cluster at this very world. Combine the two equalities under addition.
-/

theorem moCommon {I : Type} (rs : List (MoBlock I))
    (x : MoWorld I) (h : ∀ r ∈ rs, r.reward x = r.cap) :
    moReward rs x = moCap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    simp only [moReward,moCap,h r (.inl rfl),
      ih (fun a ha => h a (.inr ha))]

/-!
## A minimal incompatibility

Consider two local problems on the same bit. One rewards a false bit and one rewards a true bit. Each sees just one variable. A procedure that reports only the individually optimal numbers cannot see how the two demands interact. This example provides a test for a proposed decomposition algorithm before it is tried on a graph.
-/

def moWish (b : Bool) : MoBlock Unit := ⟨[()],moLit () b,1⟩

/-!

**Exercise 57.3 · Each wish can be granted.** For either target b, check the block at level one and exhibit a world attaining its cap.

**Solution.** The list has length one. Agreement at its only index determines the indicator, whose value is either zero or one. The constant world with bit b earns one.
-/

theorem moGrant (b : Bool) :
    MoCheck 1 (moWish b) ∧
    (moWish b).reward (fun _ => b) = (moWish b).cap := by
  refine ⟨⟨Nat.le_refl 1,?_,?_⟩,?_⟩
  · intro x y e
    simp [moWish,moLit,moGate,e () (by simp [moWish])]
  · intro x
    simp [moWish,moLit,moGate]
    split <;> decide
  · simp [moWish,moLit,moGate]

/-!

**Exercise 57.4 · One unit of slack everywhere.** For the list consisting of the false wish and the true wish, prove that the cap sum is two but the global reward is one at every world.

**Solution.** The two unit caps add to two. Exactly one of the Boolean indicators passes at the shared bit. Thus the global value is one irrespective of the choice. A global certificate at value one would have to exploit this interaction.
-/

theorem moCannot :
    let rs := [moWish false,moWish true]
    moCap rs = 2 ∧ ∀ x, moReward rs x = 1 := by
  refine ⟨rfl,?_⟩
  intro x
  cases h : x () <;> simp [moReward,moWish,moLit,moGate,h]

/-!
# 58. A triangle has two ledgers

Return to the three-edge problem of Chapter 30. We now use actual cut units. An edge contributes one if its two endpoint bits differ and zero otherwise. The variables can be indices in a larger graph. A triple need not be isolated from the rest of the instance. Every identity in this chapter is local to the three specified coordinates.
-/

def moDis {I : Type} (i j : I) : MoFn I :=
  fun x => if x i = x j then 0 else 1

def moCut {I : Type} (i j k : I) : MoFn I :=
  fun x => moDis i j x + moDis j k x + moDis k i x

def moImbalance {I : Type} (i j k : I) : MoFn I :=
  fun x => moSpin i x + moSpin j x + moSpin k x

/-!

**Lemma 58.1 · Two patterns on an edge.** The disagreement observable for any pair of indices has a level-two construction.

**Proof.** Sum two products of literals, one selecting the pattern false then true and the other selecting true then false. The products have level two by the product rule. Check the four bit pairs to identify their sum with disagreement. These patterns cannot both be satisfied even when the indices coincide.
-/

theorem moDisLow {I : Type} (i j : I) : MoLow 2 (moDis i j) := by
  have h : moDis i j = fun x =>
      moLit i false x * moLit j true x +
      moLit i true x * moLit j false x := by
    funext x
    cases a : x i <;> cases b : x j <;>
      simp [moDis,moLit,moGate,a,b]
  rw [h]
  exact .add (moProduct (moLiteral _ _) (moLiteral _ _))
    (moProduct (moLiteral _ _) (moLiteral _ _))

/-!
## The imbalance square

An SDP at the first level may inspect the square of an affine observable. The natural choice is the total spin of the three vertices. If the bits all agree, the imbalance is large in absolute value. When one vertex is isolated on the other side, a residual unit of imbalance remains. The identity below separates the effect of positivity from the stronger discrete observation about that unit.

**Proposition 58.2 · The affine certificate.** The imbalance has level one. Its square equals nine minus four times the number of edges cut, as an identity of functions.

**Proof.** Add the three level-one sign constructions. For the identity inspect all choices of the three bits. When all agree the square is nine and no edge is cut. In each remaining pattern the square is one and two edges are cut. The computations use only the three bit values.
-/

theorem moNine {I : Type} (i j k : I) :
    MoLow 1 (moImbalance i j k) ∧
    (fun x => moImbalance i j k x * moImbalance i j k x) =
      (fun x => 9 + (-4) * moCut i j k x) := by
  refine ⟨.add (.add (moSign i).1 (moSign j).1) (moSign k).1,?_⟩
  funext x
  cases a : x i <;> cases b : x j <;> cases c : x k <;>
    simp [moImbalance,moSpin,moLit,moGate,moCut,moDis,a,b,c]

/-!

**Exercise 58.3 · A level-one bound in cut units.** For any level-one positive functional show that four times its triangle reading is at most nine times its mass.

**Solution.** Test the square of the imbalance. Replace the square by the affine expression in the cut observable and evaluate using the three linearity rules. The resulting inequality is the desired bound. With positive mass the bound on the normalized reading is nine quarters.
-/

theorem moNineBound {I : Type} (L : MoLin I) (i j k : I)
    (h : MoPos L 1) :
    4 * L.ev (moCut i j k) ≤ 9 * moMass L := by
  have e := h _ (moNine i j k).1
  rw [(moNine i j k).2,L.plus,moConst,L.times] at e
  omega

/-!

**Exercise 58.4 · Possible discrete values.** Prove that every triangle cut on a world has value either zero or two.

**Solution.** Enumerate the eight bit patterns. The two constant patterns give zero. In the other six, the edges incident with the minority vertex cross and the remaining one does not. The conclusion is a disjunction, stronger than just an upper bound.
-/

theorem moParity {I : Type} (i j k : I) (x : MoWorld I) :
    moCut i j k x = 0 ∨ moCut i j k x = 2 := by
  cases a : x i <;> cases b : x j <;> cases c : x k <;>
    simp [moCut,moDis,a,b,c]

/-!
# 59. Closing the gap with one more level

The discrete slack at value two has only two possible values. A quadratic polynomial relation on that slack gives a certificate much shorter than the general construction at support size three. The distinction between the levels is the cost of the root. In Chapter 58 the root was a sum of three individual spins. Here it already contains the edge products.

## A square from the slack itself

Write q for two minus the number of cut edges. Our integer proof language is especially convenient when the right coefficient would otherwise be a fraction. We look for a small positive multiple of the desired slack that is exactly a square. The final comparison can cancel this positive multiplier.

**Proposition 59.1 · A quadratic root.** The slack q is at level two and its square equals two times q pointwise.

**Proof.** Add the three level-two edge constructions and subtract this sum from the level-two constant two. The preceding parity result says that q equals either two or zero at each world. Both values satisfy the asserted equation.
-/

theorem moTwo {I : Type} (i j k : I) :
    let q := moSlack 2 (moCut i j k)
    MoLow 2 q ∧ (fun x => q x * q x) = (fun x => 2 * q x) := by
  have c : MoLow 2 (moCut i j k) :=
    .add (.add (moDisLow i j) (moDisLow j k)) (moDisLow k i)
  refine ⟨.add (.const _ _) (.scale _ c),?_⟩
  funext x
  rcases moParity i j k x with h | h <;> simp [moSlack,h]

/-!

**Theorem 59.2 · The strengthened bound.** For every functional positive at level two, its triangle reading is at most twice its mass.

**Proof.** Apply positivity to the square of q. Replace the square by twice q, use integer homogeneity and open the slack. This gives twice the difference between twice the mass and the cut reading as a nonnegative number. Cancel the positive two.
-/

theorem moTwoBound {I : Type} (L : MoLin I) (i j k : I)
    (h : MoPos L 2) : L.ev (moCut i j k) ≤ 2*moMass L := by
  have e := h _ (moTwo i j k).1
  rw [(moTwo i j k).2,L.times] at e
  unfold moSlack at e
  rw [L.plus,moConst,L.times] at e
  omega

/-!
## Separate vertices for a lower witness

The upper argument allowed the same coordinate in more than one slot. To exhibit the full pattern of attainable values, use a type with three distinct constructors. Their names A, B and C are labels, not the data matrices of the earlier chapters. A triple of bits now determines a world with no remaining coordinates.
-/

inductive MoSite where
  | A | B | C
deriving DecidableEq

def moBits (a b c : Bool) : MoWorld MoSite
  | .A => a
  | .B => b
  | .C => c

def moTri := moCut MoSite.A MoSite.B MoSite.C

/-!

**Exercise 59.3 · A point witness at every level.** Exhibit one world with triangle value two whose point evaluation has unit mass and is positive at every level.

**Solution.** Put only the first vertex on the true side. The two adjacent edges cross. Use the point evaluation result at arbitrary level. Together with the strengthened bound this witness settles the level-two optimum.
-/

theorem moTwoPoint :
    ∃ x : MoWorld MoSite, moTri x = 2 ∧ moMass (moPoint x) = 1 ∧
      ∀ d, MoPos (moPoint x) d := by
  exact ⟨moBits true false false,rfl,rfl,fun d =>
    (moPointPos _ d).2⟩

/-!

**Exercise 59.4 · Store a scaled certificate.** In the weighted sum-of-squares predicate, certify twice the upper slack at bound two and level two for any triple.

**Solution.** Rewrite the target using the square identity in reverse. Its root has the required degree by the first clause of the same result. A single square node now finishes the derivation.
-/

theorem moTwoCert {I : Type} (i j k : I) :
    MoSOS 2 (fun x => 2 * moSlack 2 (moCut i j k) x) := by
  rw [← (moTwo i j k).2]
  exact .square (moTwo i j k).1

/-!
# 60. What can the first level test?

The bound of nine quarters could be loose even at level one. To prove otherwise we need an adversarial functional that reaches this value and is nonnegative on the square of every permissible root. Trying a few random coefficient vectors cannot discharge that universal requirement. We first derive a shape theorem for root functions on the three-site cube.

Use the three true indicators as coordinate functions X, Y and Z. Call an observable affine if it has the form a + bX + cY + dZ with integer coefficients. We want to show that the construction rules of Chapter 46 cannot generate anything else at the first level. The possible use of gates with false settings makes it useful to handle a gated constant separately.
-/

def moX := moLit MoSite.A true
def moY := moLit MoSite.B true
def moZ := moLit MoSite.C true

def MoAffine (f : MoFn MoSite) :=
  ∃ a b c d : Int, ∀ x, f x = a + b*moX x + c*moY x + d*moZ x

/-!

**Lemma 60.1 · Level zero is constant.** If the level of a construction is zero, its observable has the same value at every world, over any index type.

**Proof.** Induct on the construction with its level equation retained. Constants are immediate. For a sum, add the two constant values provided by induction. For a scalar, multiply the previous value. The gate case is impossible because a successor cannot be zero.
-/

theorem moZero {I : Type} {d : Nat} {f : MoFn I}
    (h : MoLow d f) (e : d = 0) : ∃ c : Int, ∀ x, f x = c := by
  induction h with
  | const _ k => exact ⟨k,fun _ => rfl⟩
  | add _ _ r s =>
    obtain ⟨a,ha⟩ := r e
    obtain ⟨b,hb⟩ := s e
    exact ⟨a+b,fun x => by simp only [ha,hb]⟩
  | scale k _ r =>
    obtain ⟨a,ha⟩ := r e
    exact ⟨k*a,fun x => by simp only [ha]⟩
  | gate => contradiction

/-!

**Exercise 60.2 · The six gated constants.** On the three-site cube, prove that gating the constant k by any single literal yields an affine observable.

**Solution.** With a true setting put coefficient k on the selected coordinate and zero elsewhere. With a false setting use constant k and coefficient minus k on that coordinate. Check the two values of the selected bit. The other coefficients vanish.
-/

theorem moGateAffine (i : MoSite) (b : Bool) (k : Int) :
    MoAffine (moGate i b (fun _ => k)) := by
  cases i <;> cases b
  · refine ⟨k,-k,0,0,?_⟩
    intro x
    cases h : x .A <;> simp [moX,moLit,moGate,h] <;> omega
  · refine ⟨0,k,0,0,?_⟩
    intro x
    cases h : x .A <;> simp [moX,moLit,moGate,h]
  · refine ⟨k,0,-k,0,?_⟩
    intro x
    cases h : x .B <;> simp [moY,moLit,moGate,h] <;> omega
  · refine ⟨0,0,k,0,?_⟩
    intro x
    cases h : x .B <;> simp [moY,moLit,moGate,h]
  · refine ⟨k,0,0,-k,?_⟩
    intro x
    cases h : x .C <;> simp [moZ,moLit,moGate,h] <;> omega
  · refine ⟨0,0,0,k,?_⟩
    intro x
    cases h : x .C <;> simp [moZ,moLit,moGate,h]

/-!
## A change of representation

Every construction is given by a tree. An affine representation is just a list of four coefficients. We will pass from the first to the second in order to reduce a positivity assertion to a polynomial identity in four integers. The change of representation must work uniformly over the observable, including presentations padded by unnecessary constants and sums.

**Theorem 60.3 · Affine normal form.** Every observable on the three-site cube constructed at a level at most one is affine.

**Proof.** Induct on its construction. Constants use only the first coefficient. Addition and scaling operate component by component on the representations from induction. A gate is possible only above an input of level zero. The first lemma identifies that input as a constant function. Substitute it and use the six cases already proved.
-/

theorem moAffineLow {d : Nat} {f : MoFn MoSite}
    (h : MoLow d f) (e : d ≤ 1) : MoAffine f := by
  induction h with
  | const _ k => exact ⟨k,0,0,0,fun x => by simp⟩
  | add _ _ r s =>
    obtain ⟨a,b,c,d,u⟩ := r e
    obtain ⟨i,j,k,l,v⟩ := s e
    refine ⟨a+i,b+j,c+k,d+l,?_⟩
    intro x
    simp only [u,v,Int.add_mul]
    omega
  | scale n _ r =>
    obtain ⟨a,b,c,d,u⟩ := r e
    refine ⟨n*a,n*b,n*c,n*d,?_⟩
    intro x
    simp only [u,Int.mul_add,Int.mul_assoc]
  | @gate d f i b g _ =>
    obtain ⟨k,hk⟩ := moZero g (by omega)
    rw [show f = fun _ => k from funext hk]
    exact moGateAffine i b k

/-!

**Exercise 60.4 · No loss of affine tests.** Prove the converse at level one. Every affine observable on the three-site cube has a construction at that level.

**Solution.** Use the coefficient representation to replace f by the expression in the four terms. Construct each true indicator at level one and multiply by its coefficient. Start with the constant at that level and add the other terms.
-/

theorem moLowAffine (f : MoFn MoSite) (h : MoAffine f) :
    MoLow 1 f := by
  obtain ⟨a,b,c,d,e⟩ := h
  rw [funext e]
  have u : MoLow 1 moX := moLiteral MoSite.A true
  have v : MoLow 1 moY := moLiteral MoSite.B true
  have w : MoLow 1 moZ := moLiteral MoSite.C true
  exact .add (.add (.add (.const _ a) (.scale b u)) (.scale c v))
    (.scale d w)

/-!
# 61. Negative weights that pass the test

The first level asks about squares of affine functions. It does not ask for the value of every indicator to be nonnegative. To exploit that distinction, give a small negative weight to each of the two constant assignments. Share a larger positive weight among the six assignments cutting two edges. An ordinary distribution must pay attention to the sign of each individual weight. A restricted family of tests might see only a few combinations of the weights.

**Figure 61 · All eight signed weights.** Group the worlds by the number of true bits. Within a group each displayed number is the weight of one world.

We will use weight three at each nonconstant assignment and minus one at each constant assignment. To make the calculation auditable, keep the two groups of evaluations in separate sums. Every function on this cube receives a specified reading, including indicator functions that do not appear in the first-level matrix.
-/

def moSix (f : MoFn MoSite) :=
  f (moBits true false false) + f (moBits false true false) +
  f (moBits false false true) + f (moBits false true true) +
  f (moBits true false true) + f (moBits true true false)

def moEnds (f : MoFn MoSite) :=
  f (moBits false false false) + f (moBits true true true)

def moSigned : MoLin MoSite where
  ev f := 3 * moSix f - moEnds f
  plus f g := by
    simp only [moSix,moEnds]
    omega
  times k f := by
    simp only [moSix,moEnds]
    grind

/-!

**Exercise 61.1 · Read the signed table.** Compute its mass and its reading of the triangle objective. Compare four times the objective with nine times the mass.

**Solution.** The positive part has mass eighteen and the two endpoints subtract two. The triangle value is two on the six positive entries and zero elsewhere. Thus the objective reading is thirty-six and the mass sixteen. Four times thirty-six and nine times sixteen are both one hundred forty-four.
-/

theorem moReadTable :
    moMass moSigned = 16 ∧ moSigned.ev moTri = 36 ∧
    4*moSigned.ev moTri = 9*moMass moSigned := by
  decide

def moCorner (x : MoWorld MoSite) : Int :=
  if x .A || x .B || x .C then 0 else 1

/-!

**Exercise 61.2 · Locate one negative entry.** Test the indicator that all three coordinates are false. Check its nonnegativity at every world and compute its reading under the signed table.

**Solution.** The indicator takes only zero and one. It picks out just the first endpoint in the signed table, so its reading is minus one. This is a direct reason not to treat the table as ordinary probability weights.
-/

theorem moNegativeEntry :
    (∀ x, 0 ≤ moCorner x) ∧ moSigned.ev moCorner = -1 := by
  constructor
  · intro x
    unfold moCorner
    split <;> decide
  · decide

/-!
## An exact factorization of the energy

For an affine root with coefficients a,b,c,d, the constant part after centering the bits at one half has doubled value 2a+b+c+d. The signed energy also depends on differences among the last three coefficients. The next identity gives a degree-independent arithmetic check in the four coefficients. It does not sample coefficient choices.

**Lemma 61.3 · Four coefficient identity.** If f takes the values a+bX+cY+dZ, then the signed reading of its square is four times the square of 2a+b+c+d plus twice the sum of the squares of b−c, c−d and d−b.

**Proof.** Evaluate the affine form on each of the eight worlds. The two endpoints contribute minus the squares of a and a+b+c+d. The other six terms select each single coefficient and each pair in addition to a, with multiplier three. Expand the squares and collect. The centered square supplies the constant and linear cross terms. The three squared differences complete the diagonal and mixed coefficients.
-/

theorem moEnergy (f : MoFn MoSite) (a b c d : Int)
    (h : ∀ x, f x = a + b*moX x + c*moY x + d*moZ x) :
    moSigned.ev (fun x => f x * f x) =
      4*(2*a+b+c+d)^2 + 2*((b-c)^2+(c-d)^2+(d-b)^2) := by
  simp [moSigned,moSix,moEnds,h,moX,moY,moZ,moLit,moGate,moBits]
  grind

/-!

**Theorem 61.4 · Positive on every affine square.** The signed functional passes level one positivity.

**Proof.** Take any level-one root. Its affine representation supplies the four coefficients from the preceding chapter. Substitute that representation into the energy identity. Each integer square is nonnegative. All four multipliers are positive, so the total is nonnegative.
-/

theorem moSignedPos : MoPos moSigned 1 := by
  intro f hf
  obtain ⟨a,b,c,d,h⟩ := moAffineLow hf (Nat.le_refl 1)
  rw [moEnergy f a b c d h]
  have u := Int.sq_nonneg (2*a+b+c+d)
  have v := Int.sq_nonneg (b-c)
  have w := Int.sq_nonneg (c-d)
  have z := Int.sq_nonneg (d-b)
  omega

/-!
# 62. Separating two levels

We now have both sides of the triangle computation. At level one an affine square bounds the cut value from above and the signed table reaches the bound. At level two the slack itself can be used as a root, and an ordinary cut reaches the resulting bound. There are several ways to state the separation. It pays to distinguish a failure of positivity, an obstruction to a certificate and an exact ratio of objective values.

**Proposition 62.1 · Failure at level two.** The signed functional does not pass the level-two square tests.

**Proof.** If it did, its triangle reading would be at most twice its mass. The table has reading thirty-six and mass sixteen. This would put thirty-six below or equal to thirty-two. The contradiction uses the particular level-two inequality, without searching all witnesses to failure.
-/

theorem moFails : ¬MoPos moSigned 2 := by
  intro h
  have e := moTwoBound moSigned MoSite.A MoSite.B MoSite.C h
  change moSigned.ev moTri ≤ 2 * moMass moSigned at e
  rw [moReadTable.1,moReadTable.2.1] at e
  omega

/-!
## Multipliers do not rescue a low level

Suppose a search for a level-one certificate at value two returns no answer. A tempting response is to increase the scale of the coefficient grid, hoping that a missed rational solution will become integral. The next theorem allows every positive integer multiplier of the target. The obstruction is a single linear reading which remains negative after any of those rescalings.

**Theorem 62.2 · A uniform obstruction.** For every positive integer k, there is no level-one weighted certificate of k times the upper slack at two for the triangle.

**Proof.** Apply the soundness theorem using the signed functional, which is positive at level one. The unscaled slack has reading two times sixteen minus thirty-six, equal to minus four. Homogeneity makes the proposed reading minus four times k. This contradicts nonnegativity for every strictly positive k.
-/

theorem moNoScale (k : Int) (hk : 0 < k) :
    ¬MoSOS 1 (fun x => k * moSlack 2 moTri x) := by
  intro s
  have e := moSound 1 moSigned moSignedPos _ s
  rw [moSigned.times] at e
  unfold moSlack at e
  rw [moSigned.plus,moConst,moSigned.times,
    moReadTable.1,moReadTable.2.1] at e
  omega

/-!

**Exercise 62.3 · Compare to every rival.** Prove that for any level-one positive functional L, its triangle reading times the signed mass is at most the signed reading times its mass. This is the cleared comparison with a maximizer when both masses are positive.

**Solution.** Use the nine-quarters upper bound on L and multiply by four. Substitute the signed mass sixteen and signed reading thirty-six. The resulting integer inequality is exactly the desired comparison.
-/

theorem moChampion (L : MoLin MoSite) (h : MoPos L 1) :
    moMass moSigned * L.ev moTri ≤ moSigned.ev moTri * moMass L := by
  have e := moNineBound L MoSite.A MoSite.B MoSite.C h
  change 4 * L.ev moTri ≤ 9 * moMass L at e
  rw [moReadTable.1,moReadTable.2.1]
  omega

/-!

**Exercise 62.4 · Compare the two witnesses.** On the world with only the first bit true, show that eight times the signed reading equals nine times the signed mass times the world value. Also show that the world value times that mass is strictly smaller than the signed reading.

**Solution.** The world value is two. Eight times thirty-six is two hundred eighty-eight, as is nine times sixteen times two. Twice sixteen is strictly less than thirty-six. This gives the ratio nine eighths in the original objective units.
-/

theorem moRatio :
    let x := moBits true false false
    8 * moSigned.ev moTri = 9 * moMass moSigned * moTri x ∧
    moMass moSigned * moTri x < moSigned.ev moTri := by
  decide

/-!
# 63. A slice through the moment cone

Why put exactly three units at each nonconstant assignment? A useful research exercise is to replace the two groups of weights by parameters. Let each nonconstant assignment receive u, and let each constant assignment receive minus v. Consider the quadrant u and v nonnegative. We ask for the precise region in this quadrant that passes the level-one tests. After finding it, we will intersect it with the level-two tests.

**Figure 63 · The two parameter tests.** In the nonnegative quadrant the first level allows points at or below the rising line. The second requires the horizontal axis.

The functional below acts on the same eight-world space. The coordinates u and v are individual weights, not total masses. The signs of the parameters will be imposed only where needed. In particular the algebraic identity giving the mass is valid even at negative parameter values.
-/

def moFamily (u v : Int) : MoLin MoSite where
  ev f := u * moSix f - v * moEnds f
  plus f g := by
    simp only [moSix,moEnds]
    grind
  times k f := by
    simp only [moSix,moEnds]
    grind

/-!

**Exercise 63.1 · Mass and objective in two parameters.** Compute the mass as 6u−2v and the triangle reading as 12u.

**Solution.** There are six positive-sign terms and two negative-sign terms in the formula for the mass. The cut observable is two in each of the six terms multiplied by u and zero in the two terms multiplied by minus v. Evaluate the finite table and collect the coefficients.
-/

theorem moFamilyValues (u v : Int) :
    moMass (moFamily u v) = 6*u-2*v ∧
    (moFamily u v).ev moTri = 12*u := by
  change u*6-v*2 = _ ∧ u*12-v*0 = _
  omega

/-!

**Lemma 63.2 · Boundary decomposition.** For every observable f the reading in this family is v times the signed reading from Chapter 61 plus u−3v times the sum over the six nonconstant worlds.

**Proof.** Expand the signed reading as three times the six-term sum minus the two endpoint contributions. After multiplication by v its coefficient of the six-term sum is 3v. Adding u−3v times that sum leaves coefficient u. The endpoint coefficient is already minus v.
-/

theorem moDecompose (u v : Int) (f : MoFn MoSite) :
    (moFamily u v).ev f =
      v*moSigned.ev f + (u-3*v)*moSix f := by
  simp only [moFamily,moSigned]
  grind

/-!
## Use a necessary inequality as a sufficient one

For this two-parameter slice the inequality supplied by the cut objective turns out to be enough. The proof is informative even if one has already diagonalized the small matrix. It supplies a decomposition into positive functionals at a specified level and isolates exactly which example is needed at the boundary.

**Theorem 63.3 · Exact first-level boundary.** For every integer u and nonnegative integer v the functional passes level one if and only if 3v is at most u.

**Proof.** Substitute the two readings into the nine-quarters inequality. Rearrangement forces 3v at most u. Conversely, under this inequality both coefficients in the boundary decomposition are nonnegative. The signed functional is positive at level one by its affine energy identity. The six-term sum is nonnegative on every square because each summand is a square. Thus the combination passes every required test.
-/

theorem moBoundary (u v : Int) (hv : 0 ≤ v) :
    MoPos (moFamily u v) 1 ↔ 3*v ≤ u := by
  constructor
  · intro h
    have e := moNineBound (moFamily u v) MoSite.A MoSite.B
      MoSite.C h
    change 4*(moFamily u v).ev moTri ≤ _ at e
    rw [(moFamilyValues u v).1,(moFamilyValues u v).2] at e
    omega
  · intro h f hf
    rw [moDecompose]
    have n (x : MoWorld MoSite) : 0 ≤ f x*f x := by
      have a := Int.sq_nonneg (f x)
      rw [show f x ^ 2 = f x*f x by grind] at a
      exact a
    apply Int.add_nonneg (Int.mul_nonneg hv (moSignedPos f hf))
    apply Int.mul_nonneg (by omega : 0 ≤ u-3*v)
    unfold moSix
    repeat apply Int.add_nonneg
    all_goals repeat apply Int.add_nonneg
    all_goals exact n _

/-!

**Exercise 63.4 · The next slice.** For nonnegative u and v prove that level-two positivity holds exactly when v is zero.

**Solution.** Substitute the same readings into the stronger upper bound of Chapter 59. It forces v at most zero. With v nonnegative, this means v vanishes. Conversely when v vanishes, only a nonnegative multiple of the six point evaluations remains. Its value on every square is nonnegative.
-/

theorem moBoundaryTwo (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    MoPos (moFamily u v) 2 ↔ v = 0 := by
  constructor
  · intro h
    have e := moTwoBound (moFamily u v) MoSite.A MoSite.B
      MoSite.C h
    change (moFamily u v).ev moTri ≤ _ at e
    rw [(moFamilyValues u v).1,(moFamilyValues u v).2] at e
    omega
  · intro h f _
    simp only [moFamily,h,Int.zero_mul,Int.sub_zero]
    apply Int.mul_nonneg hu
    have n (x : MoWorld MoSite) : 0 ≤ f x*f x := by
      have a := Int.sq_nonneg (f x)
      rw [show f x ^ 2 = f x*f x by grind] at a
      exact a
    unfold moSix
    repeat apply Int.add_nonneg
    all_goals repeat apply Int.add_nonneg
    all_goals exact n _

/-!
# 64. Reusing a witness across triangles

The failure of the first level is a local statement so far. Can the same failure persist in a problem with overlapping triples? A sum of local upper bounds is easy to obtain. The more interesting question is whether all the local extremizers can be realized by one functional. Suppose each vertex has a color A, B or C, with the three colors represented in each triple. One candidate is to give every vertex of one color the same bit.

More generally, start with a map c from indices I to indices J. An assignment on J produces one on I by composition with c. A function f on the larger collection of bits can be read on the smaller collection using this substitution. The crucial issue is degree. We cannot assume that the composed functional is feasible for the hierarchy without testing the substituted roots.
-/

def moPull {I J : Type} (c : I → J) (f : MoFn I) : MoFn J :=
  fun y => f (fun i => y (c i))

def moProject {I J : Type} (c : I → J) (L : MoLin J) :
    MoLin I where
  ev f := L.ev (moPull c f)
  plus f g := L.plus (moPull c f) (moPull c g)
  times k f := L.times k (moPull c f)

/-!

**Lemma 64.1 · Identifying variables.** Substitution by any index map sends a level-d construction to another level-d construction, even if multiple indices acquire the same image.

**Proof.** Induct over the rules. Constants are unchanged. Addition and scaling commute with evaluation after substitution. At a gate on i use the corresponding gate on c i. The branch decision is identical on the composed input.
-/

theorem moPullLow {I J : Type} (c : I → J) {d : Nat}
    {f : MoFn I} (h : MoLow d f) : MoLow d (moPull c f) := by
  induction h with
  | const d k => exact .const d k
  | add _ _ u v => exact .add u v
  | scale k _ u => exact .scale k u
  | gate i b _ u => exact .gate (c i) b u

/-!

**Theorem 64.2 · A common functional.** For every index map, projection preserves mass and transfers positivity at the same level from the original functional to the projected one.

**Proof.** The constant one remains one under substitution. For a proposed root, use the preceding construction at the same degree. Substitution before squaring gives the same function as substitution after squaring. Apply the known positivity on the substituted root.
-/

theorem moProjectPos {I J : Type} (c : I → J) (L : MoLin J)
    (d : Nat) (h : MoPos L d) :
    moMass (moProject c L) = moMass L ∧
    MoPos (moProject c L) d := by
  refine ⟨rfl,?_⟩
  intro f hf
  exact h (moPull c f) (moPullLow c hf)

/-!
## Ordered records, unordered cuts

Store a triangle as a record of its three vertices. Each listed triangle adds the number of its own cut edges. If an edge occurs twice it contributes twice. In a graph with shared edges this convention corresponds to edge weights given by multiplicities. We require records to be ordered by their colors to keep the certificate easy to inspect.
-/

structure MoTriple (I : Type) where
  i : I
  j : I
  k : I

def MoColors {I : Type} (c : I → MoSite) (r : MoTriple I) :=
  c r.i = .A ∧ c r.j = .B ∧ c r.k = .C

def moMany {I : Type} : List (MoTriple I) → MoFn I
  | [] => fun _ => 0
  | r::rs => fun x => moCut r.i r.j r.k x + moMany rs x

/-!

**Exercise 64.3 · A colored triangle.** Given the stated color order on one triple, show that its substituted cut observable equals the original three-site objective.

**Solution.** In each of the three edge tests replace the endpoint colors using the three given equalities. Their sum becomes exactly the cut on A, B and C. This calculation needs no assumption on other vertices.
-/

theorem moColored {I : Type} (c : I → MoSite) (r : MoTriple I)
    (h : MoColors c r) :
    moPull c (moCut r.i r.j r.k) = moTri := by
  funext y
  simp only [moPull,moCut,moDis,h.1,h.2.1,h.2.2,moTri]

/-!

**Exercise 64.4 · An entire list.** Suppose every triple is ordered by the same coloring. Show that substituting in the total gives the number of records times the three-site objective.

**Solution.** The empty list gives zero. For a first record, split the substituted sum between that record and the rest. Use the single-triangle equality for the first summand and the induction equality for the tail. Increasing the list length by one adds exactly one copy of the common objective.
-/

theorem moManyPull {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    moPull c (moMany rs) =
      fun y => Int.ofNat rs.length * moTri y := by
  induction rs with
  | nil => funext y; simp [moPull,moMany]
  | cons r rs ih =>
    simp only [List.mem_cons] at h
    have e := moColored c r (h r (.inl rfl))
    have v := ih (fun t ht => h t (.inr ht))
    funext y
    change moPull c (moCut r.i r.j r.k) y + moPull c (moMany rs) y =
      (Int.ofNat rs.length + 1)*moTri y
    rw [e,v,Int.add_mul,Int.one_mul,Int.add_comm]

/-!
# 65. A scalable separation

Fix a list of m triangle records on a shared vertex set. The objective counts cut edges with their record multiplicity. We now calculate both levels on every instance supplied with a common coloring certificate. The upper bounds use no coloring at all. For attainment the coloring coordinates every occurrence of a vertex, even when that vertex participates in many records.

**Figure 65 · A shared edge.** Both triangles use colors A, B and C. The edge joining A and B is charged once in each record.

## The two bounds

Write W for the mass of the functional under consideration. We keep products with W explicit. This convention separates a statement that makes sense for zero mass from its interpretation as a bound after normalization. In the first level, multiply the reported objective by four. The factor disappears when the bound is strengthened at level two.

**Theorem 65.1 · Upper ledger at level one.** For every list and every level-one positive functional, four times the total reading is at most m times nine times the mass.

**Proof.** For the empty list use the zero constant. At a head triangle split the reading by linearity. Pay four times the new term from the bound of nine times the mass and the remaining terms by induction. Incrementing the length pays for exactly one new triangle.
-/

theorem moManyOne {I : Type} (rs : List (MoTriple I))
    (L : MoLin I) (h : MoPos L 1) :
    4 * L.ev (moMany rs) ≤ Int.ofNat rs.length * (9 * moMass L) := by
  induction rs with
  | nil => simp [moMany,moConst]
  | cons r rs ih =>
    have e := moNineBound L r.i r.j r.k h
    change 4 * L.ev (fun x => moCut r.i r.j r.k x +
      moMany rs x) ≤ (Int.ofNat rs.length + 1) * (9 * moMass L)
    rw [L.plus,Int.add_mul,Int.one_mul]
    omega

/-!

**Theorem 65.2 · Upper ledger at level two.** At the second level the total reading is at most m times twice the mass for every record list.

**Proof.** Use the same induction with the stronger local inequality. Each added contribution is now bounded by twice the mass. The proof works even if the local inequalities cannot all be equalities at one world.
-/

theorem moManyTwo {I : Type} (rs : List (MoTriple I))
    (L : MoLin I) (h : MoPos L 2) :
    L.ev (moMany rs) ≤ Int.ofNat rs.length * (2 * moMass L) := by
  induction rs with
  | nil => simp [moMany,moConst]
  | cons r rs ih =>
    have e := moTwoBound L r.i r.j r.k h
    change L.ev (fun x => moCut r.i r.j r.k x +
      moMany rs x) ≤ (Int.ofNat rs.length + 1) * (2 * moMass L)
    rw [L.plus,Int.add_mul,Int.one_mul]
    omega

/-!
## Construct both extremizers

We can exhibit the first functional by composing the signed table with the coloring. For the second, choose one of the ordinary cuts on the three colors. The two constructions have the same substitution map but very different weights on the eight assignments. This comparison separates the role of consistency across records from the role of positivity of each weight.

**Exercise 65.3 · A signed extremizer on the whole graph.** Given a common coloring in record order, exhibit a level-one positive functional with mass sixteen and total reading 36m.

**Solution.** Project the signed functional along the coloring. It retains its mass and positivity. The combined observable becomes m copies of the single triangle. Pull the integer multiplier through the linear reading and use the computed value thirty-six.
-/

theorem moManySigned {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    ∃ L : MoLin I, MoPos L 1 ∧ moMass L = 16 ∧
      L.ev (moMany rs) = Int.ofNat rs.length * 36 := by
  obtain ⟨e,p⟩ := moProjectPos c moSigned 1 moSignedPos
  refine ⟨moProject c moSigned,p,e.trans moReadTable.1,?_⟩
  change moSigned.ev (moPull c (moMany rs)) = _
  rw [moManyPull c rs h,moSigned.times,moReadTable.2.1]

/-!

**Exercise 65.4 · A maximizing discrete cut.** Under the same coloring assumption, exhibit a world with total value 2m whose point functional has unit mass and passes level two. Show that every other world has value at most this one.

**Solution.** Assign only color A the true bit. The substituted objective is m times the value two. The point functional has the required mass and positivity at every level. To compare another world, apply the level-two upper ledger to its point functional and substitute its unit mass.
-/

theorem moManyCut {I : Type} (c : I → MoSite)
    (rs : List (MoTriple I)) (h : ∀ r ∈ rs, MoColors c r) :
    ∃ x : MoWorld I, moMany rs x = Int.ofNat rs.length * 2 ∧
      moMass (moPoint x) = 1 ∧ MoPos (moPoint x) 2 ∧
      ∀ y, moMany rs y ≤ moMany rs x := by
  let x : MoWorld I := fun i => moBits true false false (c i)
  have a : moMany rs x = Int.ofNat rs.length * 2 :=
    congrFun (moManyPull c rs h) (moBits true false false)
  refine ⟨x,a,rfl,(moPointPos x 2).2,?_⟩
  intro y
  rw [a]
  exact moManyTwo rs (moPoint y) (moPointPos y 2).2

/-!
# 66. Research seminar, reading guide and index

Bring a candidate certificate to the seminar along with a statement of the domain. A matrix without its coordinate list is incomplete. A polynomial without its variable order, coefficient field and constraints is incomplete. A moment table without a description of the squares it has passed is incomplete. The first task is to reconstruct the precise question to which the proposed numerical answer belongs.

## A laboratory with exact arithmetic

Run reproduce.py in the Experiment directory using Python 3.10 or later. It uses only the standard library, including fractions for rational quantities. The file results.json records the output. Every test has a corresponding mathematical argument in the cited chapters. The purpose of the experiment is to make intermediate values easy to change and inspect. The code printed in the chapters is the formal development.

**Elimination.** The first experiment takes the repeated block construction of Chapter 15 and follows the smallest possible outgoing entries at unit pivot. Increase the scale and record the bit lengths along the chain. Compare the cost of writing down the sequence with that of testing one more local determinant. In a relaxation with many auxiliary variables these two costs can have very different significance.

**A family of Gram matrices.** For Chapter 38 the experiment samples rational t inside and outside the interval and evaluates the candidate form at the monomial vector. It also tries the two directions supported on the outside coordinates. Watch which of the two tests changes sign as t moves beyond an endpoint. For Chapter 40 inspect both the cleared identity and the value at the origin. Record which line of the experiment would fail to detect a change in the polynomial confined to the exceptional point if only the product identity were checked.

**An indefinite table.** The last two experiments use all eight Boolean worlds. One evaluates the energy from Chapter 61 in two ways on a finite grid of affine coefficients. It also applies the signed functional to the square of the improved slack. The other counts the cut values on a list of overlapping triples and compares them with the projection of the eight weights by a common coloring. Try changing the orientation of individual records. Decide separately whether the cut expression changed and whether the supplied certificate still has its required syntactic form.

## Semidefinite geometry and failure of regularity

For Chapters 1–15, start with the [study of bad semidefinite systems by Pataki](https://arxiv.org/abs/1112.1436). In the two-coordinate example a projection forgets one diagonal entry. Which direction in the unreduced problem becomes unbounded as the visible data move toward a missing point? Compare the repeated block construction with the role of a sequence of exposing equations.

Read [Pataki and Touzov on weak infeasibility and projections](https://arxiv.org/abs/2110.11437) alongside Chapters 13–15. In a real feasibility problem it matters which topology defines distance to a cone. In our integer presentation the precision parameter is explicit. Write down the normalization used for every coordinate before comparing these formulations.

For Chapters 16–25, compare [Liu and Pataki on exact duality by reformulation](https://arxiv.org/abs/1406.7274) with [Pataki on positive duality gaps](https://arxiv.org/abs/1812.11796). A sequence of improving upper prices, an optimum attained at a positive gap, and infeasibility have different witnesses. For each example in the book try to identify an equality whose implication from positivity can be checked independently of the objective.

## Graphs and certificates

For Chapters 26–30, consult [Goemans and Williamson on approximation algorithms for cuts](https://www-math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf). Compare the denominator in a ratio against a relaxation with the denominator in a ratio against an optimal discrete solution. The eight-ninths threshold of Chapter 30 is a statement for its particular triangle instance and matrix score. The general graph problem asks for an algorithm and a quantified guarantee on a much larger class.

Chapters 58–65 return to that example using a different interface. Start with the eight-point signed table and extract the readings of pairwise spin products. Use the overall normalization when comparing with the fixed diagonal in Chapter 30. Then identify the quantity tested at level two that was invisible in the first-level proof. The level-one and level-two upper arguments operate on the same cut function.

## Polynomials and their representations

For Chapters 31–37 read [Parrilo on semidefinite relaxations for semialgebraic problems](https://web.mit.edu/~a_a_a/Public/Publications/refs_for_seb_blog/Parrilo_MathProg.pdf). In a proposed Gram identity the map from matrix entries to coefficients need not be injective. In Chapter 38, find a direction in the space of symmetric matrices along which every coefficient stays fixed. Compare the geometry with the [Gram spectrahedra studied by Chua, Plaumann, Sinn and Vinzant](https://arxiv.org/abs/1608.00234).

For Chapters 39–45 compare the two ways of representing witnesses. A Gram matrix requires checking an identity and positivity. An explicit list of squares still requires checking which polynomial was represented. [Magron and Safey El Din on exact polynomial certificates](https://arxiv.org/abs/1805.02201) provide a useful point of comparison for the passage from a numerical computation to rational data. For the Motzkin example, distinguish a failed search on four specified monomials from an obstruction for all possible monomial lists.

## Moment methods

For Chapters 46–55 consult [Barak and Steurer’s notes on proofs, beliefs and algorithms](https://www.sumofsquares.org/public/). Identify the convention for the degree of a pseudoexpectation before comparing level numbers. The roots of our tests have level at most d. Their squares may use twice that budget. Our functionals are integer-valued linear extensions to all observables with only selected positivity requirements.

Read [Blekherman, Gouveia and Pfeiffer on sums of squares on the hypercube](https://arxiv.org/abs/1402.4199) with the proof of local completeness. Compare the cost of a certificate based on inspecting every bit of the support with degree bounds that exploit the function space. In particular, specify the permitted denominators before trying to use a lower bound from one proof language in another.

For Chapters 56–57 and 64–65 see [Weisser, Lasserre and Toh on sparse bounded-degree relaxations](https://arxiv.org/abs/1607.01151). A list of small local constraints suggests sparsity. It does not by itself give global compatibility of local optimizers. Compare the information provided by a common coloring in this book with intersection hypotheses in sparse polynomial optimization.

## Two current directions

The preprint by [Ðurašinović and Lasserre on hidden convexity](https://arxiv.org/abs/2603.00284) studies finite convergence of the moment and SOS hierarchy under analytic structure. Our sufficient level in Chapter 55 comes from enumerating a support. Prepare a comparison in which the number of coordinates, polynomial degree and hypothesis on the feasible region appear separately. Which quantity pays for exactness in each argument?

The preprint by [Kang on degeneracy of exact Boolean moment relaxations](https://arxiv.org/abs/2610.20270) asks how first-order methods behave once a relaxation is exact. Mathematical exactness of an optimum and numerical regularity of a formulation are separate questions. As a seminar project, track the ranks of the feasible Gram matrices along the interval in Chapter 38. Compare the endpoints with the middle before selecting a factorization for computation.

The works in this guide are external reading. Their full results and the exploratory questions here are outside the numbered statements of the formal development. The proof index identifies the particular assertions proved in the book.

## Subject index by chapter

**A–C.** Affine observables, 58 and 60–61. Assignment extraction, 53. Attainment, 20, 23–25, 42–45 and 65. Bilinear form, 1–6. Boolean gates, 46–47 and 50–51. Box, 45. Certificates, 1, 17–21, 35–37 and 54–55. Chain of completions, 15. Circle, 44. Coefficient matching, 34 and 37–39. Coloring, 64–65. Complementarity, 12 and 19–20. Conditioning, 50–52. Congruence, 4. Cut, 26–30 and 58–65.

**D–H.** Degree, 46–47, 54 and 60. Diagonal, 5–6 and 26. Duality gap, 19 and 23–25. Edge multiplicity, 26 and 64. Elimination, 7–9 and 13. Equality multipliers, 18, 25 and 41–44. Exposed face, 10 and 22. Gram factor, 3, 9, 17 and 36. Gram interval, 38. Hierarchy, 48–49 and 52–55.

**I–P.** Infeasibility, 14, 21 and 42. Interval, 38 and 43. Kernel, 5, 10 and 12. Local support, 51–57. Mass, 48 and 50. Matrix test, 49. Moment functional, 48–53. Monomial support, 31–34 and 39. Motzkin polynomial, 39–40. Multiplier, 18 and 40–44. Observation map, 4 and 13. Parity, 29 and 58. Pivot, 5–9. Projection, 13–15 and 64.

**Q–Z.** Quadratic form, 1, 6, 17 and 38. Recession, 21. Reformulation, 25. Scaling, 4, 9, 14–15, 19, 30 and 62. Schur complement, 7–8. Signed weight, 61–63. Slack, 17–20, 42 and 55–59. Sparse decomposition, 56–57. Spin, 26, 29 and 47. Substitution, 51–53 and 64. Trace, 11–12 and 16. Triangle, 30 and 58–65. Weak duality, 19. Witness, 20, 42, 53 and 65. Zero pivot, 5–7.
-/

end C32
