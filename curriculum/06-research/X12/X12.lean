import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace X12

/-!
# Quantum Topology

Two diagrams of a knot can disagree about every crossing you see on the page. A proposed measurement must survive the changes of diagram before we can ask what it tells us about the knot. We will begin with that test and end by lifting a polynomial to a graded homology theory.

## How to test a quantum invariant

The positive trefoil is the closure of a two-strand braid with three positive crossings. It has a polynomial with three nonzero terms. At the end of the book we will obtain that same polynomial from a complex of free abelian groups. One small matrix in this complex has determinant of absolute value two. The resulting torsion in cohomology contributes nothing to the ordinary polynomial. Recovering the polynomial is therefore a test of the calculation, and the calculation has more to tell us.

Three operations will guide the discussion. Cut a diagram into pieces. Assign an algebraic object to each cut and a map to each piece. Then glue and ask which choices have disappeared. A trace can forget information needed to close a tangle a second way. A framing can change a number even though the core curve is fixed. A choice of surface parameterization can survive as a scalar in a projective representation. These are useful failures because we can calculate them.

## Preparation and reading paths

This is X12 in the research curriculum. X7, Topological Field Theory, gives the language of cobordisms and gluing. A12, Geometric Representation Theory, supplies the viewpoint of representations recovered from geometric operations, together with complexes and gradings. G21, Gauge Theory, motivates the passage from connections and holonomy to topological quantities. We will use elementary algebraic topology, tensor products, group actions and homological algebra. The first calculations require only linear algebra and Laurent polynomials.

**A knot course.** Work through Chapters 1–20. Draw each smoothing on a fresh copy of the diagram. Use the Hopf link to test orientation and the trefoil to test mirroring. Then go to Chapters 61–74 for the passage from a state sum to homology and the smooth slice genus.

**A quantum group course.** Read Chapters 5–13 and 17–40. Track the two-strand generator from a tangle expansion to a matrix and then to eigenvalues on simple channels. The projector recursion will signal a problem at roots of unity. The last three chapters of this part explain the quotient and the conventions for positive dimensions.

**A manifold course.** Begin at Chapter 41 with surgery, returning to the ribbon calculus as needed. Follow the signature term through the two blow-ups and check the normalized value on the three-sphere. Chapters 52–60 pass to surfaces, cutting rules and finite gauge theories. The final reading guide gives sources for the general existence and invariance results.

## A convention ledger

In the diagram calculus the extra circle has value δ = −A²−A⁻². The bracket of a single unknot is one in the normalized link polynomial. Closing an endomorphism in the planar category counts every resulting circle, including the first. The writhe correction removes the ambient twist from the ordinary Jones invariant. Color and surgery calculations generally retain a framing.

The letter q in quantum integers stands for A². The Jones variable is t = A⁻⁴. In the homological part the grading variable v specializes to −A⁻², so v squared is t. This sign makes the extra circle exactly v plus its inverse. The dimension of the two-state graded circle is then compatible with the bracket, and the first circle that was normalized away must be restored.

## What the proof blocks check

Each numbered result pairs an English solution or proof with a Lean statement. Some statements are algebraic identities for general parameters. Others verify small models or consequences of given inputs. For example a calculation in a two-strand algebra can check a braid relation once the diagram calculus is justified. It does not imply the classification of all links by diagram moves. The text distinguishes such topological inputs, categorical constructions and invariance theorems from the particular computations that the code verifies.

When working by hand read the statement first. Try a simple input such as a single curl, a one by one linking matrix or a two-term complex. Compare the result with the declaration, including its hypotheses on signs, integral parameters and order of multiplication. A discrepancy at this stage often locates a normalization error before it propagates to a complicated example.
-/

/-!
# 1. What does a crossing remember?

Take two disjoint rubber rings. A photograph from a poor angle can make them look linked. At a crossing in the photograph, determine which piece of rubber was nearer the camera. Now try to put the two rings on opposite sides of a plane without cutting them or moving one through the other. Which features of the marked photograph can obstruct this operation?

**Figure 1 · Over and under.** At the left crossing the upper left strand passes over. The right drawing exchanges the overpass and underpass. Both strands run down the page.

A link in three-dimensional space is a finite disjoint union of embedded circles. A knot has one component. We work with smooth links, or with polygonal links after rounding the corners. Two links represent the same type when an ambient isotopy takes one to the other. This is a continuous family of homeomorphisms of the whole space beginning at the identity, with the usual smooth version available for smooth links. We may add the point at infinity and work in the three-sphere. If orientations have been chosen for the components, we require that the final map preserve them.

## The local convention

Use a regular projection to an oriented plane. Its only multiple points are finitely many transverse double points of the projected curve, with neither a tangency nor a triple point. At each double point mark the overpassing strand by leaving it continuous and interrupting the other strand in the drawing. The interruption is a drawing convention. Both strands of the link are unbroken. When changing which strand passes over, we call the operation a crossing change.

Draw horizontal coordinates increasing to the right and vertical coordinates increasing upwards. At an oriented crossing take first the projected tangent of the underpass, then that of the overpass. The crossing is positive if their determinant is positive and negative if their determinant is negative. Thus a braid drawn down the page with the strand from the upper left going over the strand from the upper right has a positive crossing. Rotating the drawing preserves the sign. Reversing the orientation of one branch reverses the sign, as does exchanging over and under. Reversing both orientations preserves it.

The code checks the determinant identities for integer vectors. This is enough to test sign conventions on polygonal drawings with rational vertices after clearing positive denominators. A regular crossing requires a nonzero determinant.
-/

abbrev KnVector := Int × Int

def knDet (u v : KnVector) := u.1*v.2-u.2*v.1
def knReverse (u : KnVector) : KnVector := (-u.1,-u.2)
def knTurn (u : KnVector) : KnVector := (-u.2,u.1)

/-!

**Example 1.1 · Calibrate the positive crossing.** In the descending braid just described use tangent (−1,−1) for the underpass and (1,−1) for the overpass. Compute the two possible determinants obtained by exchanging the height information.

**Proof.** In the prescribed order the first product is one and the subtracted product is minus one. The result is two. Reversing the order gives minus two.
-/

theorem knCalibration :
    knDet (-1,-1) (1,-1) = 2 ∧
      knDet (1,-1) (-1,-1) = -2 := by
  decide

/-!

**Lemma 1.2 · Changing one datum.** Interchanging the ordered pair of tangents or reversing just one tangent negates the determinant.

**Proof.** Interchange exchanges the two products up to commutativity. Reversal introduces a minus sign into each product. In each case their difference is negated.
-/

theorem knOneChange (u v : KnVector) :
    knDet v u = -knDet u v ∧
    knDet (knReverse u) v = -knDet u v ∧
    knDet u (knReverse v) = -knDet u v := by
  simp only [knDet, knReverse, Int.neg_mul, Int.mul_neg]
  rw [Int.mul_comm v.1 u.2, Int.mul_comm v.2 u.1]
  omega

/-!

**Exercise 1.3 · Turn the page.** Check a counterclockwise quarter turn and simultaneous reversal of both arrows. Which operation can come from changing the orientation of a single knot?

**Solution.** The quarter turn interchanges the coordinate roles and negates one coordinate, giving two compensating signs in the determinant. Simultaneous reversal multiplies both factors in every product by minus one. Reversing a knot reverses both local arrows at each of its self-crossings. A turn of the page changes the coordinate directions instead.
-/

theorem knTwoChanges (u v : KnVector) :
    knDet (knTurn u) (knTurn v) = knDet u v ∧
    knDet (knReverse u) (knReverse v) = knDet u v := by
  constructor
  · simp only [knTurn, knDet, Int.neg_mul, Int.mul_neg]
    omega
  · simp only [knReverse, knDet, Int.neg_mul, Int.mul_neg,
      Int.neg_neg]

/-!
## Lifting the marked drawing

Choose disjoint small disks about the crossings. In each disk lift the overpassing arc slightly and lower the other one, returning both to the plane near the edge of the disk. Outside the disks keep all arcs in the plane. This realizes the marked diagram as a link. For a fixed regular parametrized projection, any two height assignments realizing the same overpasses can be joined by linear interpolation of heights. At each double point the designated height difference stays strictly positive, so there are no collisions. The isotopy extension theorem for compact smooth submanifolds promotes this isotopy of the embedded circles to an ambient isotopy.

**Exercise 1.4 · Why interpolation works.** Model a rational interpolation by nonnegative integer weights a and b with positive sum. If the two height gaps are positive integers, show the weighted numerator is positive. What happens if one gap is reversed?

**Solution.** At least one weight is positive and both gaps are at least one. The weighted sum is therefore at least the sum of the weights. With equal weights and opposite unit gaps the interpolated numerator becomes zero, precisely the collision we must avoid.
-/

theorem knGap (a b u v : Nat) (h : 0 < a+b)
    (j : 0 < u) (k : 0 < v) :
    0 < a*u+b*v ∧ (1:Int)*1+1*(-1) = 0 := by
  have p := Nat.mul_le_mul_left a j
  have q := Nat.mul_le_mul_left b k
  rw [Nat.mul_one] at p q
  constructor
  · omega
  · decide

/-!
# 2. Which changes of diagram are harmless?

Place a small disk around a portion of a regular drawing. Leave everything outside it and near its boundary fixed. There are three local transformations to study, each available in either direction and in all orientations.

**Move I.** Insert or remove a small curl on one arc. This adds or deletes a single self-crossing. A loop about a second strand cannot be removed this way. The interior of the curl must be empty in the move disk.

**Move II.** Push one arc across a second in the projection, creating two crossings, or reverse this operation. For removal the same arc must pass over at both encounters. In particular a clasp with alternating overpasses is not a canceling pair.

**Move III.** Slide an arc past a crossing of two other arcs. There must be a consistent top, middle and bottom strand inside the disk. The order of the two encounters on each strand changes while the overpass for each pair stays the same.

Each move is realized by an isotopy in a small three-dimensional ball. For II keep one piece above the other during the slide. For III keep the three pieces at distinct heights where the projections interact. In I the extra dimension lets the little loop open out. At the instant of change the projection need not be regular.

## The theorem we use

The Reidemeister theorem states that two regular diagrams of ambient isotopic links are connected by planar isotopy and a finite sequence of these moves. The converse follows from the local realizations. We use the completeness direction as a topological input. The idea is to perturb an isotopy into general position and inspect the isolated times when its projection fails to be regular. A local projected cusp births a curl, an ordinary tangency births a pair, and passage through a triple point gives III. Turning that description into a proof requires justifying general position for the entire family, including control near its endpoints.

An invariant may now be constructed by first giving a rule on diagrams and then checking three local relations. To show that local relations survive arbitrary surroundings, one often cuts out the move disk, computes with free endpoints, and only then reconnects the rest of the link.

## Testing a whole sequence

Here is a general logical principle for such a check. Let D be a type of records and let a relation describe permitted forward changes, including any harmless redrawings. Define a trace to allow staying still, one forward change, reversal and concatenation. In the application the relation will encode diagram moves. The principle also applies when the records are algebraic expressions.
-/

inductive KnPath {D : Type} (step : D → D → Prop) : D → D → Prop
  | stay (x : D) : KnPath step x x
  | move {x y : D} : step x y → KnPath step x y
  | back {x y : D} : KnPath step x y → KnPath step y x
  | join {x y z : D} :
      KnPath step x y → KnPath step y z → KnPath step x z

/-!

**Theorem 2.1 · Local equality gives global equality.** If a function takes equal values on the endpoints of every forward change, it takes equal values on endpoints connected by a trace.

**Proof.** Induct on the construction of the trace. The constant trace needs reflexivity. A move uses the given equality. A reversed trace uses symmetry, and concatenation uses transitivity of the two available equalities.
-/

theorem knGlobal {D R : Type} {step : D → D → Prop}
    (f : D → R) (law : ∀ x y, step x y → f x = f y)
    {x y : D} (p : KnPath step x y) : f x = f y := by
  induction p with
  | stay => rfl
  | move e => exact law _ _ e
  | back _ h => exact h.symm
  | join _ _ h k => exact h.trans k

/-!

**Exercise 2.2 · The direction of an obstruction.** Under the same local hypothesis show that different readings imply that no trace connects the two records.

**Solution.** A proposed trace would give equality by the theorem. This contradicts the observed inequality. For diagrams the completeness direction of Reidemeister's theorem then excludes an ambient isotopy.
-/

theorem knObstruction {D R : Type} {step : D → D → Prop}
    (f : D → R) (law : ∀ x y, step x y → f x = f y)
    (x y : D) (e : f x ≠ f y) : ¬ KnPath step x y := by
  intro p
  exact e (knGlobal f law p)

/-!

**Exercise 2.3 · The logical converse fails.** Give two distinct Boolean records and a function satisfying every local equality for the empty move relation, with equal readings but no connecting trace.

**Solution.** Use the constant function with value zero. The identity function is another invariant for the empty relation and separates false from true. Apply the preceding obstruction with that second function. Equal readings from a single invariant do not supply a trace.
-/

theorem knWeakTest :
    let step := fun _ _ : Bool => False
    let f := fun _ : Bool => (0:Nat)
    (∀ x y, step x y → f x = f y) ∧ f false = f true ∧
      ¬ KnPath step false true := by
  intro step f
  refine ⟨fun _ _ _ => rfl,rfl,?_⟩
  exact knObstruction id (fun _ _ h => False.elim h) _ _
    (by decide)

/-!

**Lemma 2.4 · A common exterior.** Suppose applying a fixed context to two local records turns every permitted local step into a trace on larger records. Then any invariant on the larger records restricts to an invariant for local traces in that context.

**Proof.** Compose the reading with insertion into the context. Its value is unchanged by each local step since the larger records are connected by a trace. Apply the local-to-global principle again.
-/

theorem knContext {D E R : Type} {s : D → D → Prop}
    {t : E → E → Prop} (put : D → E) (f : E → R)
    (lift : ∀ x y, s x y → KnPath t (put x) (put y))
    (law : ∀ x y, t x y → f x = f y)
    {x y : D} (p : KnPath s x y) : f (put x) = f (put y) := by
  exact knGlobal (f ∘ put)
    (fun a b h => knGlobal f law (lift a b h)) p

/-!
# 3. Linking number and writhe

Choose an orientation of each component. At each crossing assign its sign by Chapter 1. The writhe w of the drawing is the sum of all signs. Good news and bad news arrive together. The writhe is unchanged by II and III, but a single curl changes it by one in absolute value.

For II, first orient the two arcs so that both pass down the page in a braid drawing of the move. The same strand passes over twice, once coming from each side. Hence the signs are opposite. Reversing either orientation negates both signs. In III each pair keeps its projected intersection sign and height ordering. One can follow the pair through the triple event with the third strand deleted, so no tangency occurs for that pair.

## Ignore the self-crossings

For two distinct components C and D add the signs of crossings between C and D only. Write this sum as 2 lk(C,D). It is unchanged by all three moves. In a type I move the crossing is a self-crossing. In a type II move either both signs are counted or neither is counted. A type III move preserves the contribution from each pair. These arguments also apply if the link has additional components.

Why divide by two? The two projected closed curves meet an even number of times. One proof starts at a regular point on D away from C and tracks the winding number of the projection of C about a moving point of D. At a transverse intersection the number changes by one in absolute value. The signs of those changes are the planar intersection signs, up to a single overall choice of convention. After the full trip the winding number returns to its starting value. The numbers of increases and decreases are equal. Hence the signed crossing count, which has the same parity as the unsigned count, is even.

There is a one-sided formula too. Separate the crossings according to whether C runs over or under D. When computing planar intersection signs in a fixed order of components, the crossings with C under have one sign convention and those with C over the opposite. Their signed planar sum is zero by the winding argument. The two sums of link crossing signs are therefore equal, each giving the linking number.
-/

def knSigned (p n : Nat) : Int := (p:Int)-(n:Int)

/-!

**Proposition 3.1 · Parity of a signed sum.** If the number p of positive signs and the number n of negative signs add to 2k, their signed sum is twice the integer k−n.

**Proof.** Replace p by 2k−n in signed arithmetic and subtract n. The sign of the result need not be positive. The integer cast prevents truncation.
-/

theorem knHalfCount (p n k : Nat) (h : p+n = 2*k) :
    knSigned p n = 2*((k:Int)-n) := by
  unfold knSigned
  omega

/-!

**Exercise 3.2 · Cancel a pair.** Show that adding one sign of each kind leaves the signed reading unchanged. Determine the change on replacing a single positive sign by a negative sign.

**Solution.** In the first operation the two extra units cancel. In the second the old count has one extra positive, while the new one has one extra negative. The signed count falls by two. At a mixed crossing this decreases linking number by one.
-/

theorem knChangeSign (p n : Nat) :
    knSigned (p+1) (n+1) = knSigned p n ∧
    knSigned p (n+1) = knSigned (p+1) n - 2 := by
  unfold knSigned
  omega

/-!

**Lemma 3.3 · A single overpassing count.** If the overpassing and underpassing signed totals a and b satisfy the planar cancellation a−b = 0, the total is twice either of them.

**Proof.** Cancellation says that the two totals agree. Substituting into their sum gives the claimed identities.
-/

theorem knOverCount (a b : Int) (h : a-b = 0) :
    a+b = 2*a ∧ a+b = 2*b := by
  omega

/-!
## The two-crossing clasp

Close the descending two-strand braid with two positive crossings by joining corresponding top and bottom positions outside the rectangle without crossings. The strands exchange places twice, so the closure has two components. Both crossings are between the two components, giving linking number one. Two circles separated by a plane can be put into disjoint projection disks by moving their compact halves far apart parallel to the plane. Such a link has zero linking number. Therefore the positive clasp, the positive Hopf link, cannot be so separated.

Write w(C) for the sum of self-crossing signs on C alone. For two components the total writhe is w(C)+w(D)+2 lk(C,D). Reversing C leaves its self-crossings unchanged and negates every mixed crossing. Reversing all orientations preserves the writhe. For a knot the number of self-crossings can be altered by curls, so a nonzero writhe does not by itself detect knotting.

**Exercise 3.4 · One reversal.** A two-component drawing has self-writhes a,b and linking number l. Compute the change in total writhe when only the first orientation is reversed. Specialize to the positive Hopf diagram.

**Solution.** The mixed term goes from twice l to minus twice l, so the difference is minus four times l. The Hopf diagram has zero self-writhes and l equal to one, taking total writhe two to minus two. This will later give a monomial change in its normalized polynomial.
-/

theorem knOneReversal (a b l : Int) :
    (a+b-2*l)-(a+b+2*l) = -4*l ∧
    (0: Int)+0-2*1 = -2 := by
  omega

/-!
# 4. A narrow ribbon carries an integer

Replace a smooth knot by a narrow oriented ribbon about it. A framing may be specified by a continuous nowhere-zero normal vector field along the knot, taken up to homotopy through such fields. A small displacement in that direction gives a parallel copy, called a push-off. Orient the copy by the original parametrization. The linking number of the knot with its push-off is the framing number. It is invariant under a deformation of the framed knot since sufficiently small parallel copies follow the deformation without meeting the original.

For a fixed oriented knot the oriented normal plane bundle is trivial. To see a trivialization, choose a unit normal at one point and extend it along an interval obtained by cutting the knot there. A continuous rotation along the interval can undo the mismatch at the two endpoints. With one such choice fixed, any other unit normal is described by an angle modulo a full turn, hence by a map of the circle to itself. Its integer winding classifies the possible relative homotopy classes. One extra full twist of a push-off changes the framing number by one with the corresponding sign. In a little straight tube this twist makes the parallel wind around the axis once, contributing two mixed crossings of the same sign. Thus the integer given by linking also distinguishes the classes.

## The blackboard framing

For a regular drawing take a small parallel in the plane of the drawing. Equivalently along a spatial realization take the unit vector in the projection plane perpendicular to the projected tangent, with a consistent side chosen along the component. It is also perpendicular to the spatial tangent. Near a crossing put both strands of the upper ribbon over both strands of the lower ribbon. Away from the crossings the offset may be taken so small that no new intersections with the original occur.

Near a self-crossing of sign e the original and the parallel meet in projection twice, once on each pairing of an original branch with the other parallel branch. Both crossings have sign e. The contribution to the framing number is therefore e. For a component of a link, crossings with other components play no role in its own push-off calculation. Its blackboard framing number is the self-writhe.

**Theorem 4.1 · Double every self-crossing.** If p,n are the positive and negative self-crossing counts, the mixed count from the push-off rule is twice the self-writhe.

**Proof.** Double both counts because each local neighborhood supplies two crossings of its sign. Subtracting the two new counts doubles their original difference.
-/

theorem knPushOff (p n : Nat) :
    knSigned (2*p) (2*n) = 2*knSigned p n := by
  unfold knSigned
  omega

/-!
## The bookkeeping of twists

Regular isotopy of diagrams permits planar isotopy and moves II and III. Under those moves the blackboard framing is carried along. A single type I insertion changes its number. We will distinguish checking regular isotopy from proving a classification statement for framed links. Even the turning of a plane immersion can impose extra restrictions if curls are completely forbidden. One convenient description of a framed link uses an ordinary drawing together with an integer correction for each component. The intended number is its blackboard number plus its correction. When a curl of sign e is inserted on a component, subtract e from that component's correction.
-/

structure KnRibbon where
  drawn : Int
  extra : Int
  deriving DecidableEq

def knFrame (p : KnRibbon) := p.drawn + p.extra

def knCurl (p : KnRibbon) (k : Int) : KnRibbon :=
  ⟨p.drawn+k,p.extra-k⟩

/-!

**Lemma 4.2 · Compensated curls.** Transferring any signed number of turns from the correction into the drawing preserves the intended framing number.

**Proof.** The first component increases by k and the second decreases by k. Their sum is unchanged. An uncompensated positive curl instead increases it by one.
-/

theorem knCompensate (p : KnRibbon) (k : Int) :
    knFrame (knCurl p k) = knFrame p := by
  unfold knFrame knCurl
  dsimp
  omega

/-!

**Exercise 4.3 · Return to zero correction.** For a pair of integers recording a diagram and its correction, find the unique integer transfer leaving no extra correction. Compute the new drawing number.

**Solution.** The second output is the old correction minus the transfer. It vanishes exactly when those two numbers agree. In that case the first output is the sum of the original entries, the intended framing number. The uniqueness here concerns the integer record. A curl may still be drawn in several positions.
-/

theorem knAbsorb (p : KnRibbon) (k : Int) :
    (knCurl p k).extra = 0 ↔ k = p.extra ∧
      (knCurl p k).drawn = knFrame p := by
  simp only [knCurl,knFrame]
  omega

/-!

**Exercise 4.4 · Compare two ribbon records.** Show that two records have the same intended number precisely when a transfer changes one into the other.

**Solution.** For the forward implication use the difference of the two drawing numbers as the transfer. Equality of totals then gives the required correction. For the reverse implication apply preservation. The underlying knot is held fixed throughout the geometric interpretation.
-/

theorem knRibbonOrbit (p q : KnRibbon) :
    knFrame p = knFrame q ↔ ∃ k, knCurl p k = q := by
  constructor
  · intro h
    refine ⟨q.drawn-p.drawn,?_⟩
    rcases p with ⟨a,b⟩
    rcases q with ⟨c,d⟩
    simp only [knFrame] at h
    simp only [knCurl, KnRibbon.mk.injEq]
    omega
  · rintro ⟨k,rfl⟩
    exact (knCompensate p k).symm

/-!
## Why retain the framing?

Several natural local formulas respond to a curl by multiplication by a scalar. If the scalar is invertible we can record the response in an extra twist, or divide it away using the writhe. The former choice retains information about a ribbon and the latter may give an invariant of ordinary links. To see exactly which scalar is involved we first need a language for calculating with pieces of a diagram.
-/

/-!
# 5. A diagram with ends

Cut a small rectangular window from the plane of a link diagram. The cut may leave a handful of arcs together with closed components. The outside drawing remembers how the endpoints were attached, but in a local calculation we often want an answer valid for every outside drawing. Fix the endpoints and postpone the attachment.

**Figure 5 · Two planar pairings.** Two strings crossing a rectangle from top to bottom can be composed by stacking. The other pairing joins the two upper ends and the two lower ends.

A tangle from m to n is drawn in a rectangle with m marked points at the top and n at the bottom. Its strands are embedded arcs and circles in a thickening, with the marked points as the entire boundary and vertical collars at the ends. We identify tangles by isotopies fixed at that boundary. For a framed version fix compatible ribbons in the collars. An oriented tangle also specifies the directions there. In the next few chapters the bracket will forget orientations and use drawings with the blackboard framing.

## Stack or put beside

If the outgoing row of X matches the incoming row of Y, stack X above Y and erase the common boundary. We write XY for the result in this top-to-bottom order. Different choices of heights for the boxes are related by isotopy. Thus stacking is associative up to the equivalence of tangles. The identity consists of straight vertical strands. Horizontal juxtaposition puts one box beside another and adds the endpoint counts. A vertical seam and a horizontal seam can be removed in either order, so these operations satisfy the interchange law.

The elementary pieces are a local turn creating two endpoints, a turn consuming two, a crossing and its reverse, and straight strands. To obtain such a description, perturb a diagram so all crossings and local height extrema occur at distinct levels, with nonhorizontal tangent at each crossing. Cut between the special levels. A strip without a special event contains monotonically descending arcs whose order cannot change, hence can be straightened. An extremum contributes a turn, and at a crossing the two branches must be adjacent because no third projected point lies between them there.

Each arc has two ends. Thus m+n is even, and the parity of the number of strands seen by a horizontal line is unchanged by passing an event. In particular a single free end cannot disappear in the interior.

**Lemma 5.1 · A boundary check.** Suppose m+n and n+p are both even. Show that the exposed boundary after stacking is also even.

**Proof.** Add the two even totals and remove twice the size of the glued row. The result is m+p. The natural number formulation asks for the corresponding half and uses nonnegativity of the exposed counts.
-/

theorem knBoundary (m n p : Nat) (h : ∃ a, m+n = 2*a)
    (k : ∃ b, n+p = 2*b) : ∃ c, m+p = 2*c := by
  obtain ⟨a,e⟩ := h
  obtain ⟨b,f⟩ := k
  exact ⟨a+b-n,by omega⟩

/-!
## Four endpoints

Take two points on each side of a horizontal seam, with two at the top of the box and two at the bottom. Label the corners NW, NE, SE, SW in clockwise order. An arc pairing with no crossings in the rectangle can be either the two vertical strands, denoted 1, or the top pair and the bottom pair, denoted e. Indeed if NW were connected to SE the other two marks would lie on opposite sides of that arc. They could not be joined without crossing it. In each of the other two cases the pairs can be drawn by disjoint arcs and are unique up to planar isotopy after removing closed circles.

Stacking e over e joins the two inner turns into an isolated circle. The remaining outside boundary is e again. To keep track of this before assigning a value to a circle, represent a diagram by its pairing and its count of additional circles.
-/

inductive KnShape where
  | vertical
  | paired
  deriving DecidableEq

abbrev KnBox := KnShape × Nat

def knStack (x y : KnBox) : KnBox :=
  match x.1, y.1 with
  | .vertical, _ => (y.1,x.2+y.2)
  | _, .vertical => (x.1,x.2+y.2)
  | .paired, .paired => (.paired,x.2+y.2+1)

/-!

**Proposition 5.2 · The two crossingless products.** Stacking a vertical box with no circles is an identity on either side. Stacking two plain paired boxes produces one circle and a paired box.

**Proof.** The straight strands prolong both endpoints of each touching arc and create no closed component. Two paired boxes contribute the middle circle just described. Check each of the two input shapes, allowing an arbitrary preexisting count.
-/

theorem knSmallStack (x : KnBox) :
    knStack (.vertical,0) x = x ∧
    knStack x (.vertical,0) = x ∧
    knStack (.paired,0) (.paired,0) = (.paired,1) := by
  obtain ⟨s,n⟩ := x
  cases s <;> simp [knStack]

/-!

**Exercise 5.3 · Associativity before evaluating circles.** Prove associativity for all three-box stacks in this model, including arbitrary initial counts of circles.

**Solution.** Ignore the old circles until the end, since they simply add. The output is vertical only when all three are vertical. If there are k paired shapes with k positive, each after the first contributes one circle when multiplied successively. Both associations give k−1 new circles. The eight cases below verify this directly.
-/

theorem knAssociative (x y z : KnBox) :
    knStack (knStack x y) z = knStack x (knStack y z) := by
  rcases x with ⟨s,a⟩
  rcases y with ⟨t,b⟩
  rcases z with ⟨u,c⟩
  cases s <;> cases t <;> cases u <;>
    simp [knStack, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-!
Join corresponding top and bottom endpoints by nested arcs outside the rectangle. This is the ordinary closure. The vertical pairing closes to two circles. The paired shape closes to one. Any additional circles survive.
-/

def knLoops (x : KnBox) :=
  x.2 + match x.1 with
    | .vertical => 2
    | .paired => 1

/-!

**Exercise 5.4 · Cut a closure in a different place.** Prove that closing a stack of two boxes in this model gives the same number of circles after the boxes are exchanged.

**Solution.** When either shape is vertical the other shape and the sum of old counts determine the answer. If both shapes are paired a middle circle is added in either order. In more general tangle algebras the open products may differ while their closures agree.
-/

theorem knCyclicLoops (x y : KnBox) :
    knLoops (knStack x y) = knLoops (knStack y x) := by
  rcases x with ⟨s,a⟩
  rcases y with ⟨t,b⟩
  cases s <;> cases t <;> simp [knStack,knLoops,Nat.add_comm]

/-!
# 6. Replacing a crossing by a sum

A hard diagram can be compared to two simpler ones by changing only a small disk. A skein relation is a linear relation among diagrams that agree outside such a disk. To keep the coefficients independent of a particular numerical specialization we work over the Laurent polynomial ring with integer coefficients in A. An element is a finite sum of integer multiples of A to integer powers. A is invertible. Put

**Figure 6 · The two resolutions.** The crossing is replaced by two nonintersecting pairings. The vertical pairing has coefficient A in this picture.

δ = −A² − A⁻².

In a box with two top and two bottom points take the crossing X with the upper left strand passing over the upper right one. Use the relation

X = A · 1 + A⁻¹ e.

Here 1 and e are the two smoothings from Chapter 5. Reversing which strand passes over gives Y = A⁻¹ · 1 + A e. To apply the rule in an arbitrary small disk, turn the drawing by an orientation-preserving change of coordinates to the model X. Its vertical smoothing has coefficient A. A half turn preserves both smoothings, so the choice of which end of the overpass arrives at the upper left does not matter. A quarter turn exchanges X with Y and exchanges the smoothings, consistent with the second formula.

## A relative skein module

Start with the free module on diagrams with fixed boundary up to planar isotopy. Quotient by the submodule generated by the crossing relations in every exterior and by the relation that adjoining a contractible disjoint circle in an empty disk multiplies by δ. A quotient element may have many diagram expressions. Stacking is bilinear because every inserted relation remains a relation in the larger exterior. The same observation applies to juxtaposition. Checking the moves in the next chapters will show why these diagram classes also respect regular isotopy.

Resolving crossings and removing innermost circles shows that crossingless pairings span the module in the plane rectangle. An innermost circle cannot contain an arc reaching the marked boundary. For now we need only spanning. Linear independence requires a separate argument. In particular a relation inferred by equating coefficients of different pairings would require knowing that those pairings give independent classes.

For the two-strand calculation, represent a linear combination by the coefficient pair (x,y) of 1 and e. The product is determined by e² = δe, since the middle circle of Chapter 5 can be removed. We first check its algebra at a freely chosen integer loop value d, independently of the specialization to A. This is useful even when the eventual d will be a polynomial.
-/

abbrev KnCoeffs := Int × Int

def knMul (d : Int) (u v : KnCoeffs) : KnCoeffs :=
  (u.1*v.1,u.1*v.2+u.2*v.1+d*(u.2*v.2))

def knClose (d : Int) (u : KnCoeffs) := d*u.1 + u.2

/-!

**Proposition 6.1 · Stack by distributivity.** The vertical basis vector acts as a unit on both sides. The paired basis vector squares to d times itself.

**Proof.** The straight term in the product requires both input pairings to be vertical. The two mixed terms contribute a single paired shape each, and the double paired term has an extra circle factor d. Substitution of the indicated basis vectors gives the assertions.
-/

theorem knBasis (d : Int) (p : KnCoeffs) :
    knMul d (1,0) p = p ∧ knMul d p (1,0) = p ∧
    knMul d (0,1) (0,1) = (0,d) := by
  rcases p with ⟨x,y⟩
  simp [knMul]

/-!

**Theorem 6.2 · Three linear combinations.** The coefficient multiplication is associative for every integer d.

**Proof.** The all-vertical term is the product of the three first coordinates. In the paired component each term with exactly one paired input appears once, each with two paired inputs has factor d, and the all-paired term has factor d squared. This is independent of the association. Expand and reorder the integer products.
-/

theorem knMulAssoc (d : Int) (p q r : KnCoeffs) :
    knMul d (knMul d p q) r = knMul d p (knMul d q r) := by
  simp only [knMul, Prod.mk.injEq, Int.add_mul, Int.mul_add]
  constructor <;> ac_rfl

/-!
## Two circle conventions

In the raw skein module the empty diagram represents the scalar one and a circle represents δ. For the link bracket we prefer a nonempty collection of c circles to have value δ raised to c−1. Thus one circle has value one. Every resolution of a nonempty closed link has at least one circle. We can set aside this first circle factor in each term without adjoining an inverse to δ. In particular the closure of the coefficient pair (x,y) has normalized value δx+y. The symbol knClose uses this convention for an arbitrary d.

**Exercise 6.3 · Close after adding a turn.** Compute the normalized closure of a two-strand coefficient pair multiplied by the paired basis vector. Compare it with the direct closure formula.

**Solution.** The new first coordinate vanishes. The second equals x+dy because the mixed vertical term contributes x and the old paired term acquires one loop. Direct closure gives dx+y. These two ways of joining the boundary can distinguish pieces that one closure alone cannot.
-/

theorem knPairedClose (d : Int) (p : KnCoeffs) :
    knClose d (knMul d p (0,1)) = p.1+d*p.2 ∧
    knClose d p = d*p.1+p.2 := by
  simp [knClose,knMul]

/-!

**Exercise 6.4 · Two tests for a coefficient pair.** Suppose both closures vanish. Show that multiplying either coefficient by d²−1 gives zero. When can the tests fail to separate integer pairs?

**Solution.** From the two equations y = −dx and x = −dy. Substitute each into the other to obtain x = d²x and y = d²y. If d² differs from one, cancellation in the integers forces both coefficients to vanish. At d equal to one or minus one the nonzero pair (1,−d) passes both tests. The same calculation for the Laurent loop polynomial has nonzero determinant δ²−1, a useful separation test once the bracket is defined on diagrams.
-/

theorem knTwoClosures (d x y : Int)
    (h : knClose d (x,y) = 0)
    (k : knClose d (knMul d (x,y) (0,1)) = 0) :
    (d*d-1)*x = 0 ∧ (d*d-1)*y = 0 := by
  rw [(knPairedClose d (x,y)).1] at k
  change x+d*y = 0 at k
  change d*x+y = 0 at h
  have p : d*x = -y := by omega
  have q : d*y = -x := by omega
  rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul,
    Int.mul_assoc, Int.mul_assoc, p, q, Int.mul_neg, Int.mul_neg,
    q, p]
  omega

/-!
# 7. The bracket as a sum over states

Suppose we are handed a drawing of a link with five crossings. There are thirty-two ways to remove its crossings in the skein module. Some give precisely the same circles in different places. Others give the same number of circles with different powers of A attached. What data should we record in order to retain all the cancellations?

## The smoothing convention

Look at a crossing in an unoriented disk with diagonal strands. When the segment from upper left to lower right passes over, give the vertical smoothing coefficient A and the horizontal smoothing coefficient A⁻¹. When it passes under, interchange these coefficients. The rule survives rotating the disk a quarter turn because that turn exchanges the shapes and exchanges the two diagonals. Thus the names A smoothing and B smoothing refer to the choices weighted A and A⁻¹ respectively, even in a diagram with no distinguished horizontal direction.

A state chooses one smoothing at every crossing. Write a and b for the respective counts and c for the number of circles left. The state contributes A raised to a−b times δ raised to c−1, where δ = −A²−A⁻². Define the Kauffman bracket of a nonempty closed diagram to be the sum of these contributions. For an open diagram keep its residual pairing and count every closed circle by δ, as in the raw skein module.

At this point planar isotopy is harmless. It transports every state together with its circles and its weight. The three Reidemeister moves require calculations. We organize the state sum so that each calculation can be done in the move disk.

## Cutting the sum in half

Fix one crossing of a closed diagram. States of each of its smoothings correspond bijectively to states of the diagram with the chosen value there. Resolving the rest has the same final circle count by construction. Thus the bracket equals A times the bracket of the A smoothing plus A⁻¹ times the bracket of the B smoothing. The recurrence and the values on circles determine the answer uniquely by induction. This justifies expanding in whichever order makes useful cancellations appear early.

The checked counts use an integer exponent and natural multiplicities. No positions of the circles enter their definitions.
-/

def knStates : Nat → Nat
  | 0 => 1
  | n+1 => knStates n + knStates n

def knBase (a b : Nat) : Int := (a:Int)-(b:Int)

def knTop (a b c : Nat) : Int :=
  knBase a b + 2*((c:Int)-1)

def knBot (a b c : Nat) : Int :=
  knBase a b - 2*((c:Int)-1)

/-!

**Lemma 7.1 · Size of the expansion.** A complete recurrence tree for n crossings has 2 to the power n leaves, counting repeated contributions separately.

**Proof.** A diagram without crossings gives one leaf. Selecting a crossing produces two subtrees on the same remaining set of crossing sites. Add the two induction counts.
-/

theorem knLeaves (n : Nat) : knStates n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [knStates, ih, Nat.pow_succ, Nat.mul_two]

/-!

**Proposition 7.2 · Weights at a branch.** Restoring an A choice shifts both extreme exponents of the remaining state up by one. Restoring a B choice shifts them down by one.

**Proof.** Among the c−1 factors of δ choose −A² everywhere for the upper extreme or −A⁻² everywhere for the lower extreme. In each case the choice is unique. Adding the distinguished smoothing to the record changes the initial exponent a−b while leaving those factors intact.
-/

theorem knBranch (a b c : Nat) :
    knTop (a+1) b c = knTop a b c + 1 ∧
    knBot (a+1) b c = knBot a b c + 1 ∧
    knTop a (b+1) c = knTop a b c - 1 ∧
    knBot a (b+1) c = knBot a b c - 1 := by
  unfold knTop knBot knBase
  omega

/-!
## A loop in the middle of the calculation

An isolated trivial circle disjoint from the rest of a nonempty diagram occurs in every state, so removing it divides out one common factor of δ. Any nesting of state circles can be handled one innermost circle at a time. This is also why loops created while composing open pieces may be removed before the final closure.

**Exercise 7.3 · How wide is a state?** Compute the difference of the extreme exponents for a state with c circles. What happens after adjoining a trivial circle?

**Solution.** A circle beyond the first contributes two degrees above and two below. The width is four times c−1. The result concerns an individual summand. Contributions from distinct states can cancel at either extreme.
-/

theorem knStateWidth (a b c : Nat) (hc : 0 < c) :
    knTop a b c - knBot a b c = (4*(c-1):Nat) ∧
    knTop a b (c+1) = knTop a b c + 2 ∧
    knBot a b (c+1) = knBot a b c - 2 := by
  unfold knTop knBot
  omega

/-!

**Exercise 7.4 · A one-crossing diagnostic.** Close a single positive braid crossing on two strands. Find the exponent intervals for its two states. Which extreme disappears?

**Solution.** The vertical smoothing closes to two circles and contributes Aδ = −A³−A⁻¹. The second gives one circle with weight A⁻¹. The lower extreme cancels, leaving −A³. The intervals computed here provide a quick check that the chosen positive crossing has the intended convention.
-/

theorem knFirstIntervals :
    knTop 1 0 2 = 3 ∧ knBot 1 0 2 = -1 ∧
    knTop 0 1 1 = -1 ∧ knBot 0 1 1 = -1 := by
  decide

/-!
# 8. Two crossings that undo one another

A type II move can be tested against an arbitrary outside diagram. Cut out its two-crossing disk and expand just those crossings. Every answer is a linear combination of the two crossingless pairings. Equality of coefficients before the disk is filled back in guarantees equality after filling, even when the outside diagram has many more crossings.

**Figure 8 · Inverse crossings.** In a two-strand stack, the same strand passes over twice. It can be pulled straight. No twist remains.

## The loop polynomial is forced

In a suitable rectangle a canceling pair has local product XY, where X = A·1 + A⁻¹e and Y = A⁻¹·1 + Ae. Here e is the paired shape. With an unknown loop weight d, the vertical coefficient is one. Selecting the paired term first gives A⁻²e, selecting it second gives A²e, and selecting it twice gives de. Thus the desired identity XY = 1 holds precisely when d = −A²−A⁻² in the free module on the two smoothings. This argument can precede the construction of a tangle invariant. We are specifying a local evaluation rule and asking for the two expansions to coincide formally.

The product YX gives the same coefficients. Turning the rectangle exchanges the role of the two boundary pairings on both sides of the equality. Since the expansion disregards orientation, this also handles versions of the move involving oppositely directed arcs.

## A coefficient calculation valid in every degree

To verify identities of Laurent polynomials without sampling values of A, represent a polynomial by the function sending an integer to its coefficient. Polynomial functions in this representation have finite support. Our operators involve only translations and finite sums, so all the identities also hold on arbitrary functions. Multiplication by A to the power k sends the old coefficient at n−k to position n. Multiplication by δ subtracts the two neighboring coefficients at distance two, starting from zero.
-/

abbrev KnSeries := Int → Int

def knShift (k : Int) (p : KnSeries) : KnSeries :=
  fun n => p (n-k)

def knLoop (p : KnSeries) : KnSeries :=
  fun n => -p (n-2)-p (n+2)

/-!

**Lemma 8.1 · Composition of weights.** Applying two monomial weights in succession adds their exponents. Translation by zero is the identity.

**Proof.** At output position n the indices (n−a)−b and n−(a+b) agree. At zero shift the index is unchanged. Function extensionality allows this argument a coefficient at a time.
-/

theorem knShiftLaw (a b : Int) (p : KnSeries) :
    knShift a (knShift b p) = knShift (a+b) p ∧
    knShift 0 p = p := by
  constructor
  · funext n
    unfold knShift
    congr 1
    omega
  · funext n
    simp [knShift]

/-!

**Proposition 8.2 · The paired coefficient vanishes.** For any contribution p obtained by gluing the paired shape into the outside, the three paired terms of XY cancel identically.

**Proof.** The shifted copies of p are the two summands of the negative of its loop multiple. Subtracting a negative two in the second translation adds two to the input index. This exact cancellation leaves the single vertical state with coefficient one.
-/

theorem knSecondMove (p : KnSeries) (n : Int) :
    knShift 2 p n + knShift (-2) p n + knLoop p n = 0 := by
  unfold knShift knLoop
  rw [show n - -2 = n+2 by omega]
  omega

/-!
A common computational error is to assign the value one to every loop inside a relative diagram, using the value of the unknot. Here that would leave a term A²+1+A⁻² multiplying e. Only the first circle in a completed nonempty closed state is set aside. An internal circle appearing in a relative computation is always additional when there are boundary arcs to close.

**Exercise 8.3 · Moving a loop past a weight.** Verify that a monomial can be applied either before or after removing a loop, including negative monomial degrees.

**Solution.** The two contributing input positions on the left are n−k−2 and n−k+2. On the right they are n−2−k and n+2−k. Equality of these pairs proves the identity without any restriction on the support.
-/

theorem knLoopShift (k : Int) (p : KnSeries) :
    knShift k (knLoop p) = knLoop (knShift k p) := by
  funext n
  unfold knShift knLoop
  rw [show n-k-2 = n-2-k by omega,
      show n-k+2 = n+2-k by omega]

/-!

**Exercise 8.4 · Detecting a wrong loop weight.** Assume an operator L on coefficient functions makes the sum of the three paired terms vanish for every p and degree. Prove uniqueness of L.

**Solution.** Fix p and read the presumed equality at n. It determines the coefficient of Lp as the negative of the two shifted coefficients, exactly as for δ. In fact no assumption of linearity on the unknown operator is necessary. If we ask only for polynomial inputs, the same proof gives uniqueness on those inputs.
-/

theorem knForce (L : KnSeries → KnSeries)
    (h : ∀ p n, knShift 2 p n + knShift (-2) p n +
      L p n = 0) :
    L = knLoop := by
  funext p n
  have h₁ := h p n
  have h₂ := knSecondMove p n
  omega

/-!
# 9. The third move on three strands

Slide a strand over a crossing. If the calculation is sound it will have no way to detect which side of the crossing the moving strand occupies. There are eight states on each side. Matching the individual states is too strong a demand. Some of the terms can be matched directly, and the remaining terms need the loop identity from the preceding chapter.

## Reading the five possible outputs

Label three top endpoints and three bottom endpoints in order. Let e pair neighboring positions one and two at both edges, carrying the third position vertically through. Let f do the same for positions two and three. Read products from top to bottom. There are five crossingless pairings after circles are removed. With three through arcs there is only the identity. With one through arc we can choose the top cap and bottom cup independently at the left or the right. These produce e, f, ef and fe.

Tracing from each endpoint proves efe = e. The top cap and bottom cup are those of e. The remaining arc travels through the middle box and back, exhausting all remaining pieces without completing a circle. Reflecting left to right gives fef = f. By comparison, ee = δe and ff = δf have middle circles.

Denote the two positive braid crossings by X = a·1 + be and Y = a·1 + bf with a = A and b = A⁻¹. The empty selection in XYX gives a³. The one-letter selections give a²b times 2e+f. The two-letter selections give ab² times ef+fe+δe. The three-letter selection gives b³e. In YXY interchange e and f. The disagreement in the e coordinate is a²b+ab²δ+b³ and that in the f coordinate is its negative. Since ab = 1, the first equals b times A²+δ+A⁻². This proves the positive braid equality.

The following record stores the five output coefficients after the exterior diagram has supplied the same factor p to each formal coefficient. The parameter n reads one degree. The three extra terms are placed separately in the left cup coordinate to expose the cancellation.
-/

structure KnFive where
  unitTerm : Int
  leftCup : Int
  rightCup : Int
  leftThenRight : Int
  rightThenLeft : Int

def knReflect (x : KnFive) : KnFive :=
  ⟨x.unitTerm,x.rightCup,x.leftCup,x.rightThenLeft,
    x.leftThenRight⟩

def knTriple (p : KnSeries) (n : Int) : KnFive :=
  let a := knShift 1 p n
  let b := knShift (-1) p n
  let c := knShift (-3) p n
  ⟨knShift 3 p n,a+a+knShift (-1) (knLoop p) n+c,a,b,b⟩

/-!

**Lemma 9.1 · The extra states.** The extra one-letter state, the state selecting the two outside letters and the full three-letter state together give zero.

**Proof.** Read the cancellation from the second move at a degree translated by one. Explicitly the loop contribution uses input indices n−1 and n+3, precisely those of the two monomials.
-/

theorem knExtra (p : KnSeries) (n : Int) :
    knShift 1 p n + knShift (-1) (knLoop p) n +
    knShift (-3) p n = 0 := by
  unfold knShift knLoop
  rw [show n - -1 - 2 = n-1 by omega,
      show n - -1 + 2 = n - -3 by omega]
  omega

/-!

**Proposition 9.2 · Braid equality in the five coordinates.** The coefficient record of the left side is unchanged when reflected across the two generator positions.

**Proof.** The mixed pairings have equal weights ab² and the identity stays fixed. The extra states vanish, leaving the single weight a²b at each cup. Equality holds in every degree, so it holds before any particular exterior pairing has been chosen.
-/

theorem knThirdMove (p : KnSeries) (n : Int) :
    knReflect (knTriple p n) = knTriple p n := by
  have h := knExtra p n
  simp [knReflect, knTriple]
  omega

/-!
## Which versions remain?

In a Reidemeister III disk every two of the three arcs cross exactly once and the height order is consistent. Arrange the six endpoints as two consecutive groups of three, one end of each arc per group. Up to rotating the disk or planar deformation, the local move then has the two braid words of length three, with signs determined by the heights. Giving the three arcs a total height order produces six cases. All positive and all negative are inverse relations. The other four follow by canceling crossings on the two sides and inverting.

**Exercise 9.3 · First mixed relation.** If XYX = YXY and the crossings are invertible, show XY followed by the inverse of X equals the inverse of Y followed by XY.

**Solution.** Multiply the braid equality on the left by the inverse of Y and on the right by the inverse of X. This time model the words by maps composed as functions and evaluate the original relation on an inverse image. The two cancellation hypotheses below are exactly the two needed in that calculation.
-/

theorem knMixed {S : Type} (X Y U V : S → S)
    (hx : ∀ z, X (U z) = z) (hy : ∀ z, V (Y z) = z)
    (hb : ∀ z, X (Y (X z)) = Y (X (Y z))) (z : S) :
    X (Y (U z)) = V (X (Y z)) := by
  have h := congrArg V (hb (U z))
  rw [hx, hy] at h
  exact h.symm

/-!

**Exercise 9.4 · Reverse all three crossings.** Derive the braid relation for the inverse maps. Explain how this and the previous calculation cover the six height orders.

**Solution.** Compose the desired relation on the left with XYX, using its other spelling for one of the products. Both collapse to the identity. Equivalently, apply U V U to the braid equality evaluated at V U V of the input. The first mixed calculation and its version exchanging X and Y, along with their inverses, supply the four remaining sign patterns. Orientation of the component arcs plays no role in this proof.
-/

theorem knInverted {S : Type} (X Y U V : S → S)
    (hx : ∀ z, X (U z) = z) (hu : ∀ z, U (X z) = z)
    (hy : ∀ z, Y (V z) = z) (hv : ∀ z, V (Y z) = z)
    (hb : ∀ z, X (Y (X z)) = Y (X (Y z))) (z : S) :
    U (V (U z)) = V (U (V z)) := by
  have h := congrArg (fun a => U (V (U a))) (hb (V (U (V z))))
  rw [hu, hv, hu, hy, hx, hy] at h
  exact h.symm

/-!
# 10. Paying for a twist

The state sum has survived moves II and III. A strand with a kink leaves a simpler but visible trace. Isolate its disk, smooth the single crossing and compare with the straight arc. The smoothing that detaches a circle at a positive kink has weight A. The other has weight A⁻¹. Consequently the positive multiplier is Aδ+A⁻¹ = −A³. At a negative kink the multiplier is A+A⁻¹δ = −A⁻³. The two factors are units and cancel each other.

One way to check the sign is to close a positive two-strand braid with one crossing. The vertical resolution has two components, the other one, exactly the example in Chapter 7. Cutting the closure away from its kink gives the local formula. Turning the disk around does not change the coefficient of the detached circle.

## A regular isotopy invariant

In the following calculations p can be the contribution of any exterior with the untwisted arc inserted. We use the loop and translation operators to retain both terms of the smoothing calculation until the last step.
-/

def knPlus (p : KnSeries) : KnSeries :=
  fun n => knShift 1 (knLoop p) n + knShift (-1) p n

def knMinus (p : KnSeries) : KnSeries :=
  fun n => knShift 1 p n + knShift (-1) (knLoop p) n

/-!

**Proposition 10.1 · Twist multipliers.** A positive curl negates the coefficients and translates their support up three degrees. A negative curl negates them and translates down three.

**Proof.** Substitute the loop formula in each sum. The coefficient at n+1 occurs with both signs at the positive kink. At the negative kink it is the coefficient at n−1 that cancels. The two remaining negatives occur at n−3 and n+3 respectively.
-/

theorem knCurlRule (p : KnSeries) (n : Int) :
    knPlus p n = -p (n-3) ∧ knMinus p n = -p (n+3) := by
  unfold knPlus knMinus knShift knLoop
  rw [show n-1-2 = n-3 by omega,
      show n-1+2 = n - -1 by omega,
      show n - -1 - 2 = n-1 by omega,
      show n - -1 + 2 = n+3 by omega]
  omega

/-!
Regular isotopy therefore gives a useful invariant of diagrams with fixed blackboard data. If two diagrams describe the same framed knot via blackboard framing, their writhes agree by the linking interpretation. The next construction will also show directly why their uncorrected brackets coincide.

## From the diagram to the oriented link

Take the oriented writhe w of the diagram D, including mixed crossings. Define F of D as its bracket multiplied by the power −w of −A³. This amounts to the translation by −3w and the sign given by the parity of w. The writhe stays fixed under moves II and III. At a type I move the change in writhe is exactly the power of the twist multiplier that was introduced. Thus F survives all three Reidemeister moves. Applying the topological theorem in Chapter 2 gives an ambient isotopy invariant of oriented links.

This is a first example of an invariant constructed in two stages. We retained a geometric choice, the drawing of the normal field, to simplify the local relation. We then removed its influence using an integral quantity whose variation could be calculated separately. The integer can be negative, so a parity-based sign in the code avoids natural powers with a truncated exponent.
-/

def knNormalize (w : Int) (p : KnSeries) : KnSeries :=
  fun n => if w%2 = 0 then p (n+3*w) else -p (n+3*w)

/-!

**Theorem 10.2 · Positive correction.** Applying the normalization for writhe w+1 to the positively twisted polynomial gives the old normalization.

**Proof.** Read the new polynomial at n+3(w+1). Its untwisted input lies three degrees lower, at n+3w. The extra negative sign is exactly compensated because w and w+1 have different parity.
-/

theorem knPayPositive (w : Int) (p : KnSeries) :
    knNormalize (w+1) (knPlus p) = knNormalize w p := by
  funext n
  unfold knNormalize
  rw [(knCurlRule p _).1, show n+3*(w+1)-3 = n+3*w by omega]
  split <;> split <;> omega

/-!

**Exercise 10.3 · Undo the other kink.** Prove the corresponding identity at writhe w−1, including when w is zero or negative.

**Solution.** Translate the output index to n+3(w−1) and use the negative curl formula. This time the input is three degrees higher. The parity change is still one. For example at w zero, the new writhe is minus one and its remainder modulo two is one.
-/

theorem knPayNegative (w : Int) (p : KnSeries) :
    knNormalize (w-1) (knMinus p) = knNormalize w p := by
  funext n
  unfold knNormalize
  rw [(knCurlRule p _).2, show n+3*(w-1)+3 = n+3*w by omega]
  split <;> split <;> omega

/-!

**Exercise 10.4 · Why a sign is indispensable.** Suppose we translate the positive curl polynomial down three degrees without multiplying by any sign. Find the resulting function. Does translating alone preserve the unknot value?

**Solution.** Translation cancels the change of exponent but leaves the negative of every coefficient. On an unknot this gives minus one. The integer coefficient ring detects the mistake even though a test based solely on degree span would pass.
-/

theorem knWrongSign (p : KnSeries) :
    knShift (-3) (knPlus p) = fun n => -p n := by
  funext n
  unfold knShift
  rw [(knCurlRule p _).1, show n - -3 - 3 = n by omega]

/-!
# 11. The Jones variable

The normalization produced a Laurent polynomial F in A. For a knot every exponent left in F is a multiple of four. For a two-component link the exponents are all two modulo four. This is useful even before we name a new variable. It tells us exactly which coefficient positions a calculation must leave empty.

## Why congruences survive the state sum

Resolve every crossing in the orientation-preserving way. At a positive crossing this is the A choice, at a negative crossing the B choice. To see this, put both incoming ends at the top. The smoothing joining each incoming end to an outgoing one without crossing is then vertical. If p and m denote positive and negative crossing counts, the Seifert state has initial weight A to the power p−m, which is the writhe w.

Write μ for the number of link components and s for the number of Seifert circles. In a partially resolved oriented diagram each oriented smoothing cuts two paths and swaps their successors. This merges two components if the paths belonged to different components, and splits one component otherwise. Hence s and μ+p+m have the same parity.

The top degree of the normalized Seifert summand is −2w+2(s−1). All other degrees within that summand differ by multiples of four. Changing one resolution in a complete state merges or splits two local arcs in the planar collection of circles. The exterior of the resolution disk on the sphere has only two noncrossing pairings, so the circle count changes by exactly one. The initial exponent changes by two in absolute value. The resulting change in top degree is zero or four in absolute value. Every state is reachable by such changes.
-/

/-!

**Lemma 11.1 · The Seifert residue.** The normalized upper degree at the oriented state is congruent to 2(μ−1) modulo four under the component parity condition.

**Proof.** Replace s by μ+p+m modulo two in twice the circle count. The writhe correction then leaves a multiple of four from the negative crossings.
-/

theorem knResidue (p m s u : Int)
    (h : (s-u-p-m)%2 = 0) :
    (-2*(p-m)+2*(s-1)-2*(u-1))%4 = 0 := by
  omega

/-!

**Lemma 11.2 · Stability under changing a resolution.** An A to B change, accompanied by either allowed change of circle count, preserves the residue of the upper degree.

**Proof.** The change is −2+2d with d equal to one or minus one. It is zero for a split and minus four for a merge. The reverse operation has the opposite change.
-/

theorem knSwitchResidue (x d : Int) (h : d = 1 ∨ d = -1) :
    (x-2+2*d)%4 = x%4 ∧ (x-2+2*d = x ∨ x-2+2*d = x-4) := by
  omega

/-!
## A change of letter and a relation

Put q = A² and t = q⁻² = A⁻⁴. Define the Jones polynomial V by rewriting F in t, writing z = A⁻² for the formal square root of t. The residue calculation places V in integral powers of t for odd μ and in half-odd-integral powers for even μ. The unknot has value one. A split trivial component multiplies V by the negative sum of the square root of t and its reciprocal.

Compare three diagrams that agree outside one crossing disk. Use subscripts plus, minus and zero for the two signs and the oriented smoothing. Remove the common writhe correction for the outside crossings and absorb it into the two smoothing values I and E. Then F plus is −A⁻²I−A⁻⁴E and F minus is −A²I−A⁴E. Multiply the former by A⁴ and the latter by A⁻⁴. Subtraction eliminates E. In the Jones variable the skein relation reads

t⁻¹ V₊ − t V₋ = (z − z⁻¹) V₀.

Here V₀ comes from I and has a compatible orientation on the unchanged exterior. The other smoothing need never be given one. This detail is essential when the crossing originally joins two distinct components.
-/

def knCrossP (i e : KnSeries) : KnSeries :=
  fun n => -i (n+2)-e (n+4)

def knCrossM (i e : KnSeries) : KnSeries :=
  fun n => -i (n-2)-e (n-4)

/-!

**Proposition 11.3 · Elimination in the skein relation.** The weighted difference of the two normalized crossing polynomials depends only on the oriented smoothing.

**Proof.** The unoriented terms are both the negative of E in degree n. The remaining two coefficients are those of I at degrees n+2 and n−2 with opposite signs. This verifies the relation in the original Laurent variable and fixes its sign.
-/

theorem knJonesRelation (i e : KnSeries) (n : Int) :
    knShift 4 (knCrossP i e) n - knShift (-4) (knCrossM i e) n
    = knShift (-2) i n - knShift 2 i n := by
  unfold knShift knCrossP knCrossM
  rw [show n-4+2 = n-2 by omega,
      show n - -4 - 2 = n - -2 by omega,
      show n-4+4 = n - -4 - 4 by omega]
  omega

/-!
## A value fixed by the component count

Specialize the chosen square root to one. Crossing changes become invisible. Order and basepoint the components and switch crossings until each is first encountered as an overpass while following the components in order. This is a descending diagram. To see the unlink, give each component a separate slab of heights. In its slab let it descend monotonically from the cut at the basepoint and close back up in a small cylinder there. Each descending arc can be joined horizontally at each height to that closing segment, making a disk after straightening the ends. The slabs separate these disks. Consequently the specialized value is the power μ−1 of minus two.

**Exercise 11.4 · A consistency check for two components.** A proposed two-component answer has exactly two terms, each with coefficient one or minus one. Determine their signs. What if the proposed signs differ?

**Solution.** Their sum at one must be minus two. Each coefficient is at least minus one, so both must attain that lower bound. Opposite signs would give zero, irrespective of the exponents.
-/

theorem knTwoSigns (a b : Int) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) (h : a+b = -2) :
    a = -1 ∧ b = -1 := by
  omega

/-!
# 12. A Hopf link with both orientations

Place two parallel downward strands in a rectangle. Make the left one pass over to the right, then make the new left one pass over to the right. Join the bottoms to the corresponding tops outside. Each strand has returned to its initial position. The closure has two components and two positive mixed crossings, so its linking number is one. We will compute the same polynomial in two different ways and keep track of a change in orientation.

**Figure 12 · Closing two crossings.** The two strands keep their endpoints after two exchanges. Joining corresponding ends outside the braid gives two linked circles.

## Keeping a pair of polynomials

Write a partly processed two-strand braid as u·1 + v e. Adjoining the positive crossing X on the right gives vertical coefficient Au. In the paired coefficient, the old vertical term contributes A⁻¹u. The rest is the old paired term times A+A⁻¹δ = −A⁻³. This is the negative curl calculation from Chapter 10 in a different context. Thus one step sends the pair to (Au, A⁻¹u−A⁻³v).

Start with the identity. After one crossing we have the pair (A,A⁻¹) and after two the pair (A²,1−A⁻⁴). The direct state sum gives a useful check. The two mixed states both make the paired shape with coefficient one. Taking the paired term twice contributes A⁻²δ to the same shape. Adding the three contributions gives exactly 1−A⁻⁴.

The code carries a common factor p from the initial identity. Choosing p equal to the constant Laurent polynomial one recovers the desired bracket. Keeping p arbitrary lets us reuse the same proof for any input scalar and avoids a separate argument about support.
-/

abbrev KnPair := KnSeries × KnSeries

def knBegin (p : KnSeries) : KnPair := (p,fun _ => 0)

def knNext (z : KnPair) : KnPair :=
  (knShift 1 z.1,fun n => z.1 (n+1) - z.2 (n+3))

def knFinish (z : KnPair) : KnSeries :=
  fun n => knLoop z.1 n + z.2 n

def knDouble (p : KnSeries) := knNext (knNext (knBegin p))

/-!

**Lemma 12.1 · Two crossings before closure.** The pair attached to the square of X has vertical term A²p and paired term p−A⁻⁴p.

**Proof.** The second vertical shift composes with the first. In the new paired coefficient the first contribution cancels the original vertical translation and the other reads the original scalar four positions higher.
-/

theorem knTwice (p : KnSeries) :
    knDouble p = (knShift 2 p,fun n => p n - p (n+4)) := by
  apply Prod.ext
  · exact (knShiftLaw 1 1 p).1
  · funext n
    change knShift 1 p (n+1) - (p (n+3+1)-0) =
      p n - p (n+4)
    unfold knShift
    rw [show n+1-1 = n by omega, show n+3+1 = n+4 by omega]
    omega

/-!
## Closing the two shapes

The vertical term closes to A²δ = −A⁴−1. The paired term closes to 1−A⁻⁴. The constant terms disappear and the bracket is −A⁴−A⁻⁴. Notice that this expression is invariant under inverting A. Some of the information about the orientation of the link will enter only with the writhe.

**Proposition 12.2 · The uncorrected Hopf value.** Closure of the square gives the two-term Laurent polynomial above times the initial factor p.

**Proof.** The direct closure has loop operator on the first coordinate and no loop on the second. At degree n the terms involving p at n cancel, leaving the negative sum at n−4 and n+4.
-/

theorem knHopf (p : KnSeries) :
    knFinish (knDouble p) = fun n => -p (n-4)-p (n+4) := by
  rw [knTwice]
  funext n
  simp only [knFinish, knLoop, knShift]
  rw [show n-2-2 = n-4 by omega, show n+2-2 = n by omega]
  omega

/-!

**Exercise 12.3 · Correct the orientation.** Compute V for the two downward strands and verify the specialization at one.

**Solution.** The writhe is two. Multiplication by A⁻⁶ gives −A⁻²−A⁻¹⁰. With z the square root of t the corresponding polynomial is −z−z⁵ and the two coefficients sum to minus two. For comparison, switching just the second crossing gives a canceling pair and therefore the two-component unlink. The latter has exponents one half and minus one half, so these two oriented links are distinguished.
-/

theorem knHopfDown (p : KnSeries) :
    knNormalize 2 (knFinish (knDouble p)) =
      fun n => -p (n+2)-p (n+10) := by
  rw [knHopf]
  funext n
  rw [knNormalize, ite_eq_left (by decide)]
  rw [show n+3*2-4 = n+2 by omega, show n+3*2+4 = n+10 by omega]

/-!

**Exercise 12.4 · Reverse just one component.** Keep the overpasses in place and orient one component oppositely. Compute the change in the Jones polynomial. Compare the answer with the first polynomial at reciprocal t.

**Solution.** The unoriented state sum is identical. Each of the two mixed signs has reversed and the writhe is now minus two. The correction changes by a factor A¹² = t⁻³. This gives −z⁻⁵−z⁻¹, which happens to equal the old value at reciprocal t because the bracket was reciprocal. The computation does not identify component reversal with mirroring in general.
-/

theorem knHopfReverse (p : KnSeries) :
    knNormalize (-2) (knFinish (knDouble p)) =
      knShift 12 (knNormalize 2 (knFinish (knDouble p))) := by
  funext n
  unfold knShift knNormalize
  rw [ite_eq_left (by decide), ite_eq_left (by decide),
    show n+3*(-2) = n-12+3*2 by omega]

/-!
# 13. The positive trefoil

Stack three positive crossings on two strands and close the ends as before. This time the strands exchange their positions. Following either closing arc carries us through both strands before we return to the starting point. We obtain one component, the positive trefoil. Its diagram is a useful test because many choices of conventions change the answer to the polynomial of its mirror.

**Figure 13 · Closing three crossings.** Follow a strand through all three crossings. After the outside return, it must pass through the braid again before the circuit closes.

## Reusing a calculation

Take the pair for two crossings from Chapter 12. Multiplying by X sends the vertical term A² to A³. The paired term is A⁻¹ times the old vertical term plus the old paired term times −A⁻³. It is therefore A−A⁻³+A⁻⁷. Closing, the term A³δ supplies −A⁵−A, and the powers A cancel. The bracket equals −A⁵−A⁻³+A⁻⁷.

The calculation saved work because it used the two-strand tangle before closure. The closed Hopf value by itself only gives δu+v. The extra crossing needs u and v separately. To see this information loss concretely, the pair (1,−δ) has vanishing closure but the paired closure is 1−δ². A computation on pieces should preserve enough boundary data to answer every later gluing question.
-/

def knThree (p : KnSeries) := knNext (knDouble p)

/-!

**Lemma 13.1 · Before closing the trefoil.** After three positive crossings the paired coefficient reads the terms at n−1, n+3 and n+7 of the initial scalar, with signs plus, minus, plus.

**Proof.** Insert the formula for two crossings in the second component of the recurrence. The old vertical coefficient is read at n+1 and has displacement two. The old paired term read at n+3 contributes its difference with an overall minus sign.
-/

theorem knThreePair (p : KnSeries) :
    knThree p =
      (knShift 3 p,fun n => p (n-1)-p (n+3)+p (n+7)) := by
  unfold knThree
  rw [knTwice]
  apply Prod.ext
  · exact (knShiftLaw 1 2 p).1
  · funext n
    simp only [knNext, knShift]
    rw [show n+1-2 = n-1 by omega, show n+3+4 = n+7 by omega]
    omega

/-!

**Proposition 13.2 · Closing three crossings.** The uncorrected polynomial has three monomials, with exponent pattern 5, −3, −7.

**Proof.** Reading the loop contribution from the first term in degree n gives the negatives of the old scalar at n−5 and n−1. The second of these cancels the first term from the paired summand. The formula below holds with a common scalar p and yields the stated monomials for p equal to one.
-/

theorem knTrefoil (p : KnSeries) :
    knFinish (knThree p) =
      fun n => -p (n-5)-p (n+3)+p (n+7) := by
  rw [knThreePair]
  funext n
  simp only [knFinish, knLoop, knShift]
  rw [show n-2-3 = n-5 by omega, show n+2-3 = n-1 by omega]
  omega

/-!
## The first knot obstruction

The writhe is three, so multiply by −A⁻⁹. The result is A⁻⁴+A⁻¹²−A⁻¹⁶. In our variable this is V = t+t³−t⁴. It is different from one, proving that no ambient isotopy can untie the knot. The converse problem of recognizing the unknot from its Jones polynomial cannot be answered by this argument.

**Exercise 13.3 · Two checks on the answer.** Verify the normalization in every degree. Compute the values at one and at minus one.

**Solution.** Translation reads the bracket nine degrees higher and the sign changes. Setting t to one gives 1+1−1 = 1 as required for a knot. Setting it to minus one gives −1−1−1 = −3. All the exponents here are integral, so this second specialization involves no choice of a square root.
-/

theorem knTrefoilNormal (p : KnSeries) :
    knNormalize 3 (knFinish (knThree p)) =
      fun n => p (n+4)+p (n+12)-p (n+16) := by
  rw [knTrefoil]
  funext n
  rw [knNormalize, ite_eq_right (by decide),
    show n+3*3-5 = n+4 by omega,
    show n+3*3+3 = n+12 by omega,
    show n+3*3+7 = n+16 by omega]
  omega

/-!
## A family with the same boundary

Denote the coefficient of e in X to the power r by cᵣ. It starts at zero and satisfies cᵣ₊₁ = A raised to r−1 minus A⁻³ times cᵣ. Iterating shows that the coefficient is an alternating progression starting at A raised to r−2 with exponent step minus four and exactly r terms. Indeed the recursion places the new leading term one step ahead of the old shifted list and reverses every old sign. After closure, the second monomial of δ times A raised to r cancels the leading term of this list whenever r is positive.

**Exercise 13.4 · Predict the next closure.** Compute the bracket of four positive crossings and deduce its Jones exponents.

**Solution.** The new paired coefficient is A²−A⁻²+A⁻⁶−A⁻¹⁰. The closure gives −A⁶−A⁻²+A⁻⁶−A⁻¹⁰. Correcting by A⁻¹² gives exponents in t equal to 3 over 2, 7 over 2, 9 over 2 and 11 over 2. The signs sum to minus two as expected from the even permutation of the two endpoints. The checked calculation below obtains the bracket directly from the unclosed triple.
-/

theorem knFourth (p : KnSeries) :
    knFinish (knNext (knThree p)) =
      fun n => -p (n-6)-p (n+2)+p (n+6)-p (n+10) := by
  rw [knThreePair]
  funext n
  simp only [knFinish, knNext, knLoop, knShift]
  rw [show n-2-1-3 = n-6 by omega,
      show n+2-1-3 = n+1-3 by omega,
      show n+3-1 = n+2 by omega,
      show n+3+3 = n+6 by omega,
      show n+3+7 = n+10 by omega]
  omega

/-!
# 14. Mirror images and connected sums

Choose a plane of projection and reflect space in that plane. Each overpass becomes an underpass and each underpass becomes an overpass. This is a mirror operation. The effect of reversing the orientation of a knot is quite different. The heights stay in place, every pair of local tangents is reversed together, and hence every crossing sign stays the same. An unoriented bracket followed by a writhe correction cannot detect this simultaneous reversal.

## Inverting the parameter

Match a state of the mirror to the state of the original that connects the same boundary points at each site. Every A choice has become a B choice. The final circles are identical. Their common weight δ is unchanged by replacing A by its reciprocal. We have therefore proved that the mirror bracket is the old bracket with exponents negated. Every writhe sign changes under reflection, so the same formula holds for F. For the Jones polynomial the rule becomes V of the mirror at t equals V of the original at reciprocal t, with the square root inverted as well.

The coefficient of the reflected series at n is the old coefficient at −n. Rather than dividing any polynomials we can prove this transformation is compatible with the operations that built the state sum.
-/

def knScalarOne : KnSeries := fun n => if n = 0 then 1 else 0

def knMirror (p : KnSeries) : KnSeries := fun n => p (-n)

/-!

**Lemma 14.1 · Reflection and local weights.** Reflecting twice is the identity. Reflecting changes the sign of a translation and commutes with the loop weight.

**Proof.** Negating an index twice restores it. A shift k read after reflection uses the input −n−k. This is obtained by reflecting after reading the translated position n+k. For the loop, the corresponding two input indices are interchanged and enter with the same sign.
-/

theorem knReflection (k : Int) (p : KnSeries) :
    knMirror (knMirror p) = p ∧
    knMirror (knShift k p) = knShift (-k) (knMirror p) ∧
    knMirror (knLoop p) = knLoop (knMirror p) := by
  refine ⟨?_,?_,?_⟩
  · funext n
    simp [knMirror]
  · funext n
    unfold knMirror knShift
    congr 1
    omega
  · funext n
    simp only [knMirror, knLoop]
    rw [show -(n-2) = -n+2 by omega,
        show -(n+2) = -n-2 by omega]
    omega

/-!

**Proposition 14.2 · Reflection and the correction.** Normalize the mirrored series with writhe −w. The result equals the mirror of the normalized original.

**Proof.** The parities of w and −w agree. The translated index of the reflected series is the negative of n−3w, which equals −n+3w. Thus both the sign and the argument coincide.
-/

theorem knMirrorCorrection (w : Int) (p : KnSeries) :
    knNormalize (-w) (knMirror p) =
      knMirror (knNormalize w p) := by
  funext n
  simp only [knMirror, knNormalize]
  rw [show -(n+3*(-w)) = -n+3*w by omega]
  split <;> split <;> omega

/-!
A knot equivalent to its mirror, even allowing a reversal of its orientation, must have a reciprocal Jones polynomial. This necessary condition can prove chirality when it fails. Success of the test supplies only equality of a polynomial. An isotopy would have to be constructed separately.

**Exercise 14.3 · A single coefficient detects handedness.** Use the positive trefoil to give a chirality obstruction in a single degree.

**Solution.** At t to the power one the trefoil has coefficient one, while the mirror has coefficient zero. Equivalently the degree −4 of the normalized A polynomial has those coefficients. Because reversing the orientation of the unique component leaves both polynomials unchanged, the two underlying unoriented knots are different as well.
-/

theorem knChiral :
    let f := knNormalize 3 (knFinish (knThree knScalarOne))
    f (-4) = 1 ∧ knMirror f (-4) = 0 := by
  decide

/-!
## Two operations on diagrams in disjoint disks

Put a diagram with c circles in a particular state next to another with d circles in a chosen state. For their split union the resulting c+d circles give c+d−1 loop factors. This is one more than the sum of the individual loop exponents, so the split union has Jones polynomial δ times the product, interpreted in the Jones variable. The argument uses absence of new crossings between the disks to add the writhes.

For the connected sum of oriented knots, choose a short exposed arc in each disk and replace the two arcs by two parallel, compatibly oriented connecting strands. The strands may be drawn without adding crossings. In every pair of states the arc in each disk belongs to exactly one of its circles. Those two circles become one and all other circles stay intact. The combined smoothing weight is still the product of the two original powers of A. This time the normalized circle exponents add, so the Jones polynomial of the connected sum is the product. This proof uses only a chosen connected sum diagram and isotopy invariance.

**Exercise 14.4 · A reciprocal composite.** Compare the two circle exponents just used. Deduce a reciprocal polynomial built from a pair of chiral knots.

**Solution.** The split union requires one extra factor, while the connected sum requires none. Taking a knot and its mirror in the second construction gives V(t)V(t⁻¹), fixed by inversion. The trefoil and its mirror provide two chiral summands. The argument explains precisely why the chirality obstruction vanishes on this composite.
-/

theorem knJoin (c d : Nat) (h : 0 < c) (k : 0 < d) :
    c+d-1 = (c-1)+(d-1)+1 ∧
    (c+d-1)-1 = (c-1)+(d-1) := by
  omega

/-!
# 15. How extreme degrees survive

The number of states grows exponentially with the crossings. Two states alone can often predict the entire degree span. Put n crossings in a connected projection and write a and b for the circle counts in the all-A and all-B states respectively. In this chapter the letters a and b always count circles in those two distinguished states. Let M = n+2(a−1) and m = −n−2(b−1). Their difference is 2n+2(a+b−2).

## A bound that ignores coefficients

Start from all A and change a collection of smoothings one at a time to B. At each step the monomial weight drops two degrees and the number of circles increases or decreases by one. Thus the top degree can stay put or drop four, and in particular cannot exceed M. Starting at the all-B state and making changes to A gives the corresponding lower bound m for the bottom degree. Every coefficient of the bracket lies between these bounds. Multiplication by the writhe correction moves both ends equally. The span in the Jones variable is one quarter of the span in A because the linear change of exponent has slope minus one quarter.

The all-A state graph has one vertex per circle and an edge for each crossing, joining the circles incident at the two little arcs of its A smoothing. This is an abstract graph. An edge may begin and end at the same vertex. Such an edge is called a loop, and the absence of loops is called A adequacy. B adequacy is defined in the same way.

An A adequate diagram makes any first change from A to B merge two distinct circles. The first drop in upper degree is therefore four. Subsequent changes cannot recover it. It follows that the leading coefficient is the contribution of the all-A state alone, the power a−1 of minus one. In particular it has magnitude one. A symmetric statement holds for the bottom coefficient in a B adequate diagram. The argument applies to diagrams with no crossings too, where there is a single state.
-/

def knUpper (n a : Int) := n+2*(a-1)

def knLower (n b : Int) := -n-2*(b-1)

/-!

**Proposition 15.1 · The first merger obstructs cancellation.** Consider a state reached from all A by u mergers and v splits. Its upper degree is exactly M−4u. If u is positive it cannot affect the coefficient in degree M.

**Proof.** There are u+v B choices. The change in circle count is v−u. Thus the weight loss is 2(u+v) and the circle correction returns 2(v−u). The result involves only the number of mergers. Any chosen order of performing the switches gives this same degree.
-/

theorem knMergers (n a u v : Int) (h : 0 < u) :
    let d := knUpper (n-2*(u+v)) (a-u+v)
    d = knUpper n a - 4*u ∧ d ≤ knUpper n a - 4 := by
  simp only [knUpper]
  omega

/-!
## A spanning tree in the state graph

For a connected projection the all-A graph is connected. Indeed, connecting the pair of smoothing arcs at each site by a small bridge recovers connectivity of the original projection. Contract each circle to a vertex. Choose a spanning tree, including no edges when there is one vertex. Change the tree sites to B first. After processing a forest each component of that forest has become a single circle. This follows by induction because a new tree edge always joins different components. At the end there is just one circle.

There are n−a+1 changes left. Each can raise the number of circles by at most one. The final all-B count therefore satisfies b ≤ n−a+2. This proof needs neither orientability of an auxiliary surface nor a particular embedding of the state graph.

**Lemma 15.2 · The tree bound and its defect.** If r of the remaining changes are mergers after the spanning tree, the sum a+b is n+2−2r.

**Proof.** The remaining changes consist of r mergers and some s splits. Together with the initial a−1 mergers they account for every crossing. Starting at one circle after the tree gives b = 1+s−r. Eliminate s.
-/

theorem knTree (a b n r s : Int)
    (h : n = a-1+r+s) (k : b = 1+s-r) :
    a+b = n+2-2*r := by
  omega

/-!

**Exercise 15.3 · Convert the tree bound into a crossing bound.** Show that any connected diagram with n crossings has Jones span at most n. How much can be subtracted if r extra mergers occur in the tree argument?

**Solution.** Substitution in M−m gives 4n−4r. Cancellations can only decrease the actual difference of extreme degrees. Dividing by four gives at most n−r. The bracket of a nonempty link is nonzero by the specialization in Chapter 11, so its span is defined.
-/

theorem knSpanBound (a b n r top bot : Int)
    (h : a+b = n+2-2*r) (hr : 0 ≤ r)
    (ht : top ≤ knUpper n a) (hb : knLower n b ≤ bot) :
    top-bot ≤ 4*(n-r) ∧ top-bot ≤ 4*n := by
  unfold knUpper at ht
  unfold knLower at hb
  omega

/-!

**Exercise 15.4 · Locate a failed hypothesis.** A single positive kink on an unknot has n = 1, a = 2 and b = 1. The tree defect r is zero. Explain the failure of the crossing bound to be sharp.

**Solution.** The all-B circle meets its own crossing twice and the B graph has a loop. The lower bound −1 cancels, as we saw in the two states of this example. The leading degree three survives. Equality in the graph count alone thus leaves open cancellation of extreme coefficients.
-/

theorem knKinkBounds :
    knUpper 1 2 = 3 ∧ knLower 1 1 = -1 ∧
    knUpper 1 2 - knLower 1 1 = 4 := by
  decide

/-!
# 16. Why reduced alternating diagrams are economical

A diagram is alternating if overpasses and underpasses alternate as we travel along each component, including at the return to a starting point. A crossing is nugatory if a simple closed curve on the projection sphere passes through it, separating the four incident rays into two adjacent pairs, and is otherwise disjoint from the drawing. A reduced diagram has no such crossing. The condition is global. A crossing that looks surrounded by other crossings can still be nugatory.

We will prove that a connected reduced alternating diagram of a knot realizes its crossing number. The same argument works for a nonsplit link. The only facts about polynomials needed here are the existence of the invariant, its state formula and the degree estimates of the preceding chapter.

## Coloring the sphere

Checkerboard color the complementary regions of a connected projection. To produce the coloring, start in one region and count intersections modulo two along a transverse path to any other. Two paths differ by a closed walk, which meets a union of projected closed curves an even number of times modulo two. Consequently the result is independent of the path. Each edge separates opposite colors.

At one crossing mark the two opposite sectors around which the A arcs turn. Follow an edge to the next crossing. When the strand leaves as an overpass and enters as an underpass, the marked sector stays on the same side of the edge. This can be checked in the diagonal convention of Chapter 7. On leaving an overpass the marked sector is on the left in the direction of travel, and on entering an underpass it is also on the left. In the other alternating case both are on the right. Connectivity now shows that all A arcs turn around regions of a single color, say black. The B arcs turn around the white regions.

A connected plane graph has one boundary walk per complementary disk on the sphere. Replacing the corners by the corresponding smoothing arcs gives a state circle for that walk, even if the walk revisits a vertex. Thus the black count equals a and the white count equals b. For a connected diagram without crossings these counts are one and one directly.

**Proposition 16.1 · Counting the regions.** For a connected alternating projection with n crossings and n greater than zero, a+b = n+2.

**Proof.** The projection graph has n four-valent vertices and hence 2n edges. Euler's formula on the sphere gives n−2n+a+b = 2. The checked calculation keeps the edge count explicit so that loops at graph vertices can be counted by their two incident half-edges.
-/

theorem knRegions (n e a b : Int)
    (h : 4*n = 2*e) (k : n-e+a+b = 2) :
    a+b = n+2 := by
  omega

/-!
## From reduction to adequacy

A loop of the A state graph at a crossing would make the opposite black sectors part of the same region. Join nearby points in those sectors by an embedded arc in the interior of the region and extend its ends to the crossing. The resulting simple closed curve exhibits a nugatory crossing. One may choose the arc by taking a simple path in the open region and trimming it at its two terminal visits to a sufficiently small crossing neighborhood. The identical argument with white in place of black excludes loops in the B graph. Both extreme coefficients therefore survive for a reduced alternating diagram.

**Theorem 16.2 · The crossing comparison.** A connected reduced alternating diagram with n crossings has Jones span n. Every connected diagram of the same oriented link has at least n crossings.

**Proof.** Adequacy realizes the two bounds M and m, whose difference is 4n by the region count. A different connected diagram with k crossings has span at most k in t. Since the normalized polynomial is invariant, both diagrams have the same span. For a knot every projection is connected. A disconnected projection would separate a link into two nonempty sublinks by a circle in the projection sphere and hence by a sphere in space, which is excluded for a nonsplit link. The formal comparison below is in A degrees.
-/

theorem knMinimal (n a b k : Int) (h : a+b = n+2)
    (bound : knUpper n a - knLower n b ≤ 4*k) :
    knUpper n a - knLower n b = 4*n ∧ n ≤ k := by
  unfold knUpper knLower at *
  omega

/-!
## A diagram to reconstruct

On three downward strands draw a positive crossing in positions one and two, then a negative crossing in positions two and three. Repeat the pair and close. The product of the two adjacent transpositions is a three-cycle and its square is still a three-cycle, giving a knot. A strand starting in position one encounters over, under, over and closes to position two. From there it encounters under, over, under and closes to position three. The remaining trip encounters over, under and closes back to position one. This is the usual figure-eight diagram.

**Exercise 16.3 · Check adequacy directly.** Count its all-A and all-B circles without coloring. Find the degree span.

**Solution.** In all A, the positive letters are vertical and the negative letters are both f. The stack ff produces one internal circle plus the two circles of its closure. Each f touches the internal circle and the outer paired circle, while the sites of the vertical letters each touch the first strand and another circle. No edge is a loop. In all B the same count uses ee and the separate third strand. Thus a = b = 3, both extrema survive and the span in A is sixteen. Four crossings are necessary.
-/

theorem knFigureEight :
    knUpper 4 3 = 8 ∧ knLower 4 3 = -8 ∧
    knUpper 4 3 - knLower 4 3 = 4*4 := by
  decide

/-!

**Exercise 16.4 · Comparing with the trefoil.** Could a diagram with only two crossings represent the positive trefoil? Use its actual polynomial to avoid any assumption about reduction.

**Solution.** The trefoil polynomial runs from degree one to degree four in t, so every connected projection must have at least three crossings. The two-strand positive presentation attains the bound. In this case we learn minimality directly from the computed coefficients.
-/

theorem knTrefoilMinimum (k : Nat) (h : 4-1 ≤ k) :
    3 ≤ k ∧ k ≠ 2 := by
  omega

/-!
# 17. Reading a braid one layer at a time

Fix n points in a disk, arranged in order on a diameter. A geometric braid is a motion of these points to the same set of points without collisions. Individual labels are allowed to change places. Draw the time coordinate downwards. The trajectories in the product of the disk and the time interval are strands, each meeting every horizontal slice once. We identify motions related by a deformation through such motions with endpoints fixed. Stacking motions gives multiplication. Reversing the motion supplies an inverse by shrinking the excursion out and back.

**Figure 17 · A three-strand relation.** Each picture exchanges the outer strands. Reading from the top, the crossing positions are 121 and 212.

Equivalently, this group is the fundamental group of the unordered configuration space of n points in the disk, based at the chosen set. The equivalence is almost the definition. A loop of configurations can be followed locally by labeling the points in disjoint small neighborhoods, and these labels continue uniquely from the starting set. If every point must return to its own place one obtains the pure braid group.

## The Artin generators

Project a generic motion onto the diameter. At each exceptional instant two points have the same projected position, and they are then adjacent in the projected ordering. The missing coordinate records which passes over. Write σᵢ for the positive interchange at positions i and i+1. Its inverse is the negative interchange. Between these instants the points remain ordered along the diameter. In a round disk the corresponding region of labeled positions with strict horizontal inequalities is convex, so these intervals carry no additional braid generators.

The Artin presentation theorem gives the defining relations for the group Bₙ. Distant generators commute when the indices differ by at least two. Consecutive generators X and Y satisfy XYX = YXY. We use completeness of this presentation as a topological input. Its geometry can be seen in the exceptional times of a generic deformation of motions. A double coincidence can be born or die in a canceling pair, independent interchanges can exchange times, and a triple projected coincidence exchanges the two three-letter spellings. There is no isolated kink in a strand monotone in time.

## What the endpoints can tell us

Forget over and under. Both signs of a letter then act by the same adjacent transposition. We index positions by natural numbers for the calculation, allowing any finite initial interval containing the indices used. Positions beyond the working interval stay fixed.
-/

def knSwap (i x : Nat) : Nat :=
  if x = i then i+1 else if x = i+1 then i else x

/-!

**Lemma 17.1 · Forgetting the heights.** An adjacent interchange is its own inverse on positions.

**Proof.** At the two distinguished indices the first application interchanges them and the second restores them. Outside this pair both applications do nothing. Thus deleting an inverse pair of letters preserves the endpoint action.
-/

theorem knSwapBack (i x : Nat) :
    knSwap i (knSwap i x) = x := by
  grind [knSwap]

/-!

**Proposition 17.2 · Endpoint braid relation.** Three successive swaps at positions i, i+1 and i have the same effect as the word with the two indices exchanged.

**Proof.** Both words exchange i and i+2 while fixing i+1 and every position outside the triple. Testing these possibilities suffices for all strands at once because the endpoint indexing of a braid is a function.
-/

theorem knSwapThree (i x : Nat) :
    knSwap i (knSwap (i+1) (knSwap i x)) =
    knSwap (i+1) (knSwap i (knSwap (i+1) x)) := by
  grind [knSwap]

/-!

**Exercise 17.3 · Two independent events.** Check commutation of the endpoint permutations for swaps on disjoint pairs. Explain why the index separation is essential.

**Solution.** A point in either pair is sent to another point in that same pair and the other interchange fixes both. Every other point stays fixed. For overlapping pairs starting at i and i+1, a point starting at i can end at i+2 or i+1 according to the order.
-/

theorem knSwapFar (i j x : Nat) (h : i+1 < j) :
    knSwap i (knSwap j x) = knSwap j (knSwap i x) := by
  grind [knSwap]

/-!
The endpoint map is surjective onto the symmetric group, since repeated neighboring swaps sort any ordering. Its kernel is the pure braid group. It loses information immediately on two strands. The square of a positive generator is pure, yet it has a nonzero integer attached to its word.

Give each positive letter weight one and each inverse weight minus one. Add along the word to obtain its exponent sum. The braid and distant commutation relations preserve this sum, and inverse pairs contribute zero. Hence it gives a homomorphism to the additive integers. With n at least two this is the universal abelian quotient. Indeed, if a generator X maps to x and its neighbor Y to y in an abelian group, the braid relation becomes x+y+x = y+x+y, forcing x = y. By stepping along all neighboring pairs, the homomorphism is determined by one value. Conversely any value defines a homomorphism by multiplying it by the exponent sum.

**Exercise 17.4 · A test for proposed integer gradings.** Suppose a grading assigns integers x and y to neighboring positive generators and extends additively to concatenation. Show that it respects the braid relation exactly when the two assigned integers agree. Give infinitely many pure braids detected by the usual grading.

**Solution.** Cancel one copy of x and one copy of y from the relation. For the usual assignment of one to each letter, the even powers of a fixed generator have trivial endpoint action and mutually distinct even sums. This also exhibits why imposing a square relation on the braid generators would discard essential information.
-/

theorem knAbelian (x y : Int) :
    (x+y+x = y+x+y ↔ x = y) ∧ (2*x = 2*y ↔ x = y) := by
  omega

/-!
# 18. Closing a braid and changing its index

Close a braid by joining the bottom positions to the corresponding top positions outside the braid box with disjoint arcs. Orient the strands downwards and continue around the closing arcs. The number of link components equals the number of cycles of the endpoint permutation, counting fixed points. Following a component from its top position takes us through the permutation once before the next return to the top. This explains why a braid on many strands can close to a knot.

A second description identifies the initial and final copies of the disk. The result is a closed braid inside a solid torus. Embed that torus as the standard unknotted solid torus in three-space. Moving the cutting disk around the torus changes the open word while leaving the closed picture intact.

## Two theorems about presenting links

Alexander's theorem states that every oriented link is isotopic to a closed braid for some index n. One geometric idea behind the theorem is to choose an axis disjoint from a diagram and try to arrange positive angular motion along every strand. Short arcs that run backwards can be replaced by longer forward arcs lifted past the rest of the diagram, after subdivision to control the crossing information. The choices are far from unique. We take the existence theorem as input.

Markov's theorem provides the equivalence relation required by this nonuniqueness. Oriented isotopy of closures is generated by equality of braids, conjugation within a braid group, and stabilization or its inverse. To stabilize a word β on n strands, add a trivial last strand and append one crossing σₙ of either sign between the last two positions. The new index is n+1. A free extra strand without that crossing would add a new split component. With the crossing, the closing arc runs out around the new position and returns, forming a removable kink. The sufficiency of these moves follows from these pictures and the cutting-disk description. Their necessity is the substantial part of the theorem.

## Cyclicity before stabilization

Let T be an evaluation of closed products at a fixed index. The rule T(xy) = T(yx) expresses the freedom to change the cut. In any monoid this rule implies invariance under conjugation by a unit. Abstractly we require just associativity and one cancellation in the following check.
-/

def knCyclic {S R : Type} (mul : S → S → S) (T : S → R) :=
  ∀ x y, T (mul x y) = T (mul y x)

/-!

**Lemma 18.1 · A fixed cut gives a conjugation test.** If cyclicity holds, a piece followed in the closure by its inverse can be erased after moving the cut, even if the two pieces were initially at opposite ends.

**Proof.** Read the last piece first and cancel its product with the first. For braid words the exponent sum simultaneously loses the pair of opposite contributions. This is why the writhe correction preserves cyclicity of the bracket evaluation.
-/

theorem knCutPrinciple {S R : Type} (mul : S → S → S)
    (T : S → R) (assoc : ∀ x y z,
      mul (mul x y) z = mul x (mul y z))
    (cyc : knCyclic mul T) (a b z one : S)
    (cancel : mul b a = one) (unit : mul one z = z) :
    T (mul (mul a z) b) = T z := by
  rw [cyc, ← assoc, cancel, unit]

/-!
## A family of traces

Let Tₙ be normalized closure of the raw bracket on n strands, so T₁ of the identity is one. Write j for adjoining a free last strand and eₙ for pairing the last two positions. Closing j(x) gives the old closure with a circle, hence Tₙ₊₁ of j(x) equals δ times Tₙ of x. Closing j(x)eₙ lets the new strand return into the last old strand without creating an extra circle, hence Tₙ₊₁ of this product equals Tₙ of x. These formulas can be proved first on crossingless diagrams by tracing arcs and then extended by linearity.

**Proposition 18.2 · Stabilization factors.** For the positive and negative braid stabilizations the two trace identities give the two curl operators.

**Proof.** The positive letter has vertical coefficient A and paired coefficient A⁻¹. The new trace is therefore A times the loop multiple plus A⁻¹ times the old value. With the coefficients interchanged we get the negative curl. The pair of degree identities follows from the twist calculation.
-/

theorem knStabilize (p : KnSeries) (n : Int) :
    knShift 1 (knLoop p) n + knShift (-1) p n = -p (n-3) ∧
    knShift (-1) (knLoop p) n + knShift 1 p n = -p (n+3) := by
  rw [Int.add_comm (knShift (-1) (knLoop p) n)]
  exact knCurlRule p n

/-!

**Exercise 18.3 · Construct a Markov invariant.** Given braid evaluations with cyclicity and the preceding stabilization laws, normalize by the exponent sum. Show that either stabilization leaves the result unchanged.

**Solution.** In the standard closure the exterior arcs have no crossings. Its writhe is exactly the exponent sum. Under positive stabilization that sum increases by one, under negative it decreases by one. Apply the two corrections from Chapter 10. Cyclicity gives the other Markov move, so the resulting value depends only on the oriented link.
-/

theorem knBothStabilizations (w : Int) (p : KnSeries) :
    knNormalize (w+1) (knPlus p) =
    knNormalize (w-1) (knMinus p) := by
  rw [knPayPositive, knPayNegative]

/-!

**Exercise 18.4 · Try a linear correction on the exponent itself.** Could a nonconstant expression ax+bn in the exponent sum x and strand count n survive both stabilizations?

**Solution.** Positive stabilization changes this integer by a+b. Negative stabilization changes it by −a+b. Requiring both changes to vanish forces both coefficients to be zero. In particular the single quantity x−n, which survives one sign, is insufficient here.
-/

theorem knLinearFailure (a b : Int)
    (hp : a+b = 0) (hm : -a+b = 0) :
    a = 0 ∧ b = 0 := by
  omega

/-!
# 19. The Burau representation on a row of colors

Instead of expanding a braid crossing into smoothings, attach an element of the Laurent polynomial ring in t to each incoming strand. At a positive crossing with input pair (x,y), leave the overpassing color x unchanged as it travels to the right. Send the underpassing color to (1−t)x+ty on the left. All other colors pass straight through. The rule interpolates algebraically between copying the overpass and exchanging the colors.

This is one convention for the unreduced Burau representation. The two output coordinates form a column obtained by multiplying the input column by the matrix with first row (1−t,t) and second row (1,0). When a braid word is read from top to bottom, the first block acts first, so the composite column matrix has that first block on the right. One can equivalently define the representation on the abstract Artin generators with ordinary matrix multiplication and read a matrix word from right to left. The braid relations are unchanged on reversing their order. We will specify a block action rather than rely on an implicit matrix order.

## Inverting the color rule

Let B(x,y) denote the new color x+t(y−x). The two outputs are B(x,y) and x. From outputs u and v recover x as v and y as v+t⁻¹(u−v). The determinant of the block is −t, a unit in the Laurent ring. This explains why the negative crossing is defined over the same ring. At t equal to one the block is the ordinary swap, recovering the endpoint representation.

For the formal check, put t = A⁻⁴ and use coefficient functions. Distinct integral powers of t remain distinct powers of A, so this substitution is injective on Laurent polynomials. Arbitrary coefficient inputs are allowed. The new and inverse color rules need just one translation each.
-/

def knMix (x y : KnSeries) : KnSeries :=
  fun n => x n + (y (n+4) - x (n+4))

def knUnmix (u v : KnSeries) : KnSeries :=
  fun n => v n + (u (n-4) - v (n-4))

/-!

**Lemma 19.1 · An inverse in both directions.** The second input can be recovered from the two outputs, and decoding arbitrary outputs gives inputs with precisely the stated new first color.

**Proof.** In one composition the inner shift adds four after subtracting four. In the other it subtracts four after adding four. The two copies of the unchanged color cancel, leaving the desired input coefficient.
-/

theorem knDecoding (x y : KnSeries) :
    knUnmix (knMix x y) x = y ∧ knMix y (knUnmix x y) = x := by
  constructor
  · funext n
    simp only [knUnmix, knMix]
    rw [show n-4+4 = n by omega]
    omega
  · funext n
    simp only [knUnmix, knMix]
    rw [show n+4-4 = n by omega]
    omega

/-!
## Three strands and a distributive law

Let X and Y act on the first and last adjacent pairs of a triple. The sequence X,Y,X on (x,y,z) gives first (B(x,y),x,z), then (B(x,y),B(x,z),x), and finally (B(B(x,y),B(x,z)),B(x,y),x). The sequence Y,X,Y ends at (B(x,B(y,z)),B(x,y),x). Thus the entire local braid equation is a single identity in the first coordinate. Distant blocks already commute because they touch disjoint coordinates.

**Proposition 19.2 · Burau braid equation.** Mixing distributes over another mixing with the same initial color in the displayed sense.

**Proof.** Both expressions expand to (1−t)x+t(1−t)y+t²z. The verification below expands each coefficient at the three relevant positions. Together with invertibility this proves that the block matrices satisfy the Artin presentation.
-/

theorem knBurauBraid (x y z : KnSeries) :
    knMix (knMix x y) (knMix x z) =
    knMix x (knMix y z) := by
  funext n
  simp only [knMix]
  omega

/-!
## Removing a fixed direction

Each block fixes every column whose entries all agree. For n strands these columns form a free rank-one submodule. The quotient is free of rank n−1. Indeed send a column to its list of consecutive differences. The kernel is the constant submodule, and any desired list of differences can be realized by choosing the final entry zero and adding differences backwards. Since the action preserves the kernel, it induces the reduced representation in this quotient convention.

**Exercise 19.3 · Test the constant direction.** Show that equal input colors give equal output colors. Compute the induced action on a two-strand difference x−y.

**Solution.** The output difference is B(x,y)−x = −t(x−y). The constant direction is fixed, and the reduced action on two strands is multiplication by −t. This scalar will suggest a quadratic relation for the full matrix.
-/

theorem knReduced (x y : KnSeries) :
    knMix x x = x ∧
    ∀ n, knMix x y n - x n = -(x (n+4)-y (n+4)) := by
  constructor
  · funext n
    simp [knMix]
  · intro n
    unfold knMix
    omega

/-!

**Exercise 19.4 · Translating the entire column.** Check directly that adding a common color to every strand changes no output differences.

**Solution.** Adding h to both arguments cancels it inside y−x and retains it once in the initial x. Untouched positions also translate by h. The calculation verifies that an output in difference coordinates is independent of which lift of the input differences was chosen.
-/

theorem knTranslate (x y h : KnSeries) :
    knMix (fun i => x i + h i) (fun i => y i + h i) =
      fun i => knMix x y i + h i := by
  funext n
  simp only [knMix]
  omega

/-!
A representation can satisfy the braid relations and still identify distinct braids. In particular, Bigelow's nonfaithfulness theorem for five strands, together with extension by unused strands, rules out general faithfulness of the Burau representation from five strands onward. The matrix verification above concerns the well-definedness of the action. Deciding whether a given action is faithful is a separate problem.
-/

/-!
# 20. Two routes to a Hecke relation

The bracket turns a braid into a combination of planar diagrams. Burau turns it into a matrix. One can compare these constructions before closing a single braid. Choose q = A² and t = q⁻² as before. Rescale the positive bracket crossing X by A and the positive Burau block B by q. We will see the very same quadratic polynomial in these two settings.

## A quotient of the braid algebra

Work over the Laurent ring in q with integer coefficients. The type A Hecke algebra on n strands is generated by elements gᵢ satisfying the braid and distant commutation relations along with

(gᵢ−q·1)(gᵢ+q⁻¹·1) = 0.

Equivalently gᵢ² = (q−q⁻¹)gᵢ + 1. In particular each gᵢ is invertible with inverse gᵢ−(q−q⁻¹)·1. We may therefore regard the algebra as the group algebra of the braid group modulo the ideal generated by these quadratic relations. Any family of operators satisfying them and the braid relations defines an action by passing to the quotient. At q equal to one the extra relation says that generators are involutions, giving the usual symmetric group algebra presentation.

Multiplying all positive braid generators in a representation by a common scalar unit preserves the braid relations. Both sides of each relation contain the same number of letters. Negative letters must be rescaled by the reciprocal unit. For a general word the total change is the unit raised to the exponent sum.

## The paired shape gives a root

On planar diagrams put g = AX = q·1+e. Since δ = −q−q⁻¹ and e² = δe, the product (g−q·1)(g+q⁻¹·1) becomes e times e+(q+q⁻¹)·1 and vanishes. The rescaled generator has coefficients over the smaller q ring. On a diagram with the local pairing e already present one gets ge = −q⁻¹e. This can be read as a scalar calculation at each degree of an arbitrary paired coefficient.
-/

def knGPaired (p : KnSeries) : KnSeries :=
  fun n => knShift 2 p n + knLoop p n

/-!

**Lemma 20.1 · The paired direction.** Left multiplication by the rescaled generator acts by −q⁻¹ on the paired direction.

**Proof.** In the sum of q times the old term and its loop multiple, the q term cancels. Only the negative reciprocal term remains. No decomposition into eigenvectors is required.
-/

theorem knGRoot (p : KnSeries) :
    knGPaired p = fun n => -p (n+2) := by
  funext n
  unfold knGPaired knShift knLoop
  omega

/-!

**Proposition 20.2 · The local inverse.** In the planar model g has inverse q⁻¹·1+e. The paired coefficient in the product is zero at every Laurent degree.

**Proof.** The vertical coefficients multiply to one. After picking a paired term at least once, the contributions to its coefficient are q, q⁻¹ and δ. Their sum vanishes by the loop rule. This also verifies directly the formula for the inverse in the chosen Hecke convention.
-/

theorem knGInverse (p : KnSeries) (n : Int) :
    knShift 2 (knShift (-2) p) n = p n ∧
    knGPaired p n + knShift (-2) p n = 0 := by
  rw [knGRoot]
  simp only [knShift]
  rw [show n-2 - -2 = n by omega, show n - -2 = n+2 by omega]
  omega

/-!
## The matrix route

The Burau block satisfies B² = (1−t)B+t·1. One proof is to apply B−1, meaning here the matrix B minus the identity, and observe that its output lies in the kernel of B+t·1. To avoid ambiguity we check the expanded equation on both coordinates. Positions outside the block are fixed and satisfy the same identity automatically.

**Exercise 20.3 · Verify the unscaled matrix relation.** Compute the result of applying the Burau transformation twice to (x,y). Show that both entries agree with the indicated linear combination of the original and once-transformed entries.

**Solution.** Write u for B's first output x+t(y−x). The next pair is (u+t(x−u),u). Its first coordinate is (1−t)u+tx and its second is (1−t)x+ty, as claimed.
-/

theorem knBurauQuadratic (x y : KnSeries) (n : Int) :
    let u := knMix x y
    knMix u x n = u n - u (n+4) + x (n+4) ∧
    u n = x n - x (n+4) + y (n+4) := by
  simp only [knMix]
  omega

/-!
Now put g = qB. Multiplying the identity by q² gives g² = q(1−t)g+q²t·1. Since t = q⁻², these coefficients become q−q⁻¹ and one. The checked operator below writes the two components of g in A degrees, so the rescaling shifts by two. The same substitution that tested the Burau identity tests the Hecke identity on arbitrary Laurent coefficients.
-/

def knGBurau (x y : KnSeries) : KnPair :=
  (knShift 2 (knMix x y),knShift 2 x)

/-!

**Exercise 20.4 · Identify the Hecke normalization.** Check the rescaled identity g² = (q−q⁻¹)g+1 coefficient by coefficient in the two positions.

**Solution.** Set u and v equal to the two entries after one application. The first coordinate after the next application is u at n−2 plus v−u at n+2. But v at n+2 is the original first entry at n. For the second coordinate, expand u at n and recover v at n−2 minus v at n+2 plus the original second entry at n.
-/

theorem knBurauHecke (x y : KnSeries) (n : Int) :
    let z := knGBurau x y
    let w := knGBurau z.1 z.2
    w.1 n = z.1 (n-2)-z.1 (n+2)+x n ∧
    w.2 n = z.2 (n-2)-z.2 (n+2)+y n := by
  simp only [knGBurau, knShift, knMix]
  rw [show n-2+4 = n+2 by omega,
      show n+2-2 = n by omega,
      show n-2-2+4 = n by omega]
  omega

/-!
The common algebra organizes the comparison. Its generators have a geometric interpretation as rescaled crossings, and their differences from q times the identity are the paired diagrams in the bracket construction. Those diagrams also satisfy relations such as efe = e from Chapter 9. The next step is to study systematically the algebra singled out by the planar relations, and the traces that make its open diagrams into link invariants.
-/

/-!
# 21. What remains after resolving a tangle?

Resolving every crossing of a closed link leaves circles. Resolving a piece of a link leaves circles and a record of how the loose ends are connected. We now keep that record instead of immediately closing the piece. This gives an algebra in which a calculation on a small part can be reused in many larger knots.

## Boundary data

Chapter 5 read a tangle from the top row down. For morphisms we now use inputs below and outputs above, so the composite xy still stacks x above y and acts on the lower input by y first. The diagrams themselves stay fixed. In the positive crossing of Chapter 6 the diagonal from upper left to lower right still passes over. Read upwards, the left input goes under the right input. Reversing both arrows on this crossing preserves its sign.

Fix a rectangle with n marked points at the bottom and m at the top. Draw disjoint arcs inside joining the marked points in pairs, each point used once. Closed circles are temporarily allowed. Two such drawings are identified by planar isotopy fixing the boundary. Reduce every contractible circle to a scalar δ, including the very last one. For the bracket take δ = −A² − A⁻². We use rational functions of the indeterminate A as scalars until a specialization is indicated. The empty diagram evaluates to one. In particular our closed evaluation of an unknot is δ. To recover the bracket convention of the earlier chapters for a nonempty uncolored link, divide this closed evaluation by δ at the generic parameter.

The space of diagrams from n to m is by definition free on the circle-free drawings up to isotopy. If n plus m is odd there are no such drawings. Compose by stacking, matching the top of the first drawing to the bottom of the second. Send any internal loops to factors of δ. Composition is associative because in a three-layer stack one can first follow every strand to determine the outer pairing and then count components missing the boundary. A component already closed in an intermediate stack remains closed and meets no further strand. This proves that either order accounts for every deleted component exactly once. The vertical strands form identity morphisms. Putting rectangles side by side gives a tensor product, adding the numbers of boundary points.

## A basis counted by balanced words

Traverse the marked points in order around the rectangle, starting at one fixed corner. Write an opening symbol at the first endpoint of any arc and a closing symbol at the second. In every initial segment there are at least as many openings as closings, and in the whole word the numbers agree. In a noncrossing pairing a closing symbol must match the most recent unmatched opening. Otherwise an intervening unmatched opening would have to cross that arc to close later. Conversely the last-in first-out rule realizes every balanced word by disjoint arcs. The innermost arcs are unique up to isotopy, and removing these arcs successively proves uniqueness of the drawing.

For 2n endpoints let C(n) count such words. In a nonempty word the first arc encloses 2i endpoints for some i from zero to n minus one. The two regions it cuts off can be matched independently. Thus C(0) = 1 and C(n) is the sum of C(i)C(n−1−i) over those i. This is the Catalan recurrence.

To test a word use true for an opening and false for a closing. The state records the number of unmatched openings. An illegal closing produces no state, which is different from a valid return to zero.
-/

def ribRead : Nat → List Bool → Option Nat
  | h, [] => some h
  | h, true :: w => ribRead (h+1) w
  | 0, false :: _ => none
  | h+1, false :: w => ribRead h w

def RibBalanced (w : List Bool) := ribRead 0 w = some 0

/-!

**Lemma 21.1 · An innermost arc.** Removing an adjacent opening and closing at the start of a word does not change the final state, whatever the initial height.

**Proof.** The opening raises the height by one, so the closing is legal. It lowers the height to the original value before processing the remaining word.
-/

theorem ribShortArc (h : Nat) (w : List Bool) :
    ribRead h (true :: false :: w) = ribRead h w := by
  rfl

/-!

**Proposition 21.2 · Joining two traversals.** Reading a concatenation from a given height agrees with reading the first word and, if successful, continuing with the second from the returned height.

**Proof.** Induct on the first word with the height allowed to vary. An empty first word returns the given height. An opening passes the problem to the tail at one higher. For a closing, zero height makes both runs fail immediately and a positive height gives the tail at one lower.
-/

theorem ribReadAppend (u v : List Bool) (h : Nat) :
    ribRead h (u ++ v) =
      (ribRead h u).bind (fun k => ribRead k v) := by
  induction u generalizing h with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | true => exact ih (h+1)
    | false =>
      cases h with
      | zero => rfl
      | succ k => exact ih k

/-!

**Exercise 21.3 · Juxtaposing balanced intervals.** If two consecutive intervals of endpoints each admit a matching recorded by a balanced word, show that the concatenated word is balanced.

**Solution.** The first traversal returns height zero. The second thus begins with precisely the initial height used in its own balance test. Apply the composition law.
-/

theorem ribConcat (u v : List Bool)
    (a : RibBalanced u) (b : RibBalanced v) :
    RibBalanced (u ++ v) := by
  unfold RibBalanced at *
  rw [ribReadAppend,a]
  exact b

/-!

**Exercise 21.4 · Four endpoints.** Classify the balanced words of length four. Which tempting third pairing of four points around a disk is missing?

**Solution.** The words are two successive arcs and one arc enclosing another. Pairing each point to the opposite one would force an intersection. The finite test below checks all choices of the four symbols.
-/

theorem ribFour (a b c d : Bool) :
    RibBalanced [a,b,c,d] ↔
      [a,b,c,d] = [true,false,true,false] ∨
      [a,b,c,d] = [true,true,false,false] := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    unfold RibBalanced <;> decide

/-!
# 22. The Temperley–Lieb algebra

The endomorphisms of n points form the diagram algebra TL(n). Multiplication xy means stack x above y, so y acts first on inputs from below. Let eᵢ connect points i and i plus one to one another at both levels, with every other strand vertical. We call a turn joining two points of a single level a turnback. The top one in this diagram is a cup, the bottom one a cap.

**Figure 22 · A loop in the middle.** Joining two paired diagrams creates a closed component between the four outside endpoints. Removing it contributes the circle factor.

Stacking eᵢ on itself gives one closed circle and the original matching, hence eᵢ² = δeᵢ. Two generators with indices differing by at least two have disjoint active positions and commute. For three consecutive positions one has

eᵢ eᵢ₊₁ eᵢ = eᵢ,     eᵢ₊₁ eᵢ eᵢ₊₁ = eᵢ₊₁.

Follow the strand entering at the sole unpaired position of the bottom diagram. It passes through both turns of the middle diagram and reaches the corresponding unpaired top position. The outer cup and cap remain and there is no closed component. Reflection gives the second identity. We use the diagram model throughout, so there is no need to assume that a list of relations presents an abstract algebra faithfully.

## The five diagrams at three points

Write e and f for the two generators. The identity has three through strands. Every other drawing has one through strand. The bottom cap can occupy positions one and two or positions two and three. The through strand would be trapped if the cap joined positions one and three. The same two choices occur independently at the top. Thus the basis is 1,e,f,ef,fe. In particular ef differs from fe, even though their closed evaluations agree.

Represent a one-through diagram by a pair of bits giving its top and bottom turnback positions, false for left and true for right. The product of two such diagrams keeps the outside positions and contributes a loop exactly when the adjacent positions coincide. We retain the loop count separately as a natural number. This avoids drawing conclusions from accidental equalities after a scalar specialization.
-/

structure RibThree where
  top : Bool
  bot : Bool
  loops : Nat
  deriving DecidableEq

def ribJoin (p q : RibThree) : RibThree :=
  ⟨p.top,q.bot,p.loops+q.loops+(if p.bot = q.top then 1 else 0)⟩

def ribTurn (i : Bool) : RibThree := ⟨i,i,0⟩

/-!

**Proposition 22.1 · Counting both seams.** The product of the one-through records is associative, including the count of circles removed.

**Proof.** The outside positions are those of the top and bottom inputs. Both groupings add the three initial counts and the indicators of the same two matching seams. The first multiplication cannot change a position later used at the other seam.
-/

theorem ribJoinAssoc (p q r : RibThree) :
    ribJoin (ribJoin p q) r = ribJoin p (ribJoin q r) := by
  simp only [ribJoin, RibThree.mk.injEq]
  exact ⟨trivial,trivial,by ac_rfl⟩

/-!

**Lemma 22.2 · One circle and no circles.** The square of a generator has the same boundary data and one new circle. In a three-letter alternating product beginning and ending with that generator there are no new circles and the original generator returns.

**Proof.** In the square the middle positions agree. In the alternating word both seams compare opposite positions. The outside pair in both cases is the original equal pair.
-/

theorem ribSeams (i : Bool) :
    ribJoin (ribTurn i) (ribTurn i) = ⟨i,i,1⟩ ∧
    ribJoin (ribTurn i) (ribJoin (ribTurn (!i)) (ribTurn i)) =
      ribTurn i := by
  cases i <;> decide

/-!

**Exercise 22.3 · A noncommuting pair.** Show that products of the two different generators in opposite orders have different top data and therefore different records.

**Solution.** The first factor always supplies the top position. Opposite orders put different generators at the top. Equal records would give equal first positions.
-/

theorem ribDistinct :
    (ribJoin (ribTurn false) (ribTurn true)).top ≠
      (ribJoin (ribTurn true) (ribTurn false)).top ∧
    ribJoin (ribTurn false) (ribTurn true) ≠
      ribJoin (ribTurn true) (ribTurn false) := by
  decide

/-!
## A filtration by through strands

In a product, every through strand of the result must traverse both factors and no two can use the same strand in either factor. Thus the through count cannot exceed either input count. The span of diagrams with at most a prescribed number of through strands is a two-sided ideal. The quotient by all diagrams with fewer than n through strands has dimension one. Indeed a planar matching with every strand going through must preserve order, hence is the identity.

**Exercise 22.4 · Closure of the small ideal.** In the three-point records, show that every product can be obtained by choosing a left generator for the top position and a right generator for the bottom, with suitable accumulated circles. In particular factor every bare one-through record into two generators with a possible special case for equal positions.

**Solution.** For opposite outside positions multiply their corresponding generators. The seam contributes no circle. When they agree the bare diagram is the generator itself, since multiplying it by itself would add a circle. A general product first determines those same outside positions and keeps the indicated number of circles separately.
-/

theorem ribFactorThree (i j : Bool) :
    (⟨i,j,0⟩ : RibThree) = if i = j then ribTurn i
      else ribJoin (ribTurn i) (ribTurn j) := by
  cases i <;> cases j <;> decide

/-!
# 23. A crossing from two diagrams

The relation between the two parameters in the bracket can be deduced from a local design problem. Suppose every positive crossing acts by a·1 + b e and a negative crossing by b·1 + a e. Treat a and b as central scalars. Which choices are compatible with moving the strands? We work first in a field with ab nonzero, then interpret the polynomial equations over a Laurent ring. The linear independence of the bare diagrams will let us read equations on scalars from equations on tangles.

## Multiplication in a two-dimensional algebra

In the basis 1,e the product of (a,b) and (c,d) is (ac,ad+bc+δbd). The two entries are easy to confuse when closing diagrams. They are coefficients of two distinct matchings, before any closure. The second includes exactly one contribution from a closed interior circle. We use this multiplication over the integers for identities valid without division. Later the very same formula serves for generic scalars.
-/

def ribPair (δ : Int) (p q : Int × Int) : Int × Int :=
  (p.1*q.1,p.1*q.2+p.2*q.1+δ*(p.2*q.2))

/-!

**Lemma 23.1 · The inverse test.** A two-crossing cancellation with exchanged weights gives the straight diagram exactly if ab = 1 and a² + b² + δab = 0.

**Proof.** Among four resolutions, choosing the identity twice is the sole way to leave both strands through. Choosing one smoothing contributes a² or b² to the second diagram, and choosing both creates the extra circle with weight δab. Match coefficients. Reversing the two crossings gives the same result by commutativity of the two-dimensional algebra.
-/

theorem ribInverseTest (a b δ : Int) :
    ribPair δ (a,b) (b,a) = (1,0) ↔
      a*b = 1 ∧ a*a+b*b+δ*(a*b) = 0 := by
  simp only [ribPair, Prod.mk.injEq, Int.mul_comm b a]

/-!
## The adjacent relation

Put e = eᵢ and f = eᵢ₊₁. The expansion of (a + b e)(a + b f)(a + b e) has eight terms. The straight term is a³. The three single choices give a²b(2e + f). The three double choices give ab²(ef + fe + δe), and the last gives b³e because efe = e. Exchanging the letters gives the other side. The terms involving both letters therefore drop out of the difference.

**Proposition 23.2 · The braid defect.** The coefficient of e in the first product minus its coefficient in the exchanged product is b(a² + b² + δab). The coefficient of f is its negative. Thus the two-crossing equations imply the adjacent braid relation.

**Proof.** Subtract the shared single choice from the two choices of e. Factor b from the surviving single, double and triple terms. The calculation below writes all coefficients as ordered products, so the use of central scalars is visible. Since e and f are distinct and the remaining coefficients agree, vanishing of this quantity suffices. Distant crossings commute by disjoint support.
-/

theorem ribBraidDefect (a b δ : Int) :
    a*a*b+a*a*b+a*b*b*δ+b*b*b-a*a*b =
      b*(a*a+b*b+δ*(a*b)) := by
  have h : a*b*b*δ = b*(δ*(a*b)) := by ac_rfl
  have g : b*b*b = b*(b*b) := by ac_rfl
  have k : a*a*b = b*(a*a) := by ac_rfl
  rw [Int.mul_add, Int.mul_add, h, g, k]
  omega

/-!
The first equation allows us to set a = A and b = A⁻¹. The second forces δ = −A²−A⁻². Conversely this choice gives invertible operators on every number of strands. Sending a braid word to its product therefore defines an algebra homomorphism from the braid group algebra. At generic A it reaches each turn generator because eᵢ = A(σᵢ − A·1). This recovers the local quotient from Chapter 20 in the matching model.

## Two sectors of a crossing

Evaluation at e = 0 and at e = δ defines a pair of characters. The former ignores every turn and the latter measures what happens on the image of a turn. In particular multiplying by e on the right reads off the second character. This statement uses no splitting assumption.

**Exercise 23.3 · A character by stacking.** Show that right multiplication of a pair (a,b) by the turn is (0,a+δb). Deduce the value of a positive braid on that sector.

**Solution.** The identity contributes a copies of the turn. Its other copy has coefficient b and acquires a circle. At the bracket parameters the scalar is A + A⁻¹δ = −A⁻³, the inverse of the positive curl value. A crossing acting on a turn is a different picture from a closure with one straight strand bent around.
-/

theorem ribOnTurn (δ a b : Int) :
    ribPair δ (a,b) (0,1) = (0,a+δ*b) := by
  simp [ribPair]

/-!

**Exercise 23.4 · A repeated eigenvalue.** Determine the kernel of simultaneous evaluation at 0 and δ when δ vanishes. Does this force the turn itself to vanish?

**Solution.** Both evaluations return a, so the common kernel consists of all multiples of the turn. That diagram is still a basis vector in the matching algebra. Its square is zero. Multiplication by A·1 + A⁻¹e now has a repeated eigenvalue but on the regular module its difference from A·1 sends 1 to a nonzero vector and has square zero. For generic nonzero δ the two characters separate elements by subtraction. This degeneration warns against using a diagonal basis indiscriminately after specialization.
-/

theorem ribNilpotent :
    (∀ b : Int, ribPair 0 (0,b) (0,b) = (0,0)) ∧
    ((0,1) : Int × Int) ≠ (0,0) := by
  constructor
  · intro b
    simp [ribPair]
  · decide

/-!
# 24. Closing the tower

There are two useful conventions for the bracket. For ordinary nonempty links we assigned value 1 to an unknot. In the matching category a single free circle evaluates to δ, since it multiplies any disjoint diagram by δ and the empty diagram has value 1. We call the latter evaluation unnormalized. On nonempty closed links it is exactly δ times the former. We will keep the empty diagram visible until the final conversion to a link polynomial.

**Figure 24 · Closing the identity.** Connecting each strand to itself gives two circles. Connecting the ends of the paired diagram gives one circle.

## The trace before division

Let tₙ(x) be the unnormalized evaluation of the closure of x, joining corresponding top and bottom endpoints by nested exterior arcs. Thus t₀(1) = 1, tₙ(1) = δⁿ and t₂(e) = δ. Each bare diagram has a value given by an integer number of circles, regardless of whether any strands go through. Extend by linearity. Equivalently, draw the diagram on a cylinder with the horizontal edges identified and then evaluate every component as a circle, forgetting whether it winds around the cylinder.

For a one-through diagram on three positions, identical top and bottom turn positions give two circles. Unequal positions give a single circle, as the closing arcs join the two turns to the through strand. Add the circles already removed. This is a convenient test of the trace law because the matching records themselves are noncommutative.
-/

def ribClosedThree (p : RibThree) : Nat :=
  p.loops + 1 + (if p.top = p.bot then 1 else 0)

/-!

**Proposition 24.1 · Cyclicity.** For arbitrary endomorphisms on n positions, tₙ(xy) = tₙ(yx). In the three-position records even the number of circles agrees before specializing δ.

**Proof.** Form the two seam identifications simultaneously on a cylinder. Cutting just above x or just above y displays the two products. Every endpoint belongs to the same cycle in either decomposition. Some cycles are counted at an intermediate seam and the rest at the final seam, with the same total. In three positions the two possible matching equalities across the cuts simply exchange roles. Extend the count to linear combinations by bilinearity.
-/

theorem ribCyclicThree (p q : RibThree) :
    ribClosedThree (ribJoin p q) =
      ribClosedThree (ribJoin q p) := by
  simp only [ribClosedThree, ribJoin]
  simp only [eq_comm]
  ac_rfl

def ribClosePair (δ : Int) (p : Int × Int) : Int :=
  p.1*(δ*δ)+p.2*δ

/-!
## The last strand

Write ι(x) for x with a straight strand added on the right. The inclusion is compatible with products since the added strand never forms a circle at an internal seam. There are two trace laws for ι. The second removes an entire extra strand at the price of inserting a turn. It gives a recursion for evaluating words containing a single last generator.

**Lemma 24.2 · Last-strand rules.** One has tₙ₊₁(ι(x)) = δtₙ(x), and for n positive, tₙ₊₁(ι(x)eₙ) = tₙ(x). In particular closing a two-strand pair gives δ times the linear combination aδ + b.

**Proof.** The added vertical strand closes to a disjoint circle. With a turn below it, follow the arc that would have closed the nth strand. It takes a detour through the new vertical strand and both halves of the turn before returning to its old destination. Erasing the detour changes no component. On two strands the two counts are two circles and one, giving the displayed factorization.
-/

theorem ribLastRules (a b δ : Int) :
    ribClosePair δ (a,b) = (a*δ+b)*δ := by
  simp only [ribClosePair, Int.add_mul, Int.mul_assoc]

/-!
A trace normalized to give the identity value one is τₙ = δ⁻ⁿ tₙ whenever δ is invertible. It has τₙ₊₁(ι(x)) = τₙ(x) and τₙ₊₁(ι(x)eₙ) = δ⁻¹τₙ(x). This is useful for towers of algebras. The normalized unknot convention for a nonempty link instead divides the unnormalized value by δ just once, independently of the braid index.

## Passage through Markov moves

Let B(β) denote the matching expansion of a braid and w the signed exponent sum. For a positive stabilization the two trace rules give the multiplier Aδ + A⁻¹ = −A³. For a negative stabilization they give A⁻¹δ + A = −A⁻³. In particular these multipliers are inverse even before dividing by δ. The next calculation uses integer scalars u and v as a formal pair of inverse weights and records the cancellation that is needed in any commutative coefficient field.

**Exercise 24.3 · Remove the extra smoothing.** Assuming uv = 1 and δ = −u²−v², simplify uδ + v. Explain why the term v disappears.

**Solution.** Distribute u and use uv² = v on the second summand. This is the local compensation between the contribution with a detached circle and the contribution with the detour. Interchanging u and v gives the negative multiplier.
-/

theorem ribStabilization (u v : Int) (h : u*v = 1) :
    u*(-(u*u)-v*v)+v = -(u*(u*u)) := by
  rw [Int.mul_sub, Int.mul_neg, ← Int.mul_assoc u v, h]
  omega

/-!

**Exercise 24.4 · A normalization independent of strand count.** Establish that δ⁻¹(−A³)⁻ʷ tₙ(B(β)) is unchanged by both stabilizations and conjugation.

**Solution.** Cyclicity moves a conjugator next to its inverse and the exponent sum is additive. For stabilization by sign s, the new trace acquires (−A³)ˢ and the correction changes by (−A³)⁻ˢ. The exponent identity below allows any accumulated framing exponent r. Markov's theorem from the first part now supplies an invariant of the closed oriented braid. If δ is later set to zero, perform the division first in the Laurent ring. Every nonempty state has a circle and hence already supplies a factor δ.
-/

theorem ribFramingCancel (r w s : Int) :
    r+s-(w+s) = r-w := by omega

/-!
# 25. Partial closure and invisible diagrams

Close just the rightmost strand of a diagram on n positions. The result Eₙ(x) lives on n−1 positions. It still remembers interactions with the remaining strands, so it is more informative than the full trace. In particular it is possible to learn a scalar by closing a single strand of a projector, without expanding all the diagrams in its support.

## Can the closure move?

View x as a rectangle with an exterior path from the last top point to the last bottom point. For diagrams a,b on the first n−1 positions, the bands carrying ι(a) and ι(b) may be pulled outside that rectangle. The added verticals just lengthen the path. This argument proves a bimodule law, which is weaker than multiplicativity and precisely adapted to induction.

**Proposition 25.1 · A conditional trace.** For a and b as above, Eₙ(ι(a)xι(b)) = a Eₙ(x)b. Also Eₙ(ι(a)) = δa and Eₙ(eₙ₋₁) = 1 when n is at least two. On two positions E₂(u,v) = δu + v.

**Proof.** After removing the bands the only remaining outside segment joins the two last points of x. Inserting x = 1 forms a separate circle, and inserting the last turn straightens the adjacent strand. Extending both calculations linearly gives the pair formula. Closing the remaining positions yields tₙ = tₙ₋₁ Eₙ. The integer check records the scalar action pulled out from the left and right in E₂.
-/

theorem ribPullBands (a b u v δ : Int) :
    δ*(a*u*b)+a*v*b = a*(δ*u+v)*b := by
  rw [Int.mul_add, Int.add_mul]
  congr 1
  ac_rfl

/-!
Even after rescaling by δ⁻¹ the map need not respect products. At n = 2 the normalized image of e is δ⁻¹, whereas the normalized image of its square is 1. The failure is caused by new paths linking the two factors across the closing arc. The order of partial closures can be changed when they involve disjoint exterior paths. For adjacent paths one must preserve their nesting.

## A trace pairing

For endomorphisms take the bilinear form (x,y) ↦ tₙ(xy). We ask which vectors give zero against every partner. Cyclicity implies that those vectors form a two-sided ideal, since the pairing of axb with y equals the pairing of x with bya. In the full matching category the same test uses reverse arrows as partners. A diagram with zero trace might still have a partner that detects it.

**Lemma 25.2 · The first Gram matrix.** In the ordered two-position basis the Gram matrix has rows (δ²,δ) and (δ,δ²). Its determinant is δ²(δ²−1). Over a field the form is nonsingular exactly when δ is different from 0, 1 and −1.

**Proof.** Two identities give two circles. One turn gives one, and two turns give one internal circle and one after closure. Subtract the product of the off-diagonal entries from the product of the diagonals. Factor δ² and split the difference of squares. The criterion follows by the field property. In characteristic two the two signs describe the same exceptional scalar.
-/

theorem ribGram (δ : Int) :
    δ*δ*(δ*δ)-δ*δ = δ*δ*(δ*δ-1) := by
  rw [Int.mul_sub, Int.mul_one]

/-!
## What vanishing means

Take δ = 1. Both rows are identical, so the difference 1−e lies in the radical. Here e is already an idempotent. The complement 1−e is a second nonzero idempotent, but it cannot affect any closed computation in this two-dimensional algebra. This is the first example of a summand one can remove while preserving all trace measurements.

**Exercise 25.3 · Detect all invisible pairs.** At δ = 1 characterize the pairs (a,b) pairing to zero with every (c,d).

**Solution.** Testing against the identity forces a+b = 0. Conversely the product followed by closure gives ac + ad + bc + bd = (a+b)(c+d), which then vanishes. The calculation also shows that the quotient is one-dimensional and acts on itself by the character e ↦ 1.
-/

theorem ribInvisible (a b : Int) :
    (∀ c d : Int, ribClosePair 1 (ribPair 1 (a,b) (c,d)) = 0)
      ↔ a+b = 0 := by
  constructor
  · intro h
    simpa [ribPair, ribClosePair] using h 1 0
  · intro h c d
    have g := congrArg (fun z : Int => z*(c+d)) h
    simp [Int.add_mul, Int.mul_add] at g
    simp [ribPair, ribClosePair]
    omega

/-!

**Exercise 25.4 · Why test against every partner?** At δ = 2 find a nonzero pair of trace zero whose product with e has nonzero trace.

**Solution.** The trace of (1,−2) is 4−4. Its product with e is −3e, which contributes −6. Thus annihilating just the evaluation on a single closure is too weak for a quotient compatible with stacking. The partner test is essential when passing to a category at roots of unity. We will revisit it after constructing idempotents that cut out simple objects.
-/

theorem ribTraceWitness :
    ribClosePair 2 (1,-2) = 0 ∧
    ribClosePair 2 (ribPair 2 (1,-2) (0,1)) = -6 := by
  decide

/-!
# 26. The projector that kills every turn

A cable of n parallel strands has unwanted states in which two neighboring strands turn back. We want an endomorphism that preserves the all-through part, while any attempt to connect two of its adjacent ends on the same side gives zero. This property will let us label a knot by an integer without choosing a basis for a representation.

## Start with two positions

Seek f₂ = 1 + c e with e f₂ = f₂ e = 0. Multiplication gives (1+cδ)e = 0. The choice c = −1/δ is forced and works when δ is nonzero. Its square is f₂, since f₂(1+c e) = f₂. The complementary idempotent e/δ factors through the empty object. The sum of these two orthogonal projectors is the identity. Observe how different this calculation is at δ = 0, where e is nonzero and nilpotent.

**Lemma 26.1 · A formula without division.** The numerator N = δ·1−e annihilates the turn on both sides and satisfies N² = δN. Its closure is δ³−δ.

**Proof.** Multiply by e and replace e² by δe. The two terms cancel. Hence N(δ·1−e) = δN. For the trace, δ copies of two circles contribute δ³ and the turn contributes δ. These are integral identities even when the normalized projector cannot be defined.
-/

theorem ribNumerator (δ : Int) :
    ribPair δ (δ,-1) (0,1) = (0,0) ∧
    ribPair δ (0,1) (δ,-1) = (0,0) ∧
    ribPair δ (δ,-1) (δ,-1) = (δ*δ,-δ) ∧
    ribClosePair δ (δ,-1) = δ*(δ*δ)-δ := by
  simp [ribPair, ribClosePair]
  <;> omega

/-!
## The all-through coefficient

Let Iₙ be the span of diagrams with fewer than n through strands. The quotient map εₙ takes the coefficient of the straight matching. It is multiplicative by the through-count bound. A Jones–Wenzl projector is an element fₙ with εₙ(fₙ) = 1 and eᵢ fₙ = fₙ eᵢ = 0 for every adjacent turn. For n = 0 and n = 1 the turn requirements are empty.

Every basis diagram of Iₙ has a cup at the top and a cap at the bottom. On each side an innermost one joins adjacent positions by planarity. Stacking the corresponding elementary turn against it reproduces the diagram with an extra circle. At invertible δ, therefore, each basis vector belongs both to an ideal of the form eᵢ TL and to one of the form TL eⱼ. The indices need not agree. It follows that fₙ kills Iₙ on either side and xfₙ = fₙx = εₙ(x)fₙ.

**Proposition 26.2 · Uniqueness by absorption.** Such a projector is unique, central and idempotent when δ is invertible. The uniqueness argument works in any multiplication with the corresponding absorption equations.

**Proof.** The scalar action just proved gives centrality. Setting x = fₙ gives idempotence. If p and r both satisfy the requirements, evaluate pr from the left and from the right. Its two values are p and r because each has all-through coefficient one. The formal statement isolates the two equations and needs no associativity.
-/

theorem ribUnique {D : Type} (mul : D → D → D) (p r : D)
    (h : mul p r = p) (k : mul p r = r) : p = r :=
  h.symm.trans k

/-!
An adjacent cap composed directly with fₙ vanishes as well. Indeed first follow that cap by the matching cup. The composite has a turn and hence vanishes. Compose on the left by a cap again and divide by the resulting circle. The upside-down assertion follows by reflection. Uniqueness also makes fₙ invariant under horizontal and vertical reflection since those operations preserve its defining requirements.

## Projectors inside projectors

Embed fₘ into any block of m consecutive positions of n, with identities elsewhere. Its all-through coefficient is one. Therefore multiplication by that block on either side fixes fₙ. This is often called absorption. It permits us to remove a small projector touching a large one even if neither touches a free boundary of the diagram.

**Exercise 26.3 · A redundant inner box.** In an associative multiplication let p absorb g on the right and let g absorb h on the right. Show that p absorbs h as well. Interpret this for a chain of nested blocks.

**Solution.** Replace p by pg and reassociate (pg)h as p(gh). Then use gh = g followed by pg = p. With projectors one may place the intermediate block anywhere containing the small block. The other diagrams stacked beyond h never enter the argument.
-/

theorem ribNested {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (p g h : D) (u : m p g = p) (v : m g h = g) :
    m p h = p := by
  calc
    m p h = m (m p g) h := by rw [u]
    _ = m p (m g h) := a _ _ _
    _ = p := by rw [v, u]

/-!

**Exercise 26.4 · The missing projector.** Show directly over the integers that at δ = 0 no pair with straight coefficient one annihilates the turn. Can one repair this by replacing the coefficient ring by a field with δ still zero?

**Solution.** The product (1,b)(0,1) always equals (0,1). The calculation uses only the identities for zero and one, so it persists over every field. The formal numerator from the first lemma has become −e. It does kill e, but its straight coefficient is zero and its square is zero. A scalar rescaling cannot recover the required projector.
-/

theorem ribNoProjection (b : Int) :
    ribPair 0 (1,b) (0,1) ≠ (0,0) := by
  simp [ribPair]

/-!
# 27. The Jones–Wenzl recursion

We now construct the projectors and their traces together. The simultaneous induction matters. To choose the correction that kills the last turn one needs the partial trace of the previous projector, which is determined by the same recurrence as the full trace. Work over rational functions in A. Put d₀ = 1, d₁ = δ and dₙ₊₁ = δdₙ − dₙ₋₁. Each dₙ is a monic polynomial of degree n in δ by induction. Substituting δ = −A²−A⁻² gives a nonzero Laurent polynomial with top term (−1)ⁿ A²ⁿ. Thus the following divisions are legal generically.
-/

def ribDim (δ : Int) : Nat → Int
  | 0 => 1
  | 1 => δ
  | n+2 => δ * ribDim δ (n+1) - ribDim δ n

/-!
## The bent strand calculation

Begin with f₀ and f₁ equal to identities. We claim that Eₙ(fₙ) = (dₙ/dₙ₋₁) fₙ₋₁. For n = 1 this is one circle. Suppose the claim known through n. In the algebra on n+1 positions put g = fₙ ⊗ 1, e = eₙ, p = fₙ₋₁ ⊗ 1 ⊗ 1, h = geg, and r = dₙ/dₙ₋₁. The first n−1 positions support p, so pe = ep. Absorption gives gp = pg = g.

Sandwich g between two last turns. The added vertical on its right joins the inner halves of those turns and closes the last strand of fₙ. The outer halves survive as a turn. Consequently ege = rpe. This formula is a partial closure inside an open diagram and does not require closing any of the first n−1 strands.

**Lemma 27.1 · Eliminate the sandwich.** With this notation he = rge, eh = reg and h² = rh. Abstractly the first reduction needs only associativity, central scalar action, gp = g and the sandwich formula.

**Proof.** Reassociate gege to g(ege) and replace the latter sandwich by rpe. Move r out and use gp = g. Reading from the other side, egeg = rpeg = reg. Finally geggeg = gegeg by g² = g, and the first calculation now gives rgeg. The formal version treats multiplication by r as an operator R commuting with all left multiplications.
-/

theorem ribSandwich {D : Type} (m : D → D → D) (R : D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (s : ∀ x y, m x (R y) = R (m x y))
    (g e p : D) (b : m g p = g)
    (k : m e (m g e) = R (m p e)) :
    m (m (m g e) g) e = R (m g e) := by
  rw [a, a, k, s, ← a, b]

/-!
## Subtract the offending summand

Define fₙ₊₁ = g − r⁻¹h. Every earlier turn is killed by the outer copy of g. The last one gives ge − r⁻¹rge = 0 on the right, and similarly on the left. The diagram h contains the turn e between two factors. Since the through count cannot increase, it has zero all-through coefficient. Thus the new element satisfies exactly the defining equations. In particular it is idempotent. One may also expand its square using gh = hg = h and h² = rh.

**Proposition 27.2 · Propagation of the trace.** The induction closes with Eₙ₊₁(fₙ₊₁) = (dₙ₊₁/dₙ) fₙ. The full trace is tₙ(fₙ) = dₙ for every n.

**Proof.** Partial closure of g yields δfₙ. By the bimodule law, closing geg gives fₙ Eₙ₊₁(e) fₙ = fₙ² = fₙ. Their corrected difference has coefficient δ − dₙ₋₁/dₙ = dₙ₊₁/dₙ. Closing all remaining strands multiplies the previous full trace by the ratio. Starting with 1 proves the assertion. Below the coefficient identity is written with the denominator cleared, at n equal to the successor of j.
-/

theorem ribTraceStep (δ : Int) (j : Nat) :
    ribDim δ (j+2) + ribDim δ j = δ * ribDim δ (j+1) := by
  rw [ribDim]
  omega

/-!
For n = 2 the coefficient of the correction is 1/δ. At the next step take e = e₂ and g = 1−e₁/δ. Then geg = e₂−(e₁e₂ + e₂e₁)/δ + e₁/δ², where e₁e₂e₁ has been shortened. Collecting terms gives

f₃ = 1 − δ(e₁+e₂)/(δ²−1) + (e₁e₂+e₂e₁)/(δ²−1).

This expression is symmetric in the two turn indices, a useful independent check on the asymmetric construction. Intermediate denominators may cancel. Failure of a displayed recursive formula to specialize is by itself insufficient to prove that every possible projector fails to specialize.

## A second-order invariant

**Exercise 27.3 · Adjacent traces cannot both vanish.** Show that dₙ₊₁² − dₙ dₙ₊₂ = 1. Use this to exclude simultaneous zeros in any field.

**Solution.** For the initial triple this reads δ²−(δ²−1) = 1. For three consecutive terms a,b,c with c = δb−a, compare c²−b(δc−b) to b²−ac. Their difference is c(c−δb+a) = 0. Induct on n. Two consecutive zeros would give zero on the left, contradicting the unit on the right. The verification uses the same factorization additively.
-/

theorem ribAdjacent (δ : Int) (n : Nat) :
    ribDim δ (n+1) * ribDim δ (n+1) -
      ribDim δ n * ribDim δ (n+2) = 1 := by
  induction n with
  | zero =>
    simp [ribDim]
    omega
  | succ n ih =>
    let a := ribDim δ n
    let b := ribDim δ (n+1)
    let c := ribDim δ (n+2)
    have h : c*c = b*(δ*c)-a*c := by
      calc
        c*c = (δ*b-a)*c := rfl
        _ = b*(δ*c)-a*c := by rw [Int.sub_mul]; ac_rfl
    change c*c-b*(δ*c-b) = 1
    change b*b-a*c = 1 at ih
    rw [Int.mul_sub, h]
    omega

/-!

**Exercise 27.4 · The classical value.** Compute dₙ at δ = −2 and identify where the sign originates.

**Solution.** The sequence starts 1,−2,3,−4. Induction gives dₙ = (−1)ⁿ(n+1). One can avoid a separate parity induction by proving dₙ₊₁ + dₙ = (−1)ⁿ⁺¹ and then summing the recurrence with alternating signs. The sign comes from assigning −2 to the fundamental loop. Later we will see how changing the pivotal structure removes it.
-/

theorem ribClassical (n : Nat) :
    ribDim (-2) n = (-1 : Int)^n * ((n : Int)+1) := by
  let P := fun j : Nat =>
    ribDim (-2) j = (-1 : Int)^j * ((j : Int)+1)
  suffices P n ∧ P (n+1) from this.left
  induction n with
  | zero => unfold P; decide
  | succ n ih =>
    refine ⟨ih.right, ?_⟩
    obtain ⟨h,k⟩ := ih
    unfold P at *
    rw [ribDim, h, k, Int.pow_succ _ (n+1), Int.pow_succ]
    simp only [Int.mul_neg, Int.neg_mul, Int.mul_one,
      Int.natCast_add, Int.natCast_one, Int.mul_add]
    omega

/-!
# 28. Splitting a cable into colors

The recursion produced a difference of two diagrams. It actually exhibits a direct sum. To express that fact we need a place where the image of an idempotent is itself an object. This is an algebraic enlargement of the planar category, performed before choosing any vector spaces to represent its diagrams.

**Figure 28 · An admissible color path.** Starting at zero, adding a strand changes the color by one. The lower wall excludes a negative color.

## The idempotent completion

An object is a pair (n,p), where p² = p on n strands. A morphism u from (m,p) to (n,r) is an ordinary diagram combination from m to n satisfying rup = u. Equivalently ru = u = up. The identity of the first object is p. Composition is stacking. Tensor product places the diagrams side by side and takes the pair of idempotents to their juxtaposition. We also allow finite formal direct sums, with matrices as maps. This additive idempotent completion is often called the additive Karoubi envelope.

If g = p + r with p and r orthogonal idempotents, the row with entries p,r and its transpose exhibit (n,g) as the sum of their images. The composite on the single object is p² + r² = g. The composite on the two summands has diagonal p,r and zero off the diagonal. Both statements are identities in the enlarged category.

**Lemma 28.1 · Corners compose.** The composite of two maps satisfying the corner conditions again satisfies those conditions.

**Proof.** For u from p to r and v from r to s, the equality s(vu)p = (sv)(up) = vu follows by associativity and the outer identity conditions. The shared idempotent r could also be inserted at the seam, since vr = v and ru = u. The check uses a single ambient multiplication, as for endomorphisms of a common finite sum.
-/

theorem ribCorner {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (s v u p : D) (h : m s v = v) (k : m u p = u) :
    m (m s (m v u)) p = m v u := by
  rw [← a s, h, a, k]

/-!
## The simple colors

Write Pₙ = (n,fₙ). The unit is P₀ and the unadorned strand is P₁. Between two different colors a planar diagram has a turn on the larger boundary, or there is no diagram by parity. An innermost adjacent turn kills the projector. On equal colors only the straight matching survives, and its sandwich is fₙ. Thus Hom(Pₐ,Pᵦ) vanishes unless a = b and in that case is a copy of the coefficient field. This proves the elementary simplicity statement needed here.

Take n positive and use g,e,h,r from Chapter 27. The identity endomorphism of Pₙ ⊗ P₁ is g. It decomposes as fₙ₊₁ + h/r. Both terms are idempotents by the sandwich computation and they are orthogonal because fₙ₊₁ kills the last turn and absorbs g.

**Proposition 28.2 · Fundamental fusion.** There is an isomorphism Pₙ ⊗ P₁ ≅ Pₙ₊₁ ⊕ Pₙ₋₁ for n positive, and P₀ ⊗ P₁ ≅ P₁.

**Proof.** Let U insert a cup in the last two positions and V be its reflected cap. Define i = g U fₙ₋₁ and j = fₙ₋₁ V g. Then ij = h by absorption of the small projector into g. The reverse composite ji closes the last position of fₙ, hence equals r fₙ₋₁. Replace j by j/r. The resulting maps identify Pₙ₋₁ with the image of h/r. This and the orthogonal decomposition prove the result. In the check, the equation ji = p after rescaling and ip = i imply directly that ij is idempotent.
-/

theorem ribRetract {D : Type} (m : D → D → D)
    (a : ∀ x y z, m (m x y) z = m x (m y z))
    (i j p : D) (h : m j i = p) (k : m i p = i) :
    m (m i j) (m i j) = m i j := by
  rw [a, ← a j, h, ← a, k]

/-!
## Multiplicity by walks

Start with a single copy of P₀ and tensor repeatedly with P₁. Each branch either increases the color by one or decreases it by one, with downward moves prohibited from zero. Thus a copy of Pᵣ in m strands is indexed by a walk of length m from 0 to r on the nonnegative integers. Distinct walks label distinct copies even when their final colors agree. Since all starting objects decompose and maps between the resulting sums are matrices over fields by color, any further idempotent splits into such colors by ordinary linear algebra. This proves generic semisimplicity of the completed category.
-/

def ribWalk : Nat → Nat → Nat
  | 0, j => if j = 0 then 1 else 0
  | n+1, 0 => ribWalk n 1
  | n+1, j+1 => ribWalk n j + ribWalk n (j+2)

/-!

**Exercise 28.3 · Four strands.** Compute the multiplicities of colors 0,2 and 4. Recover the dimension of the four-strand endomorphism algebra.

**Solution.** At two steps there is one copy each of 0 and 2. At three there are two copies of 1 and one of 3. At four there are two copies of 0, three of 2 and one of 4. The matrix blocks have dimensions 4,9,1, totaling 14. This is the Catalan count. In general the sum of squares counts pairs of walks with the same endpoint. Reverse one and concatenate to obtain a balanced walk of length twice the strand count.
-/

theorem ribWalkFour :
    ribWalk 4 0 = 2 ∧ ribWalk 4 2 = 3 ∧ ribWalk 4 4 = 1 ∧
    ribWalk 4 0 ^ 2 + ribWalk 4 2 ^ 2 + ribWalk 4 4 ^ 2 =
      14 := by decide

/-!

**Exercise 28.4 · A support bound.** Prove that a color larger than the number of strands has zero multiplicity.

**Solution.** The zero-step distribution is concentrated at zero. An endpoint j+1 above the new bound can only come from j or j+2, both above the old bound. Apply induction. Parity gives another exclusion because every step toggles parity, recovering both restrictions directly from the branching rule.
-/

theorem ribWalkBound (m j : Nat) (h : m < j) :
    ribWalk m j = 0 := by
  induction m generalizing j with
  | zero => simp [ribWalk, Nat.ne_of_gt h]
  | succ m ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [ribWalk, ih j (by omega), ih (j+2) (by omega)]

/-!
# 29. The annulus and the colored Jones polynomial

A knot with a framing has a distinguished narrow band. Diagrams in an annulus can be inserted into that band, producing satellites of the knot. A projector placed on n parallel strands determines a particularly useful pattern. Its annular closure remembers which circles are essential, information that the ordinary trace discards.

## An annular variable

Use the bracket relation to resolve crossings of diagrams drawn in a thickened annulus and remove each contractible circle with factor δ. A crossing-free diagram then consists of a number of parallel essential circles. In the annulus z now denotes one essential circle. This variable is independent of A, unlike the square root used in Chapter 11. Use multiplication given by nesting concentric diagrams. The empty annulus is the unit. The reduction gives a polynomial in z. Local checks for framed isotopy are identical inside an annular disk to those in a rectangle. Since the reduction fixes the monomials zⁿ, it supplies an inverse to the map from the polynomial ring to this skein space.

Denote the annular closure of fₙ by Sₙ. Cyclic permutations of a product have isotopic closures because one can slide the cutting line around the annulus. This applies even to composites of rectangular diagrams whose two boundary sizes differ. Thus isomorphic summands have the same annular trace.

**Proposition 29.1 · Annular recursion.** The patterns satisfy S₀ = 1, S₁ = z and Sₙ₊₁ = zSₙ − Sₙ₋₁ for n positive. Each has leading term zⁿ.

**Proof.** Close the identity of Pₙ ⊗ P₁ around the annulus. This is the product Sₙz. The complementary piece ij/r in the splitting closes to ji/r, which is the identity on Pₙ₋₁. The remaining term closes to Sₙ₊₁. Rearranging gives the recurrence, and induction gives the leading term since the subtracted polynomial has lower degree. These are the Chebyshev polynomials of the second kind evaluated at z/2. The integer specialization is precisely the recurrence of Chapter 27.
-/

theorem ribAnnularStep (z : Int) (n : Nat) :
    z * ribDim z (n+1) =
      ribDim z (n+2) + ribDim z n :=
  (ribTraceStep z n).symm

/-!
## Satellite evaluation

For a framed knot K write Lₖ for the linear functional on annular patterns obtained by insertion and unnormalized evaluation. The value on zʲ is the bracket of j framed parallels, including all crossings between the parallels. It is generally false that Lₖ(zʲ) is the jth power of Lₖ(z). Two resolved essential circles become a cable whose components can interact throughout the knot. Thus use the recurrence first in the annulus and apply the linear functional last.

For example S₂ = z²−1, S₃ = z³−2z and S₄ = z⁴−3z²+1. The color four value requires the cable with four parallels, three times the two-parallel cable, and the empty evaluation. No projector denominators appear. The recursive construction of Sₙ proves integrality of the unreduced framed evaluation in the bracket variable, even though individual idempotents used rational functions.

**Lemma 29.2 · Trivial companion.** On the zero-framed unknot, L sends Sₙ to dₙ. In particular its value on the fourth color is δ⁴−3δ²+1.

**Proof.** The concentric core circles now form an unlink. Every zʲ evaluates to δʲ, so this particular functional is polynomial evaluation. The initial values and recurrence then identify all colors with their traces. Expanding the fourth term and collecting the three copies of the quadratic term gives the stated expression.
-/

theorem ribFourth (z : Int) :
    ribDim z 4 = z*(z*(z*z))-3*(z*z)+1 := by
  simp only [ribDim, Int.mul_sub, Int.mul_one]
  omega

/-!
## Framing and reduction

Let Jₙ of a zero-framed knot be Lₖ(Sₙ) divided by dₙ over the generic field. We call this the reduced colored invariant and take the color to be the highest weight, so the ordinary two-dimensional representation has color 1. Some tables index that same invariant by n+1. In this convention the zero color gives 1 on every knot. In color one the framed value is the usual bracket times δ. Correcting the blackboard framing by the twist, as in the next chapter, recovers the Jones convention t = A⁻⁴ of the first part.

For links with multiple components specify every framing and every color. Insert the patterns in disjoint bands before evaluation. A common reduction is to cut a marked component and read its scalar endomorphism. Over the generic field this divides the closed value by the dimension of that marked color. Dividing by the product of all dimensions defines a different convention. Also distinguish correcting each self-writhe from correcting the total writhe, which contains twice each pairwise linking number for an oriented diagram.

**Exercise 29.3 · Distinguish two wrong shortcuts.** For a linear functional with values 1,3,4,10 on 1,z,z²,z³, evaluate S₂ and S₃. Compare with substitution of the single number 3.

**Solution.** The linear values are 4−1 = 3 and 10−6 = 4. Substitution gives 8 and 21. The same mistake appears if one tries to compute the third value from the second by multiplying by the value of z. A recurrence involving multiplication in the skein algebra need not survive a linear functional as multiplication of numbers.
-/

theorem ribSatelliteTest :
    (4 : Int)-1 = 3 ∧ (10 : Int)-2*3 = 4 ∧
    ribDim 3 2 = 8 ∧ ribDim 3 3 = 21 := by
  decide

/-!

**Exercise 29.4 · Parity of the cable expansion.** Prove that replacing z by −z multiplies Sₙ by (−1)ⁿ. What does this say about the parallels needed for odd colors?

**Solution.** The initial pair has the required signs. Multiplication by −z changes the sign once, and the term two stages back has the same parity as the new index. Induction therefore gives the identity. Comparing monomials in characteristic zero, odd colors use only odd numbers of parallels and no empty term. The verification proves the sign change simultaneously at two successive indices.
-/

theorem ribParity (z : Int) (n : Nat) :
    ribDim (-z) n = (-1 : Int)^n * ribDim z n := by
  let P := fun j : Nat =>
    ribDim (-z) j = (-1 : Int)^j * ribDim z j
  suffices P n ∧ P (n+1) from this.left
  induction n with
  | zero => simp [P, ribDim]
  | succ n ih =>
    refine ⟨ih.right, ?_⟩
    obtain ⟨h,k⟩ := ih
    unfold P at *
    rw [ribDim, h, k]
    conv => rhs; rhs; rw [ribDim]
    rw [Int.pow_succ _ (n+1), Int.pow_succ]
    simp only [Int.mul_neg, Int.neg_mul, Int.mul_one,
      Int.neg_neg, Int.mul_sub]
    ac_rfl

/-!
# 30. Twists, framings and channel eigenvalues

A full twist of a band carrying a projector acts by a scalar since the endomorphism algebra of the color is one-dimensional. There are two contributions to this scalar. Each individual strand acquires a curl and every pair of distinct strands winds once around each other. Keeping both contributions is necessary even on the two-strand projector.

## Counting the crossings

Give the band one positive twist. Following one edge of a narrow strip shows that a single interior parallel inherits exactly one positive curl. In a blackboard drawing of the cabled curl each incoming parallel crosses every outgoing parallel once. Among the n² crossings there are n self-crossings, leaving n(n−1) crossings between distinct strands. Equivalently the residual braid is a full positive twist on n points, represented by n repetitions of the string of n−1 positive adjacent generators. The curl sign is the one fixed by the first part.

-/

def ribTw (n : Int) := n*(n+2)

/-!

**Proposition 30.1 · Twist on a color.** In the bracket ribbon structure the twist on Pₙ is θₙ = (−1)ⁿ Aⁿ⁽ⁿ⁺²⁾. In particular θ₀ = 1, θ₁ = −A³ and θ₂ = A⁸.

**Proof.** Each self-curl contributes −A³. On either side of fₙ every braid generator reduces to A times the identity because the turn summand is killed. Multiplying gives (−A³)ⁿ times A to the power n(n−1). The two exponents add to n(n+2). Reflection of the picture inverts the scalar. In the integer check we count n(n−1) as n²−n without truncated subtraction.
-/

theorem ribTwCount (n : Int) :
    3*n+(n*n-n) = ribTw n := by
  unfold ribTw
  rw [Int.mul_add]
  omega

/-!
For a single oriented knot with diagram writhe w, blackboard framing differs from zero framing by w full twists. Multiply the color n evaluation by the inverse wth power of θₙ to obtain the zero-framed value. At color one this is exactly the earlier writhe correction. At higher colors the exponent is quadratic in n, so applying the fundamental correction independently to each parallel would leave a residual framing error.

## Double braiding as a relative twist

Put a band of color a next to a band of color b. A twist of the combined band is isotopic to individual twists followed by two positive exchanges of the bands. This can be seen by tracking their center lines during one rotation. The centers wind once and each small band rotates once around its own center. If P(c) is a summand of Pₐ ⊗ Pᵦ, the combined twist acts on that channel by θ(c), since a twist slides past the inclusion. Consequently double braiding acts on it by θ(c)/(θₐ θᵦ). The signs cancel for c congruent to a+b modulo two.

**Lemma 30.2 · Two eigenvalues for one neighboring strand.** For n positive the double exchange of Pₙ with P₁ acts by A to the powers 2n and −2n−4 on the upper and lower summands, respectively.

**Proof.** Fundamental fusion gives the labels n+1 and n−1. Subtract n(n+2) and 3 from each combined exponent. The upper exponent is (n+1)(n+3)−n(n+2)−3 = 2n and the lower is (n−1)(n+1)−n(n+2)−3 = −2n−4. Each label has the required parity. Taking n = 1 gives A² and A⁻⁶, the squares of the two eigenvalues found from the crossing itself.
-/

theorem ribTwoChannels (n : Int) :
    ribTw (n+1)-ribTw n-ribTw 1 = 2*n ∧
    ribTw (n-1)-ribTw n-ribTw 1 = -2*n-4 := by
  simp only [ribTw, Int.add_mul, Int.sub_mul, Int.mul_add,
    Int.mul_sub, Int.one_mul, Int.mul_one]
  omega

/-!
## From channel data to a closed braid

The trace of an operator preserving a direct sum is the sum of its traces on the summands. For a scalar on P(c) this trace is the scalar times d(c). To see this without choosing a basis, insert the identity as the sum of inclusion followed by projection and slide the cut around the closure. Each surviving composite is a scalar times an identity. This rule turns large powers of a diagonalized braid into short Laurent expressions.

**Exercise 30.3 · Powers of the two-strand braid.** Determine the unnormalized closure of σ₁ raised to any integer m. Check the cases m = 0 and m = 1.

**Solution.** The two channels P₂ and P₀ have crossing eigenvalues A and −A⁻³. The evaluation is d₂ Aᵐ + (−A⁻³)ᵐ. At m = 0 this is δ²−1+1 = δ². At m = 1 substitute d₂ = A⁴+1+A⁻⁴ to get A⁵+A, equal to −A³δ. In the calculation below the complementary top sector is isolated by applying the crossing to the numerator of the projector from Chapter 26 and comparing its all-through component with the full product.
-/

theorem ribTopEigen (a b δ : Int) :
    ribPair δ (a,b) (δ,-1) = (a*δ,-a) := by
  simp [ribPair, Int.mul_neg, Int.mul_comm b δ]
  <;> omega

/-!

**Exercise 30.4 · Adjacent channels of a larger cable.** If c and c−2 occur in the same tensor product, compute the ratio of their double-braiding eigenvalues.

**Solution.** All input twists cancel in the ratio, as do the signs from the output labels. Subtracting the exponent for c−2 from that for c gives 4c. Thus the ratio is A to the power 4c, generically different from 1. At a root of unity eigenvalues may collide. One must determine which summands survive specialization before inferring any decomposition from distinct eigenvalues.
-/

theorem ribChannelRatio (c : Int) :
    ribTw c - ribTw (c-2) = 4*c := by
  simp only [ribTw, Int.sub_add_cancel, Int.mul_add, Int.sub_mul]
  omega

/-!
# 31. Evaluating a colored Hopf link

The zero-self-framed positive Hopf link is obtained by closing two positive exchanges of different bands. It can also be viewed as a meridian around a single vertical color. Comparing these descriptions determines the whole two-color table from its first nontrivial row. The argument will later supply the entries of a modular matrix.

## Signed quantum integers

Use q = A², so the Jones variable is t = q⁻². Write Q(r) for the quantum integer (qʳ−q⁻ʳ)/(q−q⁻¹). For r positive this is the finite sum of powers from q to the power r−1 down to q to the power 1−r in steps of two. Multiplying the finite sum by q−q⁻¹ cancels the interior terms. In particular Q(0) = 0, Q(1) = 1 and Q(r+1) + Q(r−1) = (q+q⁻¹)Q(r).

Since δ = −(q+q⁻¹), the trace sequence is dₙ = (−1)ⁿ Q(n+1). The initial two terms and the recurrence suffice to prove the equality. This sign is tied to the bracket pairing and will appear on both inputs of the Hopf link.

**Lemma 31.1 · The fundamental meridian.** Write H(m,n) for the unnormalized Hopf evaluation. Then H(1,n) = −(qⁿ⁺¹ + q⁻⁽ⁿ⁺¹⁾) dₙ.

**Proof.** For n positive, trace the two channels of the double braid. Their sum is qⁿ dₙ₊₁ + q⁻ⁿ⁻² dₙ₋₁. Factor out (−1)ⁿ⁺¹ and multiply by q−q⁻¹. The remaining expression is

qⁿ(qⁿ⁺² − q⁻ⁿ⁻²) + q⁻ⁿ⁻²(qⁿ − q⁻ⁿ) = q²ⁿ⁺² − q⁻²ⁿ⁻².

The two middle exponents coincide. Now factor a difference of squares and restore dₙ. At n = 0 only the upper channel exists and its trace is δ, also as claimed. The check identifies all four exponents, including the cancellation pair.
-/

theorem ribMeridianExp (n : Int) :
    n+(n+2) = 2*(n+1) ∧ n-(n+2) = -n-2+n ∧
    -n-2-n = -2*(n+1) := by omega

/-!
## A polynomial acting on a cut strand

Cut the n component open away from the meridian. The resulting endomorphism of Pₙ is scalar by simplicity. Denote the scalar of an annular pattern D by λₙ(D). Nested meridians may be separated to two heights on the cut strand. Hence λₙ is multiplicative as well as linear. This explains why polynomial substitution works here even though the general satellite functional of Chapter 29 is merely linear. Closing the cut multiplies λₙ by dₙ.

For a core circle the scalar is −(u+u⁻¹) with u = qⁿ⁺¹. The value of Sₘ on this scalar equals (−1)ᵐ times (uᵐ⁺¹ − u⁻ᵐ⁻¹)/(u−u⁻¹) by the same two-step recurrence. We may work generically to divide by u−u⁻¹ and then use the resulting Laurent identity for specialization.

-/

def ribHopfIndex (m n : Nat) : Nat × Nat :=
  ((m+n)%2,(m+1)*(n+1))

/-!

**Proposition 31.2 · Hopf formula.** One has H(m,n) = (−1)ᵐ⁺ⁿ Q((m+1)(n+1)). In particular the result is symmetric in the two colors.

**Proof.** Substitute the scalar into the annular closure of fₘ and multiply by dₙ. The numerator of Q(n+1) is precisely u−u⁻¹, cancelling the meridian denominator. The remaining highest power of q has exponent (n+1)(m+1). The two independent signed dimensions account for the parity. Commutativity of both the product and the sum proves symmetry, also predicted by the isotopy that exchanges the two components.
-/

theorem ribHopfSymmetry (m n : Nat) :
    ribHopfIndex m n = ribHopfIndex n m := by
  unfold ribHopfIndex
  rw [Nat.add_comm m n, Nat.mul_comm (m+1)]

/-!
## Checking low colors

The row m = 0 gives dₙ, as it should when the zero-color band disappears. The entry H(1,1) is Q(4) = q³ + q + q⁻¹ + q⁻³. Directly the trace of the double crossing is A²d₂ + A⁻⁶d₀. Using d₂ = q²+1+q⁻² gives exactly the same expression. The example checks the power of q and the framing at once.

**Exercise 31.3 · A satellite with two meridians.** For fixed n, express H(2,n)dₙ through H(1,n) and dₙ. Explain the extra subtraction.

**Solution.** With x denoting the fundamental meridian scalar, H(1,n) = xdₙ and H(2,n) = (x²−1)dₙ since S₂ = z²−1. Thus H(2,n)dₙ = H(1,n)² − dₙ². Two disjoint fundamental meridians include the trivial channel. The projector subtracts it once. The following polynomial computation uses arbitrary integers for x and d.
-/

theorem ribDoubleMeridian (x d : Int) :
    ((x*x-1)*d)*d = (x*d)*(x*d)-d*d := by
  rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
  congr 1
  ac_rfl

/-!

**Exercise 31.4 · First vanishing at level two.** Suppose q is a primitive eighth root with q⁴ = −1. Which entries of the Hopf table for colors 0,1,2 vanish?

**Solution.** The denominator is nonzero and Q(r) vanishes precisely when q²ʳ = 1, equivalently 4 divides r. In the three-by-three multiplication table on 1,2,3 only the middle product 2 times 2 has this property. A single zero entry is compatible with invertibility of the full matrix. Later the sine orthogonality relation will prove that invertibility uniformly.
-/

theorem ribLevelTwoZero (m n : Fin 3) :
    (4 ∣ (m.val+1)*(n.val+1)) ↔ m.val = 1 ∧ n.val = 1 := by
  revert m n
  decide

/-!
# 32. Bending an arrow

In a rigid category a strand can be turned around without losing information. This simple observation has an algebraic price. A cup and a cap cannot be chosen independently. They have to satisfy two equations, one for each way a vertical strand can pass through a local minimum and maximum. We will use the equations to turn open diagrams into maps and closed ones into scalars.

**Figure 32 · The two bends.** An oriented strand can turn back on itself. Cutting the bend gives a pair of dual labels at the cut.

## Which end carries the dual?

A monoidal category has a tensor product, a unit object I and coherent isomorphisms for reassociation and the unit. We suppress these isomorphisms using monoidal coherence. In particular composition and tensor product satisfy the interchange law. For composable pairs, (f ⊗ g)(h ⊗ k) = fh ⊗ gk. All diagram formulas read from bottom to top, with the rightmost map applied first.

Choose a left dual X∨ of X, an evaluation ev from X∨ ⊗ X to I and a coevaluation coev from I to X ⊗ X∨. The two composites

(id on X ⊗ ev)(coev ⊗ id on X), and (ev ⊗ id on X∨)(id on X∨ ⊗ coev)

must be identities on X and X∨ respectively. These are the snake equations. A right dual has reversed tensor orders. A rigid category has both types of dual. In vector spaces of finite dimension take the ordinary dual, evaluation by pairing and coevaluation sending one to a sum of basis vectors tensored with their dual vectors. That sum corresponds to the identity under the canonical map to endomorphisms, proving independence of the basis.

**Lemma 32.1 · Rescaling the bends.** If the cup is multiplied by u and the cap by v with uv = 1 in the scalar field, both snake equations persist. Rescaling only the cup by a scalar different from one cannot preserve an identity on a nonzero object.

**Proof.** Each snake contains exactly one occurrence of each map. Bilinearity pulls the two scalars to the exterior. Their product is one, so all straight-through values return unchanged. For a single rescaling, the resulting map would be u times the identity. A nonzero vector space of morphisms separates different field scalars on a nonzero identity. The check isolates the scalar cancellation on an arbitrary entry.
-/

theorem ribBendScale (u v x : Int) (h : u*v = 1) :
    u*(v*x) = x ∧ v*(u*x) = x := by
  rw [← Int.mul_assoc, h, ← Int.mul_assoc, Int.mul_comm v u, h]
  simp

/-!
## The tensor adjunction

For a map f from U ⊗ X to V, form a map B(f) from U to V ⊗ X∨ by inserting coev on the right and then applying f to U ⊗ X. Conversely for g from U to V ⊗ X∨ append an X input and evaluate the last pair. Denote the resulting map by C(g). In ordinary finite-dimensional spaces, B(f) sends u to the sum over i of f(u ⊗ xᵢ) tensored with the dual vector at i.

**Proposition 32.2 · A reversible change of boundary.** The transformations B and C are inverse bijections on these Hom sets. In particular a map out of U ⊗ X is determined by its bend.

**Proof.** In C(B(f)) move f past the evaluation on disjoint factors by interchange. What is left on X is the first snake, hence f remains. The composite B(C(g)) similarly leaves the second snake on X∨. The argument uses no symmetry to swap factors. The verification records how an inverse transformation gives injectivity of the bending operation.
-/

theorem ribBendInjective {U V : Type} (b : U → V) (c : V → U)
    (h : ∀ x, c (b x) = x) (x y : U) (k : b x = b y) :
    x = y := by
  calc
    x = c (b x) := (h x).symm
    _ = c (b y) := congrArg c k
    _ = y := h y

/-!
## Dual maps

For f from X to Y its dual f∨ from Y∨ to X∨ is characterized by the equality of pairings ev on X after f∨ ⊗ id and ev on Y after id ⊗ f. Existence follows by inserting a cup for X on the right, applying f to the new X and evaluating with the old Y∨. Uniqueness follows by bending the X input. Thus (gf)∨ = f∨g∨ and the identity goes to the identity. Likewise a dual of X ⊗ Y is Y∨ ⊗ X∨. Its evaluation pairs the middle X symbols first and the Y symbols second. Failure to reverse this order would require an unprovided crossing.

**Exercise 32.3 · Duals as precomposition.** Verify contravariance for ordinary linear functionals by evaluating on a vector. Identify exactly where linearity is needed.

**Solution.** A functional φ on the last space pulls back to φ composed with g, then to φ composed with g composed with f. This is the pullback by gf. Pointwise equality uses only function composition. Linearity ensures that the resulting maps lie in the correct dual spaces. The verification consequently works for arbitrary functions with a common output type.
-/

theorem ribPullFunctional {X Y Z K : Type}
    (f : X → Y) (g : Y → Z) (φ : Z → K) :
    φ ∘ (g ∘ f) = (φ ∘ g) ∘ f := by rfl

/-!

**Exercise 32.4 · The danger of an upside-down matrix.** On a two-dimensional space choose a cup with coefficient matrix U having rows (0,a) and (b,0). Take a cap with rows (0,c) and (d,0). Find the snake equations and compute the closed circle.

**Solution.** Straightening in one direction contracts the middle indices to form UV, with V the cap matrix, and gives diagonal ad,bc. The other direction forms VU and gives cb,da. Thus ad = bc = 1. Closing the cup directly against the cap instead pairs equal index positions, giving ac + bd. There is no reason for this last scalar to equal two. The mismatch is the source of the signed quantum dimension of the fundamental strand.
-/

theorem ribReverseSnake (a b c d : Int)
    (h : a*d = 1) (k : b*c = 1) :
    c*b = 1 ∧ d*a = 1 := by
  rw [Int.mul_comm c b, Int.mul_comm d a]
  exact ⟨k,h⟩

/-!
# 33. Braiding, balancing and the ribbon trace

A dual bends a strand. A braiding exchanges two strands. A twist records rotation of a framed strand. The compatibility of these operations decides whether cutting a closed colored diagram at a different point can change the resulting scalar.

## Exchanging blocks

A braiding is a natural family of isomorphisms c(X,Y) from X ⊗ Y to Y ⊗ X. In the convention of strict notation the two hexagon axioms say

c(X,Y ⊗ Z) = (id on Y ⊗ c(X,Z))(c(X,Y) ⊗ id on Z),

c(X ⊗ Y,Z) = (c(X,Z) ⊗ id on Y)(id on X ⊗ c(Y,Z)).

The positive crossing in which the lower left input X passes under Y to the upper right denotes c(X,Y). The negative crossing with the same ordered inputs denotes the inverse of c(Y,X). In a symmetric category those two maps agree. In a general braided category their difference carries useful information.

-/

def ribLeftSwap {D : Type} (p : D × D × D) : D × D × D :=
  (p.2.1,p.1,p.2.2)

def ribRightSwap {D : Type} (p : D × D × D) : D × D × D :=
  (p.1,p.2.2,p.2.1)

/-!

**Proposition 33.1 · Three strands.** The colored braid relation follows from the hexagons and naturality. As a consequence, any family of involutive set exchanges given by the ordinary swap also satisfies the three-strand relation.

**Proof.** Naturality permits sliding the internal map c(Y,Z) through the crossing of X with the block Y ⊗ Z. This equates (c(Y,Z) ⊗ id on X)c(X,Y ⊗ Z) with c(X,Z ⊗ Y)(id on X ⊗ c(Y,Z)). Expand the two block crossings by the first hexagon. The composites exchange adjacent positions in the orders 121 and 212. At the level of ordinary swaps both convert (x,y,z) to (z,y,x). The formal statement checks the latter boundary bookkeeping.
-/

theorem ribSwaps {D : Type} (p : D × D × D) :
    ribLeftSwap (ribRightSwap (ribLeftSwap p)) =
      ribRightSwap (ribLeftSwap (ribRightSwap p)) := by
  rfl

/-!
## The rotation law

A twist θ is a natural invertible endomorphism of the identity, trivial on I, satisfying the balancing equation

θ on X ⊗ Y = c(Y,X)c(X,Y)(θ on X ⊗ θ on Y).

A ribbon category is rigid and braided with such a twist, satisfying in addition θ on X∨ = (θ on X)∨. For linear categories over a field, dualizing a scalar multiple of an identity preserves the scalar. It does not take its inverse or its complex conjugate. Thus a twist on a self-dual simple object need not have order two.

**Lemma 33.2 · Moving a twist through a cut.** If a simple summand Z occurs in X ⊗ Y and the twists on X,Y,Z are scalar, then double braiding acts on its inclusion by the ratio of the output twist to the two input twists.

**Proof.** Naturality transports the twist on X ⊗ Y across the inclusion and replaces it by the twist on Z. Balancing identifies the same composite with double braiding times the product of the two input scalars. Divide by that nonzero product. For monomial twists the exponent is z−x−y. Resolving a triple tensor product in stages gives an exponent independent of the intermediate labels, as verified here.
-/

theorem ribTwistTelescopes (x y z u v t : Int) :
    (u-x-y)+(t-u-z) = (v-y-z)+(t-x-v) := by omega

/-!
## A canonical trace

The braiding and twist convert a left bend into a right bend. One useful convention defines right evaluation from X ⊗ X∨ to I by first twisting X, then applying c(X,X∨) and the left evaluation. The matching right coevaluation from I to X∨ ⊗ X uses left coevaluation, the inverse crossing with that output order, and the inverse twist on X. Its two snake identities follow by sliding the twist across the crossing, cancelling it with its inverse and straightening the dual bends. In these conventions the trace of f on X is right evaluation after (f ⊗ id on X∨) after left coevaluation.

Equivalently the braiding determines the Drinfeld map from X to its double dual by creating the pair X∨,X∨∨ on the right, crossing X with X∨ and evaluating. Composing this map with θ gives the pivotal identification with the double dual. Ribbon compatibility ensures that the traces obtained by closing on the two sides coincide. In pictures move the cut past the cup and then the cap. The twist on the returning strand is exactly the dual twist, so the two closures agree. This is the spherical property.

**Exercise 33.3 · Trace on a direct summand.** Let i from Y to X and p from X to Y satisfy pi = id on Y. Show that the trace on X of ip equals the dimension of Y, defined as its identity trace.

**Solution.** Slide i around the cut using the defining pairing property for the dual map, first through the cap and then through the cup. Naturality of the twist and braiding allows the same slide through the right bend. This proves cyclicity even for maps between different objects. The result is the trace on Y of pi, hence its dimension. The elementary check expresses the argument using two trace functionals on composites with different domains.
-/

theorem ribCyclicRetract {A B K : Type}
    (trA : A → K) (trB : B → K) (ip : A) (pi unitB : B)
    (cyc : trA ip = trB pi) (h : pi = unitB) :
    trA ip = trB unitB := by rw [cyc,h]

/-!

**Exercise 33.4 · A parity change.** Assume simple objects are graded by parity and every nonzero fusion channel preserves the sum of parities. Multiply the twist on each odd simple by −1. Check the balancing condition and explain the effect on the trace.

**Solution.** The output sign equals the product of the two input signs. Applying this to every simple summand preserves the balancing equality. If duals have the same parity, dual compatibility holds as well. The formula for right evaluation contains one twist, so dimensions on odd colors also change sign. This is how one passes from signed brackets to positive dimensions at the chosen unitary level.
-/

theorem ribParityBalance (a b c : Nat)
    (h : c%2 = (a+b)%2) :
    (c%2 = 1) ↔
      (a%2 = 1 ∧ b%2 = 0) ∨ (a%2 = 0 ∧ b%2 = 1) := by
  omega

/-!
# 34. The Reshetikhin–Turaev functor on tangles

We can now turn a colored tangle into an actual morphism. The procedure has three logically separate parts. First a choice of slices produces an expression. Then coherence proves independence of the slices. Finally framed isotopy invariance makes the expression a function of the tangle itself. Keeping the three steps separate is useful when testing a proposed new family of crossing matrices.

**Figure 34 · From a diagram to a morphism.** A height decomposition lists elementary pieces. Tensor products act across a level and composition acts between levels.

## Objects and elementary pieces

Take a ribbon category and select colors in it. Boundary points are ordered, oriented and colored. An upward point of color X contributes X to the ordered tensor product, and a downward point contributes X∨. A horizontal slice with no points contributes the unit. In a framed drawing, a narrow band around each strand records the framing. Band rotations relative to the plane may be recorded explicitly by integer twists. Reversing an orientation replaces the corresponding color by its dual using the pivotal identification when necessary.

Put the drawing in generic height so crossing levels, local extrema and twist marks are separated. Read from bottom to top. A crossing is the braiding or the inverse of the oppositely ordered braiding. Minima and maxima are the cups and caps in the two orders of Chapter 33. A full positive rotation is θ and a negative one is its inverse. In a slice with unused strands, tensor the indicated morphism with identity maps on those strands. One may also include rectangular coupons carrying specified morphisms, provided the labels and orders of all incident points match.

**Lemma 34.1 · Interchange of disjoint slices.** Switching the heights of two independent elementary operations makes no change to the evaluated morphism.

**Proof.** On adjacent tensor blocks the operations have forms f ⊗ id and id ⊗ g with their intermediate types determined by f and g. Either composite equals f ⊗ g by interchange and the unit laws for composition. Insert identities on all other blocks. In a non-strict category use the coherent parenthesis maps. The coordinate case below permits the two operations to change both input types.
-/

theorem ribDisjoint {A B C D : Type} (f : A → C) (g : B → D)
    (x : A × B) :
    Prod.map f (id : D → D) (Prod.map id g x) =
      Prod.map (id : C → C) g (Prod.map f id x) := by
  rfl

/-!
## What the isotopy theorem supplies

We use the ribbon graph theorem of Reshetikhin and Turaev in its graphical form. The assignment of objects and elementary maps above extends to a monoidal functor from colored oriented framed tangles, with compatible coupons when present, to the given ribbon category. Its value depends only on framed isotopy relative to the boundary. The topological assertion that the local moves suffice is an input here. The following checks explain how its algebraic hypotheses enter.

A birth of two neighboring critical points on a strand gives a snake, so it changes no value. A cancellable pair of crossings gives an inverse pair. The three-strand move is the naturality calculation of Chapter 33. Sliding a crossing past a bend uses naturality with evaluation or coevaluation and the block hexagon. A twist of two parallel ribbons resolves by balancing, and moving a twist past a bend uses dual compatibility. A single isolated curl changes the framing and acts by a twist. Treating it as an identity in arbitrary framed diagrams would contradict the fundamental bracket calculation.

-/

def ribRun {S : Type} (m : List (S → S)) (x : S) :=
  m.foldl (fun s f => f s) x

/-!

**Proposition 34.2 · Stacking as functoriality.** Fix an evaluation of two composable colored tangles. Their stack evaluates to the composite of the evaluations, and the value is independent of the parenthesization of a stack of three.

**Proof.** Choose the joining boundary as a regular slice. The ordered list of maps is exactly the lower list followed by the upper list. Composition gives the assertion by associativity. Changing the slicing near that boundary uses the preceding independence and the ribbon graph theorem. An empty list gives an identity. The formal model proves the concatenation identity for any list of operations on a common state type.
-/

theorem ribStack {S : Type} (u v : List (S → S)) (x : S) :
    ribRun (u ++ v) x = ribRun v (ribRun u x) := by
  simp [ribRun, List.foldl_append]

/-!
## Cutting a link

A closed colored ribbon evaluates to an endomorphism of I. Assume the category is linear over a field and End(I) is that field. Then the value is a scalar and disjoint union is multiplication. If a component colored by an absolutely simple object X is cut, the resulting map is a scalar multiple of its identity. The closed answer is that scalar times the categorical dimension of X. This explains the reduced invariant of Chapter 29 independently of the planar projector description.

**Exercise 34.3 · When is reduction reversible?** Given the closed scalar and the dimension, decide when they determine the scalar of the cut tangle by division. Give a model of the obstruction at dimension zero.

**Solution.** A nonzero field dimension is invertible. When the dimension vanishes all scalar identities close to the same zero, so this procedure loses all information. For two integers model the scalar multiples zero and one, and show that their closures agree exactly at dimension zero. A separate definition of a reduced invariant can still use the open tangle if the category retains that object.
-/

theorem ribLostScalar (d : Int) :
    0*d = 1*d ↔ d = 0 := by simp [eq_comm]

/-!

**Exercise 34.4 · Moving a basepoint.** For a sequence of endomorphisms cut the closed ribbon just before a block u or just after it. Express the relation between the resulting open maps and prove equality of their traces. Must the open maps coincide?

**Solution.** Write v for the remaining block. The open maps are vu and uv. Their traces agree by cyclicity, even when neither block is invertible. They need not be equal. For example, on the three-position one-through ideal take the two turn generators in different orders. The top positions differ while both closures have one circle. This illustrates exactly the amount of independence supplied by the trace.
-/

theorem ribCutChoice :
    let p := ribTurn false
    let q := ribTurn true
    ribJoin p q ≠ ribJoin q p ∧
      ribClosedThree (ribJoin p q) = ribClosedThree (ribJoin q p)
    := by decide

/-!
# 35. The tensor product for quantum sl₂

The same crossing and loop rules arise from a deformation of the enveloping algebra of sl₂. The key structure for this purpose is its coproduct. An algebra by itself acts on each representation. A coproduct tells us how it acts on the tensor product of two representations. The choice of coproduct matters for every matrix entry that follows.

## Generators and weights

Work over the rational function field in A, with q = A². The algebra U has generators E,F,K,K⁻¹. The K symbols are mutually inverse, and the other relations are

KEK⁻¹ = q²E,   KFK⁻¹ = q⁻²F,   EF−FE = (K−K⁻¹)/(q−q⁻¹).

In a type one weight module K is diagonal with eigenvalues qʲ for integral j. On the weight j space the final right-hand side acts by the quantum integer Q(j). The first two relations imply that E raises the weight by two and F lowers it by two. We use finite-dimensional modules of this kind for generic q. The weight labels are unambiguous because distinct integral powers are distinct rational functions.

Put ΔK = K ⊗ K and choose

ΔE = E ⊗ K + 1 ⊗ E,   ΔF = F ⊗ 1 + K⁻¹ ⊗ F.

The counit sends K to 1 and E,F to zero. In particular a tensor of weight vectors has weight the sum of its weights. On such a tensor E can act in either position, with a power of q from the second weight in the first term. This asymmetry will account for the visibly asymmetric cup matrix in Chapter 36.

**Lemma 35.1 · The commutator survives the tensor product.** These assignments respect the defining relations and hence extend to an algebra map Δ from U to U ⊗ U.

**Proof.** Conjugating the two E summands by K ⊗ K multiplies each by q², and conjugating the F summands gives q⁻². In the commutator of ΔE and ΔF the terms on disjoint factors commute. The other cross terms cancel since EK⁻¹ = q²K⁻¹E and KF = q⁻²FK. What remains is (EF−FE) ⊗ K + K⁻¹ ⊗ (EF−FE). Multiply by q−q⁻¹. The middle terms −K⁻¹ ⊗ K and K⁻¹ ⊗ K cancel, leaving K ⊗ K − K⁻¹ ⊗ K⁻¹. This is exactly the required numerator. The formal calculation checks that cancellation for arbitrary four tensor entries in a scalar evaluation.
-/

theorem ribCommTensor (k l ki li : Int) :
    (k-ki)*l+ki*(l-li) = k*l-ki*li := by
  rw [Int.sub_mul, Int.mul_sub]
  omega

/-!
## Three tensor factors

To define an action on a triple tensor we need both possible iterated coproducts to agree. On K the result is the obvious triple. For E the result in either order is

E ⊗ K ⊗ K + 1 ⊗ E ⊗ K + 1 ⊗ 1 ⊗ E.

For F it is F ⊗ 1 ⊗ 1 + K⁻¹ ⊗ F ⊗ 1 + K⁻¹ ⊗ K⁻¹ ⊗ F. Equality on generators suffices because both maps are algebra maps. This proves coassociativity. Applying the counit to either leg of a coproduct returns the original generator.

**Proposition 35.2 · A weighted sum rule.** On a tensor of weight vectors the coefficient of an E acting in position i is q raised to the sum of all weights strictly to its right. The coefficient for F is q raised to the negative sum strictly to its left.

**Proof.** The two-factor formula starts the induction. Append a last vector of weight z. Every old E term gains the factor qᶻ, and the new E term has coefficient one. For F every old term is unchanged and the new term acquires the inverse total K eigenvalue of the preceding block. This gives the claim. The check expresses the exponent addition for arbitrary concatenated blocks of weights.
-/

theorem ribWeightBlock (u v : List Int) :
    (u ++ v).sum = u.sum+v.sum ∧
    -(u ++ v).sum = -u.sum-v.sum := by
  rw [List.sum_append]
  omega

/-!
## Dual action and the antipode

Define an anti-homomorphism S by S(K) = K⁻¹, S(E) = −EK⁻¹, S(F) = −KF. Reversing products, the images satisfy the reversed defining relations. For instance S(F)S(E)−S(E)S(F) = KFEK⁻¹−EF = FE−EF. Multiplying either leg of the coproduct by its antipode partner now gives the counit times one. On E this says S(E)K + E = 0 and EK⁻¹ + S(E) = 0. On F it says S(F)+KF = 0 and F+K⁻¹S(F) = 0.

On the ordinary vector-space dual set (xφ)(v) = φ(S(x)v). Reversal of products is exactly what makes this a left action. Invariance of the evaluation follows from the first antipode identity and invariance of coevaluation from the other. Thus duals in the representation category have a concrete construction.

-/

def ribDegree (a b : Nat) : Int := 2*(a : Int)-2*(b : Int)

/-!

**Exercise 35.3 · The square of reversal.** Compute S² on all generators. Give its action by conjugation on a word with a letters E and b letters F.

**Solution.** Applying the anti-homomorphism twice gives S²(E) = KEK⁻¹ and S²(F) = KFK⁻¹. The same conjugation fixes K. Each E contributes exponent 2 and each F contributes −2. This is additive on concatenation, as is required of an algebra automorphism. It also predicts the weight change from applying the word to a vector.
-/

theorem ribWordDegree (a b c d : Nat) :
    ribDegree (a+c) (b+d) = ribDegree a b + ribDegree c d := by
  unfold ribDegree
  omega

/-!

**Exercise 35.4 · A first nonsymmetric tensor action.** On the fundamental module take vectors plus and minus of weights 1 and −1, with E sending minus to plus and killing plus. Compare E on plus-minus and minus-plus. Is the ordinary flip an intertwiner?

**Solution.** The first input contributes one copy of plus-plus from the second position. The second input contributes q copies from the first position. Since the flip fixes plus-plus and q differs from one generically, the two orders disagree. The example below compares the two formulas for any integral test parameter distinct from one. We will replace the flip by a genuine crossing intertwiner.
-/

theorem ribFlipObstruction (q : Int) (h : q ≠ 1) :
    (0*q+1 : Int) ≠ 1*q+0 := by
  simp [Ne.symm h]

/-!
# 36. A cup, a cap and a quantum crossing

We will realize the whole planar matching category on tensor powers of a single two-dimensional module. The construction will also produce a nontrivial braid matrix on four basis states. No universal R-matrix is needed for this computation. The snake equations and one rank-one operator carry all of the algebra.

## The invariant line

Let V have basis plus and minus, with K acting by q and q⁻¹, respectively. Set E(minus) = plus and F(plus) = minus, with the other two values zero. The commutator acts by 1 and −1 on these basis vectors, as required since Q(1) = 1 and Q(−1) = −1. Weight changes verify the conjugation relations.

Abbreviate the tensor basis in order by pp, pm, mp, mm. A vector fixed by K ⊗ K must lie in the span of pm and mp. For a pm + b mp, the E image is (a+qb)pp and the F image is (a+qb)mm. Thus the line annihilated by both is spanned by

U = pm − q⁻¹ mp.

We use U as the image of 1 under a cup. For the cap C choose C(pm) = −q, C(mp) = 1 and zero on pp and mm. To check its invariance, the only E image to inspect is E(mm) = q⁻¹ pm + mp, and the only F image is F(pp) = mp + q⁻¹ pm. Both give zero under C. The weight condition is automatic.

**Lemma 36.1 · The two zigzags.** These maps make V self-dual, and the closed circle is δ = −q−q⁻¹.

**Proof.** The cup coefficient matrix has off-diagonal entries 1 and −q⁻¹. The cap has off-diagonal entries −q and 1. Their two products are the identity, as in Chapter 32. In the closed circle the off-diagonal entries at matching positions multiply instead, giving −q−q⁻¹. The check denotes the inverse by r and records both inverse products together with the loop scalar. The same formulas work over the Laurent coefficient ring.
-/

theorem ribCupTest (q r : Int) (h : q*r = 1) :
    (-r)*(-q) = 1 ∧ (-q)*(-r) = 1 ∧
    1*(-q)+(-r)*1 = -q-r := by
  simp [Int.neg_mul_neg, Int.mul_comm r q, h, Int.sub_eq_add_neg]

/-!
## The rank-one endomorphism

Compose the cup after the cap, obtaining e(x) = C(x)U. Thus e(pp) = e(mm) = 0, e(pm) = −q pm + mp and e(mp) = pm − q⁻¹ mp. Since C(U) = δ, applying e twice multiplies its first value by δ. On three positions the adjacent triple relation follows by straightening two snakes. Hence the assignment of this operator to each adjacent pair extends the planar matching rules to genuine intertwiners.

**Proposition 36.2 · The local braid matrix.** The positive crossing B = A·1 + A⁻¹e acts on pp and mm by A. On the remaining inputs it satisfies B(pm) = A⁻¹ mp,   B(mp) = A⁻¹ pm + (A−A⁻³)mp.

**Proof.** Substitute the two nonzero columns of e just computed. On pm the diagonal coefficient A−A⁻¹q is zero, and the diagonal coefficient on mp is A−A⁻¹q⁻¹. The braid relation and inverse follow from the matching calculation in Chapter 23. All entries are intertwiners by construction. To avoid fractions the formal check scales B by A, so its middle block has rows (0,1) and (1,q−q⁻¹).
-/

theorem ribScaledBlock (q r x y : Int) :
    (q*x+(-q*x+y),q*y+(x-r*y)) = (y,x+(q-r)*y) := by
  rw [Int.sub_mul, Int.neg_mul]
  congr 1 <;> omega

/-!
## Why this crossing works

A useful independent test is to apply the crossing to E(mm). In coordinates on the middle block this vector is (q⁻¹,1). The scaled matrix sends it to (1,q), which equals q times the original vector. This agrees with E applied after the scaled crossing on mm. By contrast the ordinary flip would send it to (1,q⁻¹). The braid contains exactly the diagonal correction needed to compensate for the asymmetry of the coproduct.

A reader familiar with U representations may expect the trace of V to be q+q⁻¹. The distinction is in the pivotal structure. The present choice identifies V with its dual by the displayed cap and uses the unoriented planar bends. It carries the signed loop. The fundamental twist and signed dimension are correlated, and both will be changed together when we adopt positive SU(2) data.

-/

def ribMiddle (q r x y : Int) := (y,x+(q-r)*y)

/-!

**Exercise 36.3 · Two eigenlines.** Find eigenvectors for the scaled crossing on the middle block, and determine when the displayed eigenlines become the same.

**Solution.** The columns (r,1) and (1,−r), where r = q⁻¹, have eigenvalues q and −r. The second vector is the invariant cup. The determinant of the columns is −r²−1, zero exactly when q² = −1. This is the same condition as δ = 0. At a collision the matrix still has off-diagonal entry one and therefore cannot be scalar. The verification checks both eigenvector equations algebraically.
-/

theorem ribCrossEigen (q r : Int) (h : q*r = 1) :
    ribMiddle q r r 1 = (q*r,q) ∧
    ribMiddle q r 1 (-r) = (-r,(-r)*(-r)) := by
  simp [ribMiddle, Int.mul_neg, Int.neg_mul, Int.sub_mul, h]
  <;> omega

/-!

**Exercise 36.4 · Three heights.** Suppose a cup contributes a fixed vector u and a cap computes a scalar function C satisfying C(au) = aC(u). Compute the effect of applying the cup-cap endomorphism twice to a general vector x. Identify the only homogeneity assumption needed.

**Solution.** The first application gives C(x)u. The next gives C(C(x)u)u = C(x)C(u)u. Homogeneity on the one-dimensional image suffices. At the level of the cap coefficients the following calculation expresses the same rule without requiring additivity on the ambient space.
-/

theorem ribRankOne {D : Type} (cup : Int → D) (cap : D → Int)
    (δ : Int) (h : ∀ t, cap (cup t) = t*δ) (x : D) :
    cup (cap (cup (cap x))) = cup (cap x * δ) := by
  rw [h]

/-!
# 37. The irreducible behind a color

We have labeled a projector by an integer and built intertwiners on powers of V. It remains to identify the module living in that projector. The main issue is to exclude extra lower-weight vectors. An elementary word argument will do this and will also show that no general semisimplicity theorem is needed for the tensor powers under consideration.

## A highest weight string

For n nonnegative let V(n) have basis v₀ through vₙ, of weights n−2j at index j. Take

Fvⱼ = Q(j+1)vⱼ₊₁,   Evⱼ = Q(n−j+1)vⱼ₋₁,

with vectors outside the index range set to zero. The K relations follow from the weight shift. The commutator on the jth vector has coefficient Q(j+1)Q(n−j) − Q(j)Q(n−j+1). This equals Q(n−2j) by the identity below. At the two ends the same computation holds since Q(0) vanishes.

**Lemma 37.1 · A quantum determinant.** For integers a,b one has Q(a+1)Q(b) − Q(a)Q(b+1) = Q(b−a).

**Proof.** Multiply by (q−q⁻¹)² and expand the two products of numerators. The extreme powers q to the exponents a+b+1 and −a−b−1 cancel. The four remaining terms group as (q−q⁻¹)(q to the power b−a minus q to the power a−b). Divide by the common factor. The check identifies the paired middle exponents after the extreme terms have disappeared.
-/

theorem ribQuantumDet (a b : Int) :
    -(a+1)+b = b-a-1 ∧ a+1-b = a-b+1 ∧
    -a+(b+1) = b-a+1 ∧ a-(b+1) = a-b-1 := by omega

/-!
For generic q the eigenvalues of K on these basis vectors are distinct. Any nonzero invariant subspace contains some basis vector, by applying a polynomial in K that projects onto a nonzero weight component. All connecting coefficients along the string are nonzero. Moving with E and F therefore gives every basis vector. This proves irreducibility.

## Common kernels of the caps

In the nth tensor power of V let W be the intersection of all adjacent cap kernels. The image of fₙ lies in W by turn annihilation. Conversely every nonidentity bare matching on n positions has an innermost input cap. It vanishes on W. Since the straight coefficient of fₙ is one, fₙ acts on W by the identity. Its image is exactly W.

Write an arbitrary vector as a linear combination of words of length n in plus and minus. For each pair of neighboring positions and for every fixed surrounding word, the cap equation reads

coefficient of mp = q times coefficient of pm.

Fix j minus signs. Every word can be sorted to all plus signs followed by the j minus signs by swapping adjacent mp pairs. Each swap removes one inversion, where an inversion is a minus preceding a plus. Thus all coefficients are determined by the coefficient of the sorted word. Conversely assigning q to the inversion power gives a nonzero solution because an adjacent exchange changes only the inversion of those two letters. Consequently W has one dimension for each j, hence n+1 dimensions.

-/

def ribWeight (n j : Nat) : Int := (n : Int)-2*(j : Int)

/-!

**Proposition 37.2 · The image is V(n).** The highest all-plus tensor generates W and the resulting module is isomorphic to the string V(n).

**Proof.** Starting with the all-plus tensor u₀, form uⱼ₊₁ = Fuⱼ divided by Q(j+1). These vectors stay in W because every cap is an intertwiner. The relation EF = FE + Q(weight) on a weight vector and the determinant identity give inductively Euⱼ₊₁ = Q(n−j)uⱼ. The induction starts with Eu₀ = 0. None of the first n+1 vectors can vanish, since raising back yields a nonzero multiple of u₀. They have distinct weights, fill W and satisfy exactly the string formulas. The next lowering vanishes by absence of a further weight. The check tracks the weight change and distinctness independently of coefficients.
-/

theorem ribWeightString (n j i : Nat) :
    ribWeight n (j+1) = ribWeight n j - 2 ∧
    (ribWeight n j = ribWeight n i ↔ j = i) := by
  unfold ribWeight
  omega

/-!
## The Clebsch–Gordan rule

The general product of colors a and b has precisely the labels a+b−2j for j between 0 and the smaller input, each once. Here is a short proof. Assume a at least b. In the polynomial ring of the annulus multiply Sₐ by Sᵦ. At b = 0 the claim is immediate. At b = 1 it is fundamental fusion. To pass from b to b+1 with b smaller than a, multiply the current sum by z and subtract the previous sum. Each interior label occurs twice after multiplication, then once after subtraction. The two new outer labels occur once. The lower edge before the move was a−b positive, so the z recursion applies even there.

The classes of the simple colors are linearly independent in the split Grothendieck group because one can count multiplicities by taking Hom from each simple. The same recursion in that group therefore gives a genuine decomposition. Applying the tensor functor of Chapter 36 turns it into the asserted decomposition of V(a) ⊗ V(b).

**Exercise 37.3 · Count dimensions without summing a series.** Check that the dimensions of the channels sum to (a+1)(b+1) when a is at least b.

**Solution.** Pair j with b−j. The dimensions are a+b−2j+1 and a−b+2j+1, totaling 2(a+1). Summing the paired identity over all b+1 indices counts every summand twice, even if a middle index is fixed. Divide by two. The check proves the pairing equality with integral indices.
-/

theorem ribPairDimensions (a b j : Int) :
    (a+b-2*j+1)+(a+b-2*(b-j)+1) = 2*(a+1) := by omega

/-!

**Exercise 37.4 · A weight vector on three strands.** Write the word coefficients of weight one in the image of f₃, normalizing ppm to have coefficient one. Explain both cap equations.

**Solution.** There is one minus. Moving it left multiplies a coefficient by q. The vector is ppm + q pmp + q² mpp. On the first pair the pmp and mpp contributions cancel since the cap weights pm by −q and mp by one. On the second pair the same happens for ppm and pmp. The vector lies in the four-dimensional irreducible and has nonzero weight.
-/

theorem ribThreeWeight (q : Int) :
    (-q)*q+q*q = 0 ∧ (-q)*1+q = 0 := by
  rw [Int.neg_mul]
  omega

/-!
# 38. Roots of unity and the negligible ideal

At a root of unity two things happen at neighboring indices. A projector that still makes sense acquires trace zero. The next recursive formula then asks for division by zero. The finite theory is obtained by removing morphisms that all possible trace tests fail to detect. This removes the first object and eliminates the need to construct the second.

## The last defined strand count

Let k be a positive integer and h = k+2. Use complex coefficients and set A = exp(πi/(2h)), q = A² = exp(πi/h). Then q has order 2h. The quantum integer is Q(r) = sin(rπ/h)/sin(π/h), so Q(r) vanishes exactly at multiples of h. In the bracket normalization dₙ = (−1)ⁿ Q(n+1). It follows that d₀ through dₖ are nonzero and dₖ₊₁ vanishes.

Build the matching category directly at these scalars. Specialize the recursive projectors only as far as their formulas permit. In particular the denominator for the last step to fₖ₊₁ is dₖ. All corner calculations through this stage remain valid. We make no assumption that generic direct sums split after arbitrary specialization.

**Lemma 38.1 · The first zero.** For 0 ≤ n ≤ k+1 the trace dₙ vanishes exactly at n = k+1. The projector fₖ₊₁ exists and is nonzero in the specialized matching category.

**Proof.** In the given range n+1 lies between 1 and h, so h divides it just at h itself. The preceding denominators are therefore nonzero. The recursion preserves straight coefficient one by the through-count argument, proving that the last projector is nonzero. The formal statement gives the divisibility criterion without relying on a fixed numerical level.
-/

theorem ribFirstZero (k n : Nat) (h : n ≤ k+1) :
    k+2 ∣ n+1 ↔ n = k+1 := by
  constructor
  · intro a
    have b := Nat.le_of_dvd (by omega : 0 < n+1) a
    omega
  · intro a
    rw [a]
    exact Nat.dvd_refl _

/-!
## Testing against reverse arrows

In a linear spherical category a morphism f from X to Y is called negligible if for every g from Y to X the trace of gf is zero. These morphisms form a linear subspace in each Hom space. They form a two-sided ideal by cyclicity. Indeed a test against afb can be rewritten as a test against f with the other factors absorbed into the reverse map. They are also stable under tensor product with an identity. To test f ⊗ id on Z against a map from Y ⊗ Z to X ⊗ Z, close the Z strand first. The result is a reverse map from Y to X. The total trace is exactly its pairing with f, hence zero. Sphericality or the braiding gives the same assertion for a left tensor factor. Composition then allows any tensor factor.

The quotient keeps the same objects and replaces each Hom space by the quotient by this negligible subspace. Composition and tensor descend by the ideal properties just proved. Cups, caps, crossings and twists retain their equations. The trace of a closed diagram is unchanged since a negligible scalar on the unit is zero by testing with the identity.

**Proposition 38.2 · A disappearing simple.** Suppose all endomorphisms of a nonzero object X are scalars. Then its identity is negligible precisely when its dimension is zero. In particular Pₖ₊₁ becomes a zero object in the quotient.

**Proof.** Testing against the identity gives necessity. Conversely every test is a scalar multiple of the dimension, by the assumed endomorphism property. The proof with innermost caps still gives this property for Pₖ₊₁, since δ is nonzero and all required projectors exist. Its trace is zero. An object whose identity is zero admits only zero maps to and from every object. The arithmetic model checks the universal scalar test.
-/

theorem ribZeroSimple (d : Int) :
    (∀ x : Int, x*d = 0) ↔ d = 0 := by
  constructor
  · intro h
    simpa using h 1
  · intro h x
    rw [h, Int.mul_zero]

/-!
## A finite semisimple category

For 0 ≤ n ≤ k the surviving colors have distinct simple endomorphism blocks. No nonzero scalar on one of them is negligible, and the zero Hom spaces between different colors stay zero. Fundamental fusion survives up to n = k because that step used only dₖ in the final denominator. At n = k its upper summand is zero, so one obtains Pₖ ⊗ P₁ ≅ Pₖ₋₁. At zero only the upper neighbor occurs.

Inductively every tensor power decomposes into sums of the k+1 surviving colors. All idempotents on such sums split by ordinary matrix algebra. Thus after allowing sums and splitting idempotents the quotient is finite semisimple. This argument takes place in the matching model. It does not assert semisimplicity of the entire category of modules of a specialized quantum enveloping algebra. In that larger setting one must specify a suitable subcategory such as tilting modules and the corresponding quotient.

**Exercise 38.3 · Zero dimension without negligibility.** At k = 1 the signed dimensions of P₀ and P₁ are 1 and −1. Show that the identity of their sum has trace zero and survives the quotient.

**Solution.** The two identity traces add to zero. As a reverse map take projection onto the first summand followed by its inclusion. Pairing it with the identity gives the trace one of that summand. Hence the identity is detected. The simple endomorphism hypothesis of the proposition cannot be dropped.
-/

theorem ribSumVisible :
    (1 : Int)+(-1) = 0 ∧ (1 : Int)*1+0*(-1) ≠ 0 := by
  decide

/-!
-/

def ribLevelTwoStep (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.2.1,x.1+x.2.2,x.2.1)

/-!

**Exercise 38.4 · Top boundary at level two.** Compute the decomposition of four fundamental strands after the quotient at k = 2. Compare with the generic answer.

**Solution.** After two steps the colors are 0 and 2. Both give just color 1 at the third step. Each of those two copies gives 0 and 2 at the fourth. Hence the surviving multiplicities are two copies of each even color, and the dimension of the resulting endomorphism algebra is eight. The generic value was fourteen. Deleting only the color four block at the final step would miss paths that went above the boundary earlier and later returned.
-/

theorem ribBoundaryWalk :
    let f := ribLevelTwoStep
    f (f (f (f (1,0,0)))) = (2,0,2) ∧ 2^2+2^2 = (8 : Nat)
    := by decide

/-!
# 39. Reflection and truncated SU(2) fusion

The top boundary of the fundamental walk determines products of every pair of colors. A common tempting rule is to multiply generically and discard all labels above k. It fails even for the square of the highest color, which must collapse to the unit. The correct operation reflects the high terms and cancels some lower ones.

## The fusion ring

Let R be the free abelian group on the simple classes of the semisimple quotient, with direct sum as addition and tensor product as multiplication. Write z for the fundamental class. The simple class of color n is Sₙ(z) for 0 ≤ n ≤ k. At the upper boundary zSₖ = Sₖ₋₁, which is equivalent to Sₖ₊₁ = 0. Thus the polynomial ring with integer coefficients modulo the ideal generated by Sₖ₊₁ maps onto R.

There are no further relations. The polynomial Sₖ₊₁ is monic of degree k+1, so division leaves a remainder of degree at most k with integral coefficients. The monic polynomials S₀ through Sₖ are a triangular basis for these remainders. Their images are precisely the simple classes, linearly independent by the direct-sum multiplicities. The surjection is therefore an isomorphism. Higher S symbols used below always mean polynomials evaluated in R. They do not require nonexistent projector formulas.

**Lemma 39.1 · Reflection at the wall.** In R one has S(k+1+j) = −S(k+1−j) for 1 ≤ j ≤ k+1, with parentheses indicating the index of the polynomial.

**Proof.** At j = 1 use Sₖ₊₂ = zSₖ₊₁−Sₖ = −Sₖ. The same reflection equality holds at j = 0 since the wall value is zero. If two successive terms on opposite sides are negatives, the recurrence gives the next equality because it can run in either direction. This proves the assertion by induction. Thus a term indexed by c above the wall contributes the negative of label 2k+2−c. The formal calculation checks the recurrence step with integer coefficients.
-/

theorem ribReflectStep (z p r u v : Int)
    (hp : p = -u) (hr : r = -v) :
    z*p-r = -(z*u-v) := by
  rw [hp, hr, Int.mul_neg]
  omega

/-!
## Which channels survive?

Assume a ≥ b. Start with the polynomial identity for Sₐ Sᵦ proved in Chapter 37. Its terms run from a−b to a+b by steps of two. If a+b ≤ k we are done. If a+b = k+1 the top term vanishes and the surviving maximum is k−1. For larger sums the terms above k+1 reflect down, with a minus sign, into the same arithmetic progression. The smallest reflected index is 2k+2−a−b. It is at least a−b+2 because a ≤ k.

To see that the cancellation has no gaps, take a label c in the generic progression at most k and at least 2k+2−a−b. Its partner 2k+2−c lies above the wall and is at most a+b. It has the same parity since the reflection constant is even. Conversely every term above the wall has just such a partner. The fixed wall term, if present, was already zero. Hence the last surviving label is 2k−a−b.
-/

def RibChannel (k a b c : Nat) : Prop :=
  a ≤ k ∧ b ≤ k ∧ c ≤ k ∧
  a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧
  a+b+c ≤ 2*k ∧ (a+b+c)%2 = 0

/-!

**Theorem 39.2 · Truncated fusion.** At level k the product of a and b contains c with multiplicity one precisely when the three labels lie between 0 and k, satisfy the triangle inequalities, have even sum and have sum at most 2k. All other multiplicities vanish.

**Proof.** The surviving progression just established runs from the absolute difference of a and b to the smaller of a+b and 2k−a−b. Its parity is that of a+b. Rewriting these bounds gives the symmetric conditions, and every surviving term appeared once. Since the category is semisimple this equality of classes determines the actual multiplicities. The verification proves equivalence of the symmetric channel test and the ordered bounds for a ≥ b, including the implied cutoff c ≤ k.
-/

theorem ribBounds (k a b c : Nat) (h : b ≤ a) (g : a ≤ k) :
    RibChannel k a b c ↔
      a-b ≤ c ∧ c ≤ min (a+b) (2*k-a-b) ∧
      c%2 = (a+b)%2 := by
  unfold RibChannel
  omega

/-!
## Consequences at the endpoints

The criterion is symmetric in all three labels. This is the numerical counterpart of bending any leg of an invariant trivalent vertex to the other side, since all the simple colors are self-dual. For each admissible triple the corresponding trivalent Hom space is one-dimensional. A choice of basis for it is additional data. The fusion coefficients alone cannot fix the scalar of a chosen trivalent graph or a change of basis between two association orders.

**Exercise 39.3 · A simple of order two.** Prove that tensoring by k sends b to k−b. Deduce its square and explain why its dimension in the positive convention must be one.

**Solution.** The triangle inequality k ≤ b+c and the perimeter condition k+b+c ≤ 2k force equality b+c = k. The parity condition is automatic, and the remaining inequalities follow from the label bounds. Applying the rule twice restores b, in particular sending the square of k to 0, the unit. Its positive dimension squares to one by multiplicativity and so equals one.
-/

theorem ribSimpleCurrent (k b c : Nat) (h : b ≤ k) :
    RibChannel k k b c ↔ c = k-b := by
  unfold RibChannel
  omega

/-!

**Exercise 39.4 · A level-five product.** Decompose the product of colors four and three at level five. Display the reflected and cancelled terms, and compare with the rule that only discards high labels.

**Solution.** The generic list is 1,3,5,7. The wall is at 6. The label 7 reflects to 5 with a minus sign, leaving 1 and 3. Discarding 7 alone would retain a false extra copy of 5. The formal result tests the channel criterion for every nonnegative candidate, including labels outside the allowed interval.
-/

theorem ribLevelFive (c : Nat) :
    RibChannel 5 4 3 c ↔ c = 1 ∨ c = 3 := by
  unfold RibChannel
  omega

/-!
# 40. Positive dimensions and the SU(2) matrix

The surviving colors, the Hopf table and the twist give three concrete pieces of information for the three-manifold constructions to come. We first choose a compatible normalization. A change in dimension signs by itself would obscure the relation between a loop and a curl. We will change the pivotal and twist data together, leaving the braiding fixed.

## Changing the pivotal structure

Continue to use h = k+2, A = exp(πi/(2h)) and q = A². On the simple object of color n take the scalar ηₙ = (−1)ⁿ. By the even-sum condition on every admissible triple, the scalar on each output equals the product of those on the two inputs. Extend by direct sums. This gives a monoidal natural automorphism of the identity. Because all colors are self-dual the scalar on a dual agrees with the dual scalar.

Multiply the old twist by η. As in Chapter 33 this preserves balancing and dual compatibility and changes the pivotal trace on a color n by ηₙ. From this point write dₙ and θₙ for the positive-dimension normalization. The values are

dₙ = sin((n+1)π/h)/sin(π/h),   θₙ = Aⁿ⁽ⁿ⁺²⁾.

All numerator angles lie strictly between zero and π, so these dimensions are positive. The new twist still has modulus one. If a component in a diagram carries color n and framing w relative to zero, changing this convention introduces the trace sign ηₙ and the twist sign ηₙ raised to w. In particular two positive exchanges of two bands are unchanged as an operator, and their trace picks up exactly the two component signs.

**Lemma 40.1 · The positive Hopf table.** In the positive convention the unnormalized Hopf value on a,b is sin((a+1)(b+1)π/h) divided by sin(π/h).

**Proof.** Use the formula from Chapter 31 at the chosen root. The two component signs from the new trace cancel the original factor (−1)ᵃ⁺ᵇ. The remaining quantum integer evaluates to the stated ratio. Both colors are below the first vanishing dimension, and the Hopf computation is an identity of specialized diagrams on those surviving projectors. The check below verifies that the sign exponent is even for arbitrary colors of this zero-self-framed link.
-/

theorem ribHopfSign (a b : Nat) :
    ((a+b)+a+b)%2 = 0 := by omega

/-!
## Orthogonality without guessing the normalization

For indices r,s from 1 to h−1 form M(r,s) = sin(πrs/h). We compute the inner product of columns s and t. First sum over r = 0 through 2h−1. The terms at 0 and h vanish, and the terms at r and 2h−r coincide. This full sum is twice the desired one. Twice each product of sines is the cosine at the difference of the angles minus the cosine at their sum.

The sum of the cosines of πrj/h over the full range is 2h when j is divisible by 2h and zero otherwise. Indeed it is the real part of a geometric series whose ratio is a 2hth root of unity. In the range of s,t the sum s+t is strictly between 0 and 2h. Their difference is a multiple of 2h just when they agree. Consequently the inner product of the original columns equals h/2 when s = t and zero otherwise.

**Theorem 40.2 · The normalized S matrix.** Let D be the positive square root of the sum of dₙ² over the surviving colors. Then D = √(h/2) divided by sin(π/h). The Hopf table divided by D has entries S(a,b) = √(2/h) sin((a+1)(b+1)π/h). It is symmetric and orthogonal. In particular it is invertible, with square the identity.

**Proof.** Apply the column computation at s = t = 1 and divide by sin²(π/h) to obtain the formula for D². Divide every Hopf entry by the positive square root. The new columns have norm one and are mutually orthogonal by the same computation. Symmetry gives S² = 1. The verification isolates the frequency bounds that exclude all the unwanted full-period sums, with an integral multiplier j for a possible multiple of the period.
-/

theorem ribFrequencies (h s t j : Int)
    (a : 1 ≤ s) (b : s < h) (c : 1 ≤ t) (d : t < h)
    (p : s-t = (2*h)*j) :
    0 < s+t ∧ s+t < 2*h ∧ s = t := by
  refine ⟨by omega,by omega,?_⟩
  by_cases z : j = 0
  · rw [z, Int.mul_zero] at p
    omega
  rcases (show j < 0 ∨ 0 < j by omega) with m | m
  · have u := Int.mul_le_mul_of_nonneg_left
      (show j ≤ -1 by omega) (show 0 ≤ 2*h by omega)
    rw [Int.mul_neg, Int.mul_one] at u
    omega
  · have u := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ j by omega) (show 0 ≤ 2*h by omega)
    rw [Int.mul_one] at u
    omega

/-!
The unit row is dᵦ/D. In this self-dual family it makes no difference whether the definition of S dualizes one input. The invertible Hopf pairing is the nondegeneracy required for modularity. The surgery construction will use it to detect the unit channel inside an arbitrary color sum. The diagonal matrix of twists is often denoted T, subject to a possible global scalar in a linear representation of the torus mapping class group.

## Two first levels

-/

def ribSemion (p : Int × Int) := (p.1+p.2,p.1-p.2)

/-!

**Exercise 40.3 · The semion.** Evaluate the dimensions, twists and S matrix at k = 1. Determine the square of the matrix obtained by omitting its common normalizing factor.

**Solution.** Here h = 3 and both dimensions equal one. The nontrivial twist is A³ = i. The matrix is 1/√2 times the two rows (1,1) and (1,−1). The unnormalized matrix sends (x,y) to (x+y,x−y). Applying it twice gives (2x,2y). Fusion of the nontrivial simple with itself gives the unit while its double braiding in that channel is −1.
-/

theorem ribSemionSquare (x y : Int) :
    ribSemion (ribSemion (x,y)) = (2*x,2*y) := by
  simp only [ribSemion, Prod.mk.injEq]
  omega

/-!

**Exercise 40.4 · The level-two fusion graph.** At k = 2 compute the dimensions and twists, then show that tensoring by the fundamental object twice has the same effect on multiplicities as adding the identity operation to reversal of the three labels.

**Solution.** For h = 4 the dimensions are 1,√2,1 and the twists are 1, exp(3πi/8), −1. The fundamental square is the sum of labels 0 and 2 by the truncated rule. The latter reverses the labels by Chapter 39. On a multiplicity vector (x,y,z), the fundamental action is (y,x+z,y). Applying it twice gives (x+z,2y,x+z). These are the Ising fusion rules. Identical fusion rules in another category would still leave its twists and braiding to be determined.
-/

theorem ribIsingSquare (x y z : Nat) :
    ribLevelTwoStep (ribLevelTwoStep (x,y,z)) =
      (x+z,y+y,z+x) := by
  simp [ribLevelTwoStep, Nat.add_comm]

/-!
# 41. The slope of a filling

Cut the interior of a tubular neighborhood of a knot out of the oriented three-sphere. The remaining compact manifold X remembers how the missing solid torus used to sit inside the sphere. To reconstruct the sphere, specify on the boundary of X which simple closed curve is to bound a disk in the returning torus. The rest of the gluing map can vary quite freely. This economy of information makes surgery a useful way to present closed three-manifolds.

**Figure 41 · The boundary torus.** Opposite sides of the square are identified. A straight segment of displacement (2,1) closes after winding twice horizontally and once vertically.

Take an oriented knot K and a small disk normal to it. Orient its boundary μ to link K positively once. A Seifert surface, a compact oriented surface in the sphere with boundary K, supplies a second curve λ by pushing K a short distance into the surface. In the complement of the tubular neighborhood this longitude bounds the truncated surface. It runs along K once and has linking number zero with K. These properties determine its homology class uniquely. An orientation reversal of K changes both μ and λ by a sign.

## Which curves can be meridians?

Use column vectors in the ordered basis μ, λ. Our filling of slope p/q kills the curve pμ + qλ. An essential embedded circle on a torus represents a primitive vector. Indeed cutting along it leaves an annulus and a transverse arc joining the two boundaries closes to a curve meeting it once. Conversely, for relatively prime p and q, the image of the line in direction (p,q) on the flat torus is a simple circle. The classification of simple curves on the torus identifies isotopy classes of unoriented essential circles with these vectors modulo simultaneous negation.

The ambient three-manifolds are oriented. We describe maps from the boundary of the incoming solid torus to the boundary of the deleted neighborhood, in both cases with the boundary orientation of a solid torus. Their matrices have determinant one. The boundary orientation of X reverses the second of these orientations. Thus the gluing is orientation reversing on the two boundaries actually sewn together. Write Δ(u,v) for the determinant of the columns u and v.
-/

abbrev SurSlope := Int × Int

def surArea (u v : SurSlope) : Int :=
  u.1 * v.2 - u.2 * v.1

def surShift (u v : SurSlope) (k : Int) : SurSlope :=
  (v.1 + k*u.1, v.2 + k*u.2)

/-!

**Lemma 41.1 · Twisting a longitude.** Adding k times the meridian column to the longitude column leaves their determinant unchanged.

**Proof.** The determinant is linear in its second entry, and Δ(u,u) vanishes. This gives the equality even when the columns fail to give a basis.
-/

theorem surTwistArea (u v : SurSlope) (k : Int) :
    surArea u (surShift u v k) = surArea u v := by
  simp only [surArea, surShift]
  grind

/-!

**Proposition 41.2 · Reconstructing a vector.** If Δ(u,v) equals one then w equals Δ(w,v)u + Δ(u,w)v. In particular any second column w completing u to an oriented basis differs from v by an integral multiple of u.

**Proof.** Expand both coordinates of the proposed linear combination. In the first coordinate the terms involving the second entry of w cancel, leaving its first entry times Δ(u,v). The second coordinate gives the same factor. For the last assertion substitute Δ(u,w) = 1.
-/

theorem surReconstruct (u v w : SurSlope) (h : surArea u v = 1) :
    (surArea w v * u.1 + surArea u w * v.1,
     surArea w v * u.2 + surArea u w * v.2) = w := by
  apply Prod.ext <;> simp only [surArea] at * <;> grind

/-!
The twist extends over a solid torus. In a disk times a circle, keep the circle coordinate fixed and rotate the disk through k turns during one trip around the circle. On the boundary a longitude acquires k meridians. Simultaneous reversal of both coordinates also extends, by conjugating each complex coordinate. Using the identification of torus mapping classes with their integral matrices, we have therefore proved independence of the auxiliary column and of the sign of the slope.

## From a ribbon to an integer

Trivialize the normal disk bundle using the surface. The homotopy class of a nowhere vanishing normal vector field is the degree f of its direction map to the circle. Its parallel copy has slope (f,1). This is the framing used to attach a two-handle. In a diagram the blackboard parallel has linking number with K equal to its self-writhe. Each self-crossing gives two crossings of equal sign between the original and the parallel, and the linking number takes half their signed sum. Crossings with other components play no role in this count.

**Exercise 41.3 · Integral distance.** Find the signed determinant between two integral framings f and g. How many intersections are needed between the corresponding unoriented slopes in minimal position?

**Solution.** The determinant is f − g. Straight representatives meet in the absolute value of this number of points when the slopes differ, by the index of the lattice they span. Parallel translates are disjoint when the slopes agree. The algebraic count bounds the geometric one below.
-/

theorem surFrames (f g : Int) :
    surArea (f,1) (g,1) = f-g := by
  simp [surArea]

/-!

**Exercise 41.4 · A fractional slope.** Complete the meridian (7,3) to an oriented basis in two ways and find the twist relating your choices.

**Solution.** Solving 7s − 3r = 1 gives r = 2 and s = 1. Two negative twists change this choice to (−12,−5). Both tori give the same filling. Meridional filling itself has slope 1/0 and recovers the original sphere.
-/

theorem surSevenThirds :
    surArea (7,3) (2,1) = 1 ∧
    surShift (7,3) (2,1) (-2) = (-12,-5) := by
  decide

/-!
# 42. The four-dimensional trace

An integer on each component of a link gives two descriptions of a single operation. On the three-sphere it instructs us to fill each boundary torus of the exterior. In four dimensions start with the ball and attach a copy of the product of two disks for each component. The attaching region is the boundary of the first disk times the second disk, identified with the tubular neighborhood by the chosen framing. Round corners to get a smooth oriented four-manifold W. We call W the surgery trace and M its oriented boundary.

The rest of the boundary of a handle is the first disk times the boundary of the second. Its meridian, the boundary of the first disk at a fixed second coordinate, follows the framed parallel in the original sphere. Thus the new boundary is precisely the integral filling described earlier. The first disk at the center of the second is the core. The second disk at the center of the first is the cocore. They meet transversely once.

## Presenting homology in two ways

Let A be the integral symmetric matrix with framings along the diagonal and pairwise linking numbers off the diagonal, after choosing orientations on the components. Alexander duality gives free first homology of the exterior on the meridians. The coefficient of the ith meridian in a cycle is its linking number with the ith component. In particular the preferred longitude of component j has coefficients Aᵢⱼ away from j and zero at j. Filling imposes the jth column of A as a relation. Indeed the other column of each torus gluing merely identifies the core of the added torus with a preexisting curve in the exterior. Mayer–Vietoris therefore gives H₁(M) = coker A over the integers.

The handle decomposition of W has one zero-handle and m two-handles. Its cellular chain complex gives H₁(W) = 0 and H₂(W) free of rank m. A basis consists of cores capped by oriented Seifert surfaces pushed into the ball. Intersections of distinct capped cores are the linking numbers of their attaching circles. To see this, place one surface in a shallow collar and run the other down to a deeper level, so intersections are counted on the first surface by the second attaching circle. For a self-intersection, push off the core using the product framing and repeat the count with the parallel. This gives exactly the diagonal of A.

Poincaré–Lefschetz duality realizes the cocores as the relative basis dual to these classes. In the exact sequence of the pair, the map H₂(W) to H₂(W,M) is consequently A. Since H₃(W,M) vanishes by duality, its kernel is H₂(M). Its cokernel again gives H₁(M). This second description retains a bilinear form with which to study the orientation of M.
-/

def surForm (a b c : Int) (v : SurSlope) : SurSlope :=
  (a*v.1 + b*v.2, b*v.1 + c*v.2)

def surDisc (a b c : Int) := a*c - b*b

def surScale (d : Int) (v : SurSlope) : SurSlope :=
  (d*v.1, d*v.2)

/-!

**Lemma 42.1 · Two handles.** For a matrix with rows (a,b) and (b,c), composing with the matrix of rows (c,−b) and (−b,a) gives multiplication by ac − b².

**Proof.** Both off-diagonal entries of the product vanish. Each diagonal entry is the product of the two framings less the square of the linking number. Consequently this determinant kills every class in the cokernel.
-/

theorem surAdjugate (a b c : Int) (v : SurSlope) :
    surForm a b c (surForm c (-b) a v) =
    surScale (surDisc a b c) v := by
  apply Prod.ext <;> simp only [surForm, surScale, surDisc] <;>
    grind

/-!
For nonsingular A the order of the cokernel is the absolute determinant. One proof uses elementary integral row and column operations to put the matrix in Smith normal form. The diagonal entries describe cyclic factors, whose orders multiply to the index of the column lattice. A determinant by itself does not describe that list of orders.

**Proposition 42.2 · A linked pair.** Suppose b equals one. The functional sending (x,y) to x − ay takes the image of the matrix into multiples of 1 − ac and induces a cyclic presentation of the cokernel.

**Proof.** On a vector with entries r and s the result of the composite is (1 − ac)s, as checked below. The first column gives the relation e₂ = −ae₁. Substituting it into the second gives (1 − ac)e₁ = 0. Sending the cyclic generator to e₁ gives the inverse of the induced functional, including the case ac = 1.
-/

theorem surCyclic (a c : Int) (v : SurSlope) :
    (surForm a 1 c v).1 - a*(surForm a 1 c v).2 =
    (1-a*c)*v.2 := by
  simp only [surForm]
  grind

/-!

**Exercise 42.3 · A surviving surface.** For a positive Hopf link with both framings one, exhibit a generator of the kernel.

**Solution.** The two relations coincide. A vector lies in the kernel exactly when its coordinates sum to zero. The difference of the capped cores therefore comes from a generator of second homology of the boundary.
-/

theorem surHopfKernel (x y : Int) :
    surForm 1 1 1 (x,y) = (0,0) ↔ y = -x := by
  simp only [surForm, Prod.mk.injEq]
  omega

/-!

**Exercise 42.4 · Equal orders.** Compare an unlink with framings two and two to a Hopf link with framings one and five.

**Solution.** Both determinants equal four. In the unlink each meridian has order two independently. For the linked pair the preceding cyclic calculation gives a generator of order four. This already separates the boundaries up to unoriented homeomorphism.
-/

theorem surEqualOrders :
    surDisc 2 0 2 = 4 ∧ surDisc 1 1 5 = 4 ∧
    1 - (1 : Int) * 5 = -4 := by
  decide

/-!
# 43. A rational linking form on torsion

The two orientations of a lens space have the same homology groups. There is a refinement of the group calculation that can distinguish them, even before we ask a quantum invariant for help. For the moment let M be any closed oriented three-manifold. Take disjoint oriented cycles X and Y representing torsion classes x and y in its first integral homology. Choose a positive integer r with rx = 0 and a two-chain C whose boundary is rX. Put

ℓ(x,y) = (C · Y)/r modulo the integers.

The target is the additive group of rationals modulo integers. The intersection is taken after a transverse perturbation. Changing C with its boundary fixed adds the intersection of a closed two-cycle with a torsion class. That integer vanishes, since multiplication by the order of the class kills it. Different choices of r can be compared after taking a common multiple. Adding a boundary to X changes C by r times a chain and hence the fraction by an integer. Adding a boundary to Y has the same effect by the boundary rule for intersections.

For symmetry choose a chain E with boundary sY. The oriented one-chain of intersections of C and E has total boundary count zero. Its two contributions give r X · E = s C · Y, proving symmetry after division by rs. Additivity follows by choosing common multiples. Reversing the orientation of M reverses the intersection numbers and thus negates the form.

## A calculation in the exterior

Suppose that M is obtained by integral surgery with nonsingular matrix A. Represent X and Y by curves in the exterior. Let u and v be the vectors of their linking numbers with the surgery components. Take a Seifert surface for X and puncture it at the surgery link. Its exterior boundary has homology X − Σ uᵢ μᵢ on the relevant curves. For each surgery component attach its filling meridian disk with boundary the framed slope, then subtract its punctured Seifert surface. This gives a chain bounded on the old tori by the meridians in the corresponding column of A. Homologies on the tori are implemented by extra two-chains in collars disjoint from Y.

Add these latter chains with rational coefficients w solving Aw = u. The result has boundary X. Multiplying through by a common denominator gives an integral chain suitable for the definition. The added disks miss Y and each subtracted surface contributes the negative of the corresponding entry of v. Thus the answer before reduction is the old integer linking number of X and Y less wᵀv. In our boundary convention the pairing on the cokernel is

ℓ(u,v) = −uᵀ A⁻¹ v modulo the integers.

Symmetry agrees with the chain calculation. If a vector pairs integrally with all the coordinate vectors then A⁻¹u is integral, so u lies in the column lattice. This proves nondegeneracy. The finite group and its character group into the rationals modulo integers have the same order by cyclic decomposition, hence the form is perfect. When A is singular one must restrict to torsion and solve the appropriate rational system, since writing a full inverse would be meaningless.
-/

def surDot (u v : SurSlope) : Int :=
  u.1*v.1 + u.2*v.2

def surLinkNum (a b c : Int) (u v : SurSlope) : Int :=
  -surDot (surForm c (-b) a u) v

/-!

**Lemma 43.1 · Symmetry before reduction.** The two-handle numerator obtained by clearing the determinant is symmetric in the representatives.

**Proof.** Its negative is c times the product of the first coordinates, plus a times the product of the second coordinates, less b times the two mixed products. Swapping arguments interchanges those two mixed products.
-/

theorem surNumeratorSymm (a b c : Int) (u v : SurSlope) :
    surLinkNum a b c u v = surLinkNum a b c v u := by
  simp only [surLinkNum, surDot, surForm]
  grind

/-!

**Proposition 43.2 · Vanishing on relations.** The numerator evaluated on Au and v is −det(A) times the integral dot product of u with v.

**Proof.** The adjugate composed with A is its determinant times the identity, by the two-handle calculation with the roles of the two diagonal entries reversed and b negated. The remaining operation pairs the result with v and inserts the boundary sign. By additivity and symmetry this also checks independence of both lifts after dividing by a nonzero determinant.
-/

theorem surLinkRelation (a b c : Int) (u v : SurSlope) :
    surLinkNum a b c (surForm a b c u) v =
    -surDisc a b c * surDot u v := by
  simp only [surLinkNum, surDot, surForm, surDisc]
  grind

/-!

**Exercise 43.3 · A generator of order five.** Use a Hopf link with framings three and two. Compute the numerator for the square of the first meridian and the determinant.

**Solution.** The determinant is six less one, and the first diagonal entry of the adjugate is two. The form on the indicated generator is −2/5. Multiplying the generator by two scales its square by four, giving −8/5, or 2/5 modulo the integers.
-/

theorem surFiveLink :
    surDisc 3 1 2 = 5 ∧
    surLinkNum 3 1 2 (1,0) (1,0) = -2 ∧
    surLinkNum 3 1 2 (2,0) (2,0) = -8 := by
  decide

/-!

**Exercise 43.4 · Seeing an orientation.** Can the boundary of a single handle with framing three admit an orientation reversing self-homeomorphism?

**Solution.** Its group is cyclic of order three. The form on a generator is −1/3. A reversal would send it to a generator whose square is 1/3. Both possible units have square one modulo three, precluding this change. This argument is an obstruction and supplies no converse construction of a homeomorphism.
-/

theorem surNoMinusSquare :
    ∀ u : Fin 3, (u.val * u.val) % 3 ≠ 2 := by
  decide

/-!
# 44. Sliding one handle over another

How much of the information in a surgery diagram survives a change of handles? Keep two components K and J distinguished. Replace K by a band sum with a framed parallel of J, leaving J in the link. The interior of the band misses the link, and the band carries the framings across it. Choose its attachments so the parallel is followed with the orientation of J. The other orientation will give subtraction in the following formulas.

The topological reason the new presentation works becomes visible after attaching the handle of J first. In the new boundary the chosen parallel bounds a meridian disk of the incoming solid torus. The band sum can be isotoped across this disk, restoring the attaching circle of K. The parallel carries the disk framing there, as seen by moving the meridian disk through neighboring disks of the solid torus. Thus this is a framed isotopy after that first attachment. In the trace, the capped core for the new K represents the old class for K plus the class for J. One can realize the sum by joining the two capped cores with the same band and a parallel copy of the second core.

## Congruence, with both rows and columns

Write a and c for the two old framings and b for their mutual linking number. The new self-intersection of the first class is a + 2b + c. The new linking with the second is b + c. Every linking with a third component is the sum of its two old linkings. If E has first column (1,1) and second column (0,1) in this two-dimensional block, the full formula is A′ = Eᵀ A E, extending E by the identity elsewhere. The factor two is forced by the bilinear form. Omitting it can even change the order of first homology.

Allow k successive signed slides at the level of homology. In the new basis the first vector is e₁ + k e₂. The corresponding function E on coordinate columns carries new coordinates to old coordinates. Keep track of the transpose separately because the group presented by A lives in the lattice of relative classes.
-/

def surBasis (k : Int) (v : SurSlope) : SurSlope :=
  (v.1, k*v.1 + v.2)

def surDual (k : Int) (v : SurSlope) : SurSlope :=
  (v.1 + k*v.2, v.2)

def surFrame (a b c k : Int) := a + 2*k*b + k*k*c

/-!

**Proposition 44.1 · Repeated slides.** Applying the old matrix between the basis change and its transpose produces framings a + 2kb + k²c and c and linking number b + kc.

**Proof.** The image of e₁ + k e₂ under A has entries a + kb and b + kc. Applying the transpose adds k times the second entry to the first. On the second column the same operation changes b to b + kc. Linearity gives the stated identity on arbitrary vectors.
-/

theorem surSlideMatrix (a b c k : Int) (v : SurSlope) :
    surDual k (surForm a b c (surBasis k v)) =
    surForm (surFrame a b c k) (b+k*c) c v := by
  apply Prod.ext <;>
    simp only [surDual, surForm, surBasis, surFrame] <;> grind

/-!

**Lemma 44.2 · Preserving the determinant.** The two-handle determinant does not change after any integral number of signed slides.

**Proof.** Expanding the new cross term squared cancels exactly 2kbc and k²c² from the product of the framings. Equivalently, the change of basis has determinant one on both sides.
-/

theorem surSlideDisc (a b c k : Int) :
    surDisc (surFrame a b c k) (b+k*c) c = surDisc a b c := by
  simp only [surDisc, surFrame]
  grind

/-!
More generally, an integral unimodular congruence identifies the old cokernel with the new by u ↦ Eᵀu. The image of the old relation lattice is the new relation lattice because E maps the domain lattice onto itself. With a nonsingular matrix the equality of linking forms follows by inserting the inverse of EᵀAE, which is E⁻¹ A⁻¹ (Eᵀ)⁻¹. Over the reals the dimensions of maximal positive and negative subspaces are preserved because E bijects subspaces carrying the same restricted form. This proves invariance of the signature σ, the number of positive squares less the number of negative squares, with null vectors ignored.

**Exercise 44.3 · Returning a relative class.** What operation on relative vectors undoes the transformation induced by the k slides?

**Solution.** Subtract k times the second entry from the first. Using the inverse basis matrix in place of its transpose would generally change the wrong entry. For example, the old relative vector (0,1) becomes (k,1).
-/

theorem surUndoDual (k : Int) (v : SurSlope) :
    surDual (-k) (surDual k v) = v := by
  apply Prod.ext <;> simp only [surDual] <;> grind

/-!

**Exercise 44.4 · Eliminating a linking number.** Start with a = 7, b = 4 and c = 2. Find a slide coefficient removing the off-diagonal entry and read off the group.

**Solution.** Take k = −2. The new diagonal entries are −1 and 2. The first summand contributes a trivial quotient and the other contributes a cyclic group of order two. Vanishing algebraic linking does not imply that the components form a split link. The matrix calculation alone would give no right to erase a component of framing −1 from the diagram.
-/

theorem surDiagonalize :
    surFrame 7 4 2 (-2) = -1 ∧
    4 + (-2 : Int)*2 = 0 ∧ surDisc 7 4 2 = -2 := by
  decide

/-!
# 45. What Kirby calculus asks of an invariant

There is an elementary way to change the rank of the intersection matrix without changing the boundary. Put a small unknot in a ball disjoint from the rest of the diagram and give it framing +1 or −1. Surgery on that component alone gives the sphere. Indeed the exterior is a solid torus whose disk bounds the preferred longitude of the unknot. A twist along that disk carries the old meridian to the meridian plus or minus the longitude, realizing either slope up to sign. The separating sphere around the unknot makes the result of the total surgery a connected sum with the sphere.

This move is stabilization. Its inverse requires a split unknot of the indicated framing. Adding the positive component adjoins the one-dimensional form with entry one. The negative component adjoins the entry minus one. The trace changes, and the pair consisting of its second Betti number and signature records this change.

## Two global inputs

The Lickorish–Wallace surgery theorem supplies an integral framed link presentation for every closed connected oriented smooth three-manifold. Kirby's calculus theorem supplies completeness of the moves. Two such presentations yield orientation preserving diffeomorphic boundaries exactly when they can be related by framed isotopy, handle slides, stabilizations of either sign and their inverses. These are imported topological theorems. Our handle arguments prove that each operation preserves the boundary. The converse involves comparing different handle presentations of bounding four-manifolds and is the substantial additional assertion in Kirby's theorem.

We now have a useful method for constructing invariants. Start with a framed link evaluation F that ignores auxiliary orientations, is invariant under slides and is multiplicative on split unions. Suppose the values of the positively and negatively framed unknots are respectively Dκ and Dκ⁻¹, for nonzero scalars D and κ. The letters will acquire a categorical meaning shortly. For now they are units in a commutative field. On adding a split component of sign e, where e is 1 or −1, the value acquires a factor Dκᵉ. The number m of components goes up by one and the signature s goes up by e.

Record an exponent pair (r,t) for the factor Dʳκᵗ. The correction C(m,s) = (−m−1,−s) leaves an extra inverse D on a diagram with no components. That choice will give a convenient gluing law. The following identities track all powers without taking logarithms of complex numbers.
-/

def surCorrection (m s : Int) : SurSlope := (-m-1, -s)

def surAdd (u v : SurSlope) : SurSlope :=
  (u.1 + v.1, u.2 + v.2)

/-!

**Proposition 45.1 · Cancelling stabilization.** The new correction plus the raw factor (1,e) equals the old correction whenever the parameters change from (m,s) to (m+1,s+e).

**Proof.** For the first exponent, adding one undoes the decrease from −m−1 to −m−2. For the second, adding e undoes the change from −s to −s−e. This verification works for formal integral e. Stabilizations use just the two specified values.
-/

theorem surStabilize (m s e : Int) :
    surAdd (surCorrection (m+1) (s+e)) (1,e) =
    surCorrection m s := by
  simp only [surAdd, surCorrection, Prod.mk.injEq]
  omega

/-!
Because the correction is unchanged under congruence of the same size, the two global inputs show that D to the power −m−1 times κ to the power −s times F defines an invariant of M. This reasoning places a substantial burden on the slide identity for F. A polynomial that distinguishes framed links can easily be much too sensitive to qualify.

**Lemma 45.2 · Both signs together.** A positive and a negative stabilization need a combined correction of (−2,0) relative to the old correction.

**Proof.** The two signature changes cancel but the number of components has increased by two. In particular a signature factor alone could not cancel the raw product D² in general.
-/

theorem surBothSigns (m s : Int) :
    surCorrection (m+2) s =
    surAdd (surCorrection m s) (-2,0) := by
  simp only [surAdd, surCorrection, Prod.mk.injEq]
  omega

/-!

**Exercise 45.3 · Split presentations.** Compare the correction on a split union with the product of the two corrections.

**Solution.** Both the matrix sizes and the signatures add under orthogonal sum. The product uses the constant −1 twice in its first coordinate. Thus an extra D times the product gives the corrected value of the union. The splitting sphere is the connected sum sphere after filling.
-/

theorem surSplitUnion (m s n t : Int) :
    surCorrection (m+n) (s+t) =
    surAdd (surAdd (surCorrection m s)
      (surCorrection n t)) (1,0) := by
  simp only [surAdd, surCorrection, Prod.mk.injEq]
  omega

/-!

**Exercise 45.4 · A null direction.** Compare the correction of the empty diagram with that of the zero-framed unknot. Why is the latter case outside the stabilization rule?

**Solution.** The empty matrix has size and signature zero. The zero form in dimension one has signature zero too, and the corrections differ by an inverse D. In the second filling the two meridian disks are glued along their boundary curves, producing the sphere factor of the product S² × S¹. Its first homology is infinite cyclic, so this filling cannot be dropped as a stabilization.
-/

theorem surEmptyAndZero :
    surCorrection 0 0 = (-1,0) ∧
    surCorrection 1 0 = (-2,0) := by
  decide

/-!
# 46. Plumbing a lens space

Fix the convention L(p,q) = p/q surgery on the unknot, oriented as the result of the filling in Chapter 41. Here p and q are coprime. When comparing a formula for a quotient of the three-sphere by a cyclic action with this convention, the orientation and the choice of generator both need checking. We can do the computations we need directly from the filling. The exterior of the unknot is a solid torus in which λ bounds a disk, so the presentation of the fundamental group has one generator μ and relation pμ = 0. This follows by van Kampen since the second column identifies the incoming core with a power of μ. In particular the order for nonzero p is the absolute value of p.

**Figure 46 · A plumbing chain.** Each node represents a framed unknot. Adjacent nodes indicate a single linking and all distant linkings vanish.

## A chain of integral fillings

For p greater than q greater than zero, use the negative continued fraction

p/q = a₁ − 1/(a₂ − 1/(… − 1/aᵣ)).

Choose a₁ to be the ceiling of p/q. If the fraction is not integral the new pair is (q,a₁q − p). Its second coordinate is positive and strictly less than q. Coprimality persists because any common divisor divides p and q. The process terminates with an integer, and every entry is at least two.

The integral diagram consists of an unknot with framing a₁, its small meridian with framing a₂, a meridian of that meridian with framing a₃ and so on, arranged as a linear chain. Orient consecutively so adjacent linking numbers are one. The usual meridian elimination move, also called the slam-dunk move, replaces an integer framing a next to a terminal meridian of nonzero rational coefficient r/s by the single coefficient a − s/r.

Here is the local argument for the move. Fill the a-framed component first, keeping its small meridian as a marked curve. The small meridian is isotopic to the core of the newly attached torus, since its slope meets the filling disk boundary once. In the product region obtained by drilling this core, write μ, λ for the original coordinates and ν for the meridian of the marked curve. The framed slope on the original component gives aμ + λ + ν = 0 there, by the extra puncture in the longitude collar. The zero longitude of the marked meridian is μ, as seen on its once-punctured spanning disk. These relations identify the two boundary homology groups of the product. Filling the marked curve kills rν + sμ, which on the outside is the negative of (ar − s)μ + rλ. A product collar followed by a filling depends only on this primitive slope. This proves the move, including its sign.

Apply the move from the end of the chain. Prefixing a coefficient a acts on the column (r,s) by the rule (ar − s,r), and the starting column is (1,0). A useful feature is that this calculation works on primitive columns throughout, so division can be postponed.
-/

def surPrefix (a : Int) (v : SurSlope) : SurSlope :=
  (a*v.1 - v.2, v.1)

def surFraction : List Int → SurSlope
  | [] => (1,0)
  | a :: rest => surPrefix a (surFraction rest)

/-!

**Lemma 46.1 · Retaining primitive coordinates.** Applying the same prefix to both columns preserves their determinant.

**Proof.** The matrix of the operation has first row (a,−1) and second row (1,0), of determinant one. For a primitive column take an oriented completion, then apply the identity to see that the resulting column still has a completion.
-/

theorem surPrefixArea (a : Int) (u v : SurSlope) :
    surArea (surPrefix a u) (surPrefix a v) = surArea u v := by
  simp only [surArea, surPrefix]
  grind

/-!

**Proposition 46.2 · Recovering a tail.** Knowing the prefixed pair and the first coefficient recovers the tail by the rule (p,q) ↦ (q,aq − p).

**Proof.** The second coordinate is r. Substituting this into aq − p gives ar − (ar − s) = s. This is also the division step of the ceiling algorithm.
-/

theorem surRemovePrefix (a : Int) (u : SurSlope) :
    ((surPrefix a u).2,
     a*(surPrefix a u).2 - (surPrefix a u).1) = u := by
  apply Prod.ext <;> simp only [surPrefix] <;> grind

/-!
For the tridiagonal linking matrix of the chain, the determinant of a nonempty tail is its first framing times the determinant of the next tail minus the determinant two steps farther on. Expand along the first row and then the remaining first column in the off-diagonal minor. With the empty determinant one and the formal next value zero, the recursion is exactly the one above. The full determinant is p and its first diagonal cofactor is q. Thus the first meridian has linking square −q/p. Its order must be p by coprimality.

**Exercise 46.3 · A three-term chain.** Compute the lens space associated to the chain with entries three, two and two, and the linking square of its first meridian.

**Solution.** Starting at the right gives (2,1), then (3,2), then (7,3). Thus this is L(7,3) with linking square −3/7.
-/

theorem surChainSeven : surFraction [3,2,2] = (7,3) := by
  decide

/-!

**Exercise 46.4 · Changing the diagram length.** Prove that replacing adjacent coefficients a,b by a+1,1,b+1 preserves the fraction even when another tail follows.

**Solution.** Apply the three prefix matrices from right to left. The middle step changes ((b+1)r − s,r) to (br − s,(b+1)r − s). The outer step gives (a(br − s) − r,br − s), just as for the two old coefficients. The increase in length matters for normalization despite equality of slopes.
-/

theorem surInsertOne (a b : Int) (v : SurSlope) :
    surPrefix (a+1) (surPrefix 1 (surPrefix (b+1) v)) =
    surPrefix a (surPrefix b v) := by
  apply Prod.ext <;> simp only [surPrefix] <;> grind

/-!
# 47. From ribbon calculus to modular data

The surgery criterion asks for special weighted sums of link evaluations. We need a finite supply of labels and a way to tell when a sum of labeled circles has a prescribed effect on every strand. A Hopf link gives exactly the right experiment. Place one label on a strand, close the strand, and measure the effect of encircling it by another label. The matrix of these experiments will be our change of basis.

Work over the complex numbers with a unitary modular tensor category. In particular we have a finite semisimple rigid tensor category with simple unit, finite dimensional morphism spaces, a compatible braiding and ribbon twist, and positive categorical dimensions. Write I for the finite set of simple labels and 0 for the unit label. A bar over a label means its dual. Denote by dᵢ the trace of the identity and by θᵢ the scalar for a positive twist on the ith simple. Then d₀ = θ₀ = 1, duals have equal dimensions and equal twists, and each twist has absolute value one. The equality for twists involves the categorical dual of a linear map, distinct from its Hermitian adjoint.

## Orientations on a Hopf link

Let Hᵢⱼ be the categorical trace of the double braiding on the tensor product of the dual of i with j. This convention points the two components in the directions appropriate for our torus S transformation. The ordinary trace on i tensored with j gives the entry with the first index dualized. The matrix H is symmetric, its zeroth row is the dimension vector, and modularity requires H to be invertible. Write

D = √(Σᵢ dᵢ²),     S = H/D,     T = diag(θᵢ).

The positive square root fixes the normalization. The modular identities theorem gives unitarity of S and S² = C, where C sends each label to its dual. We use these general identities as input from modular category theory. In particular the rows can be tested for orthogonality using a complex conjugate, or paired without conjugation to detect dual labels. This distinction will be important for gluing surfaces.

The balancing axiom gives an effective way to compute H. On a simple summand k of the product of the dual of i with j the double braiding acts by θₖ divided by θᵢθⱼ. Indeed the total twist is the product of the two individual twists followed by the double braiding. Taking the trace adds this ratio times dₖ once for each copy of k. There is no choice of a basis of multiplicity spaces in the result.

## The three labels at level two

From this point on we use the positive pivotal convention for SU(2) of level k. With A = exp(πi/(2(k+2))) the twist of n is A raised to n(n+2) and its dimension is sin((n+1)π/(k+2)) divided by sin(π/(k+2)). In particular the alternating signs of the original bracket traces have already been changed together with those of the twists. At level two write the labels in order as 0, x, y. Their dimensions are 1, √2, 1 and their twists are 1, exp(3πi/8), −1. All are self-dual. The fusion products are x² = 0 ⊕ y in label notation, xy = x and y² = 0. Here 0 stands for the simple unit, so these products are nonempty.

Balancing gives rows (1,√2,1), (√2,0,−√2) and (1,−√2,1) for H. In the central entry the twists of the two possible outputs cancel. To check the irrational arithmetic exactly use pairs (a,b) for a + b√2.
-/

def surRootMul (u v : SurSlope) : SurSlope :=
  (u.1*v.1 + 2*u.2*v.2, u.1*v.2 + u.2*v.1)

abbrev SurRow := SurSlope × SurSlope × SurSlope

def surRDot (u v : SurRow) : SurSlope :=
  surAdd (surRootMul u.1 v.1)
    (surAdd (surRootMul u.2.1 v.2.1)
      (surRootMul u.2.2 v.2.2))

def surR0 : SurRow := ((1,0),(0,1),(1,0))
def surRx : SurRow := ((0,1),(0,0),(0,-1))
def surRy : SurRow := ((1,0),(0,-1),(1,0))

/-!

**Lemma 47.1 · Radical arithmetic.** Multiplication by √2 twice is multiplication by two on both coordinates.

**Proof.** One multiplication sends (a,b) to (2b,a), using the relation that the square of √2 is two. A second multiplication gives (2a,2b).
-/

theorem surRootTwice (v : SurSlope) :
    surRootMul (0,1) (surRootMul (0,1) v) = surScale 2 v := by
  apply Prod.ext <;> simp only [surRootMul, surScale] <;> grind

/-!

**Proposition 47.2 · Orthogonality.** The three distinct level-two rows of H have pairwise zero dot products.

**Proof.** Pairing the middle row with either other row gives √2 − √2. Pairing the outer two rows gives 1 − 2 + 1.
-/

theorem surRowsOff :
    surRDot surR0 surRx = (0,0) ∧
    surRDot surR0 surRy = (0,0) ∧
    surRDot surRx surRy = (0,0) := by
  decide

/-!

**Exercise 47.3 · Normalizing the rows.** Compute the squared length of each row and recover D.

**Solution.** The two outer rows have squared length 1 + 2 + 1 and the middle row gives 2 + 2. Thus D is two. Dividing H by two gives an orthogonal symmetric matrix whose square is the identity, as predicted by self-duality.
-/

theorem surRowsDiag :
    surRDot surR0 surR0 = (4,0) ∧
    surRDot surRx surRx = (4,0) ∧
    surRDot surRy surRy = (4,0) := by
  decide

/-!

**Exercise 47.4 · A transparent label.** What happens to the two-row Hopf matrix if both labels have dimension one and every double braiding is the identity?

**Solution.** Every entry is one, so the determinant vanishes. A circle with either label gives the same measurement. More generally a transparent simple has row dᵢ times the unit row, which prevents modularity unless the simple is the unit itself.
-/

theorem surTransparent : surArea (1,1) (1,1) = 0 := by
  decide

/-!
# 48. The Kirby color and a sliding identity

Let R be the complexified fusion ring. Its basis elements are the simple labels and the product coefficients Nᵢⱼᵏ count copies of k in i tensored with j. Linear combinations can be placed on link components by extending the ribbon evaluation separately linearly in each color. The element

Ω = Σᵢ dᵢ i

is called the Kirby color. It can be used even when a coefficient such as √2 has no interpretation as a number of direct summands. Reversing a component dualizes the labels in the sum and leaves the weights fixed. This removes the dependence of a surgery evaluation on temporary orientations.

## An averaging identity

Tensoring Ω with a simple a multiplies it by dₐ. To prove this, take the coefficient of k in the product. It is Σᵢ dᵢ Nₐᵢᵏ. Rigidity bends the a strand to identify the multiplicity with that of i in the dual of a tensored with k. The sum is then the dimension of that tensor product, namely dₐdₖ. By linearity Ω² = D²Ω and Ω/D² is idempotent.

There is also a uniqueness argument. Suppose a vector v has the same eigenvalue dₐ for every left multiplication by a. The coefficient of the unit in av is the coefficient of the dual of a in v, by simplicity and duality. Thus each coefficient of v is forced by its unit coefficient. This explains why these particular weights recur across very different presentations of a manifold.

For a computational form of the argument at level two, write an element as (u,v,w) in the ordered basis of Chapter 47. Multiplication by x sends it to (v,u+w,v), and multiplication by y exchanges u and w. The next identities are valid over the integers and extend by linearity to arbitrary scalar coefficients.
-/

abbrev SurFusion := Int × Int × Int

def surByX (z : SurFusion) : SurFusion :=
  (z.2.1, z.1 + z.2.2, z.2.1)

def surByY (z : SurFusion) : SurFusion :=
  (z.2.2, z.2.1, z.1)

def surPlus3 (u v : SurFusion) : SurFusion :=
  (u.1+v.1, u.2.1+v.2.1, u.2.2+v.2.2)

/-!

**Lemma 48.1 · Fusion operators.** Two multiplications by x give the sum of the identity and multiplication by y.

**Proof.** Twice applying the coordinate formula gives (u+w,2v,u+w). This is the original vector plus the reversed one, in agreement with the decomposition of x tensored with itself.
-/

theorem surFusionSquare (z : SurFusion) :
    surByX (surByX z) = surPlus3 z (surByY z) := by
  obtain ⟨a,b,c⟩ := z
  simp [surByX, surByY, surPlus3, Int.add_comm]

/-!

**Proposition 48.2 · A closed average.** In these coordinates multiplication by the formal sum of the unit and y sends a vector to a y-invariant vector.

**Proof.** The first and third coordinates both become u+w, so their exchange has no effect. In particular applying the sum again would simply double the result. This is the two-element subgroup version of the averaging identity.
-/

theorem surEvenAverage (z : SurFusion) :
    surByY (surPlus3 z (surByY z)) =
    surPlus3 z (surByY z) := by
  obtain ⟨a,b,c⟩ := z
  simp [surByY, surPlus3, Int.add_comm]

/-!
## Encircling a strand

Surround a simple j strand by a zero-framed meridian colored by Ω. Simplicity makes the resulting endomorphism scalar. Closing the strand multiplies that scalar by dⱼ and gives Σᵢ dᵢ Hᵢⱼ, since dualizing the summed labels preserves Ω. Substitute dᵢ = D S₀ᵢ and Hᵢⱼ = D Sᵢⱼ. The product is D² times the 0,j entry of S². Thus the circle kills every nontrivial simple and acts by D² on the unit. On a direct sum it acts by D² times the projector to the unit summands. One can see the projector emerge without choosing bases of those summands.

The graphical handle slide lemma of Reshetikhin–Turaev theory says that a ribbon can be slid over a disjoint Ω-colored surgery component without changing the evaluated closed diagram, with all parallels taken in the ribbon framing. We use this general lemma as a categorical input. Its proof cuts open a neighborhood of the band, resolves the tensor product with each simple summand of the surgery color into inclusion and projection maps, and bends the sliding strand through the duality maps. The trace pairing on those multiplicity spaces and the dimension weights give the same sum after the bend. The fusion identity above records the coefficients after taking a trace. A ring calculation alone would lose the maps on the open strands, which is why we specify the full lemma separately.

**Exercise 48.3 · A meridian at level two.** Compute the closed measurement of the middle label by the Kirby color and compare it to that of the unit.

**Solution.** The middle column gives √2 + 0 − √2 = 0. The unit column gives 1 + 2 + 1 = 4. The unit has dimension one so in the surviving case this is also the scalar before closure.
-/

theorem surMeasureUnit :
    surRDot surR0 surRx = (0,0) ∧
    surRDot surR0 surR0 = (4,0) := by
  exact ⟨surRowsOff.1, surRowsDiag.1⟩

/-!

**Exercise 48.4 · A missing weight.** Suppose we forget the weight √2 on x and sum the three labels with equal weights. Does an encircled y strand still vanish?

**Solution.** The corresponding column sum is 2 − √2. In the radical coordinate model its second entry is −1, so it is nonzero. Irrationality of √2 ensures the model distinguishes these two real numbers.
-/

theorem surUnweighted :
    surRDot ((1,0),(1,0),(1,0)) surRy = (2,-1) ∧
    ((2,-1) : SurSlope) ≠ (0,0) := by
  decide

/-!
# 49. A normalized invariant of the boundary

Let FΩ(L) be the ribbon evaluation of an m-component integral surgery link with Ω on every component. The empty diagram evaluates to one. The slide lemma applies to each simple color of the sliding ribbon and hence to their weighted sum. Disjoint diagrams in separate balls multiply by monoidality and the simplicity of the tensor unit. We now need the two unknot evaluations required in Chapter 45.

**Figure 49 · Normalizing surgery.** Evaluate the colored link, then account for the number of components and the signature. Each normalization has its own test move.

A circle colored i gives dᵢ. Putting f full twists in its ribbon multiplies the answer by θᵢ raised to f. The coefficient of i in Ω supplies another dᵢ. In particular the zero-framed value is D² and the two nonzero values relevant for stabilization are the Gauss sums

p₊ = Σᵢ dᵢ² θᵢ,     p₋ = Σᵢ dᵢ² θᵢ⁻¹.

## The size of a Gauss sum

The two sums are complex conjugates. We can compute their product without choosing a phase. Multiply the balancing expression for Hᵢⱼ by dᵢ θᵢ and sum over i. For a fixed output k the sum of the multiplicities of k in the dual of i tensored with j, weighted by dᵢ, is dⱼdₖ by rigidity. Consequently

Σᵢ Hᵢⱼ dᵢ θᵢ = p₊ dⱼ / θⱼ.

Compare squared norms of the vectors indexed by j. On the left H is D times a unitary symmetric matrix and the input has squared norm D². On the right the squared norm is p₊p₋D². Since D is positive we obtain p₊p₋ = D². Thus κ = p₊/D lies on the unit circle and p₋ = Dκ⁻¹.

## The surgery formula

For the oriented manifold M with presentation L and matrix A, put

Z(M) = D^(−m−1) κ^(−σ(A)) FΩ(L).

The argument of Chapter 45, with exactly the sign changes just computed, proves independence of the link presentation. This is the Reshetikhin–Turaev invariant in the normalization Z(S³) = 1/D. The proof uses Kirby's completeness theorem, the categorical handle slide lemma, and the modular identities. All reference to the chosen diagram has disappeared from the result.

Sometimes a surgery formula is written in terms of the inertia numbers r and t, the positive and negative indices, and the nullity b. Then m = r+t+b and σ = r−t. The nullity equals the first Betti number by the presentation of homology. The correction becomes the reciprocal of D^(b+1) p₊^r p₋^t. This version helps compare formulas that initially appear to have different powers of D.

**Proposition 49.1 · Rewriting the correction.** In D and κ exponents the inertia formula has exactly the same correction pair as the size and signature formula.

**Proof.** Each inverse p₊ contributes (−1,−1) and each inverse p₋ contributes (−1,1). Adding these contributions with multiplicities r and t to (−b−1,0) gives the desired pair.
-/

theorem surInertia (r t b : Int) :
    surCorrection (r+t+b) (r-t) =
    surAdd (-b-1,0) (-r-t,-r+t) := by
  simp only [surAdd, surCorrection, Prod.mk.injEq]
  omega

/-!

**Lemma 49.2 · Orientation reversal.** Replacing s by −s preserves the D exponent and reverses the κ exponent.

**Proof.** Substitute −s into the correction pair. Reflecting the framed diagram negates the linking matrix in compatible orientations. Its signature changes from s to −s. In the unitary ribbon calculus the reflected evaluation is the complex conjugate, since braidings and twists invert and the dimensions are real. The exponent identity therefore gives Z of the oppositely oriented manifold equal to the complex conjugate of Z(M).
-/

theorem surReverse (m s : Int) :
    surCorrection m (-s) =
    ((surCorrection m s).1, -(surCorrection m s).2) := by
  rfl

/-!

**Exercise 49.3 · Calibrating three presentations.** Check the corrected values on the empty link, a single positive stabilization, and a single zero-framed unknot.

**Solution.** The empty link gives an inverse D. The positive unknot contributes Dκ and its correction is D⁻²κ⁻¹, again yielding an inverse D. The zero-framed unknot contributes D² and the correction is D⁻². Thus Z(S² × S¹) = 1. This last equality will be a trace of the identity on the one-dimensional sphere space.
-/

theorem surCalibrate :
    surCorrection 0 0 = (-1,0) ∧
    surAdd (surCorrection 1 1) (1,1) = (-1,0) ∧
    surAdd (surCorrection 1 0) (2,0) = (0,0) := by
  decide

/-!

**Exercise 49.4 · Several free summands.** Compute the invariant of the connected sum of g copies of S² × S¹, taking the empty connected sum to be S³.

**Solution.** Use a g-component zero-framed unlink. Its signature is zero and the raw answer is D to power 2g. The remaining exponent is g−1. For g = 2 this is D, consistent with the connected sum rule Z(M connected sum N) = D Z(M) Z(N). Multiplying all connected invariants by D makes that law multiplicative but changes the value for a sphere times a circle.
-/

theorem surHandles (g : Nat) :
    surAdd (surCorrection g 0) (2*(g : Int),0) =
    ((g : Int)-1,0) := by
  simp only [surCorrection, surAdd, Prod.mk.injEq]
  omega

/-!
# 50. The semion calculation

At level one in SU(2) there are just two labels, the unit and a self-dual label s with s tensored with s equal to the unit. Both have dimension one. Since A = exp(πi/6), the positive twist of s is A³ = i. This modular category is called the semion theory. It offers a complete calculation of the surgery sum in terms of elementary integral data.

Balancing gives the double braiding of s with itself as the scalar −1. Thus the rows of H are (1,1) and (1,−1), D = √2, and p₊ = 1+i, p₋ = 1−i. The phase κ is exp(πi/4). One should keep the tensor category inherited from level one when using these numbers. A strictly associative skeletal model on the two-element group with identity associators and scalar braiding would force the braiding to be a bicharacter. Its value on the pair (s,s) would then square to one, inconsistent with the double braiding. Associativity data matter even for two invertible labels.

## Evaluating an arbitrary colored diagram

A unit-colored component can be removed. On the remaining components every crossing has both colors equal to s. Changing one crossing changes the scalar by −1, since the two crossing operators differ by a double braiding. For blackboard framings, changing a self-crossing changes the corresponding framing by two up to sign. Changing a mixed crossing changes its linking number by one up to sign. These rules agree exactly with the changes of the expression i raised to

Σⱼ aⱼⱼ xⱼ + 2 Σ(j < k) aⱼₖ xⱼ xₖ,

where xⱼ is one when the component has color s and zero otherwise. Here the second sum runs over index pairs with j strictly less than k. By crossing changes the diagram reduces to an unlink, on which the formula holds by the twist rule. If necessary an additional twist multiplies both evaluations by i, so the same formula holds with explicitly prescribed framings. The crossing-change reduction follows by ordering and basing components, making each successive component pass above the later ones and turning each traversal into a descending diagram.

For binary columns the displayed exponent equals xᵀAx. All weights are one and hence FΩ is the sum of i^(xᵀAx) over binary columns. This explains the modest distinguishing power of this particular theory. Once its input has been reduced to a linking matrix it has lost all information about knotting invisible to that matrix.

For exact arithmetic let a pair represent a Gaussian integer a + bi, with multiplication as follows. This use of a pair is distinct from the earlier radical arithmetic.
-/

def surCMul (u v : SurSlope) : SurSlope :=
  (u.1*v.1 - u.2*v.2, u.1*v.2 + u.2*v.1)

def surQ (a b c r s : Int) := a*r*r + 2*b*r*s + c*s*s

/-!

**Lemma 50.1 · The two Gauss sums.** In Gaussian coordinates their product is two, and the square of the positive sum is twice i.

**Proof.** The product of the conjugates is 1² + 1². In the square the two real terms cancel, leaving 2i. In particular κ² = i and κ has order eight.
-/

theorem surSemionGauss :
    surCMul (1,1) (1,-1) = (2,0) ∧
    surCMul (1,1) (1,1) = (0,2) := by
  decide

/-!

**Proposition 50.2 · Lifting a parity class.** Changing the first entry of a two-component integral color vector from r to r + 2h changes the quadratic exponent by a multiple of four.

**Proof.** The square changes by 4h(r+h) and the mixed term changes by 4bhs. The expression is symmetric under exchange of the components together with their framings, so it defines a phase on pairs modulo two. For a general symmetric matrix the difference from changing x to x + 2z is four times the sum of zᵀAx and zᵀAz.
-/

theorem surQParity (a b c r s h : Int) :
    surQ a b c (r+2*h) s - surQ a b c r s =
    4*(a*h*(r+h)+b*h*s) := by
  simp only [surQ]
  grind

/-!

**Exercise 50.3 · A direct slide proof.** Recheck the slide formula for a two-component semion sum by a change of variables.

**Solution.** The new quadratic expression on (r,s) equals the old one on (r,s+kr). This linear change permutes the parity classes because subtraction gives its inverse. The preceding lemma allows reduction of the new coordinates modulo two. Thus the entire sum is unchanged even if individual contributions move between labels.
-/

theorem surQSlide (a b c k r s : Int) :
    surQ (surFrame a b c k) (b+k*c) c r s =
    surQ a b c r (s+k*r) := by
  simp only [surQ, surFrame]
  grind

/-!

**Exercise 50.4 · A vanishing example.** Evaluate the raw semion sum of the zero-framed Hopf link and compare it with that of a single component of framing two.

**Solution.** On the Hopf link three colorings give one and the coloring with two s labels gives minus one. Their sum is two. Its matrix has signature zero and size two, so the corrected value is 1/√2. For the single component the two terms are 1 and i², which cancel. A nonzero normalization factor cannot restore a vanished sum.
-/

theorem surSemionTests :
    surAdd (3,0) (-1,0) = (2,0) ∧
    surAdd (1,0) (surCMul (0,1) (0,1)) = (0,0) := by
  decide

/-!
# 51. Lens spaces as tests of normalization

A single unknot of framing p presents L(p,1). Denote the sign of the integer by sgn(p), taking value zero at zero. The surgery formula gives the particularly useful expression

Z(L(p,1)) = D⁻² κ^(−sgn(p)) Σⱼ dⱼ² θⱼ^p.

Allowing p = 0 includes S² × S¹. At p = 1 the sum is p₊ and at p = −1 it is p₋, so the answer in both cases is 1/D. This pair of checks detects a reversal of the signature factor that a calculation confined to zero-framed links might never reveal. Orientation reversal sends a positive coefficient to its negative and conjugates the expression.

## What the integral coefficient can detect

If every twist has order dividing N then on positive coefficients the invariant is periodic with period N. The same holds on negative coefficients separately. For positive p and p + N, equality of the invariants says very little about homeomorphism. The orders of first homology already distinguish these lens spaces. A finite list of such theories with bounded twist orders would still have a common positive period on this family.

For a quantitative interpretation, divide the squared dimensions by D². They give positive weights of sum one, so the uncorrected average of the pth powers of the twists has absolute value at most one. Equality forces every summand to have the same argument by the equality case of the triangle inequality. The unit summand is one. Hence absolute value one is equivalent to every pth twist power being one. In particular this test determines the least common multiple of the twist orders from the sequence of absolute values, provided that finite orders are known. Finiteness of twist orders in a general modular category is a theorem of Vafa type. It is immediate from the root of unity formulas in the examples here.

For the semion theory the sum is 1 + i^p. We model one positive twist by rotating a pair of integer coordinates. The recursion below concerns nonnegative exponents and the signature correction will still be applied separately.
-/

def surPhase : Nat → SurSlope
  | 0 => (1,0)
  | n+1 => surCMul (0,1) (surPhase n)

def surSemionSum (n : Nat) : SurSlope :=
  surAdd (1,0) (surPhase n)

/-!

**Proposition 51.1 · Period four.** For every natural n the raw semion sum at n+4 equals that at n.

**Proof.** A quarter turn sends (a,b) to (−b,a). Two such turns negate the pair, and two further turns restore it. Applying the result to the power at n and adding the unit contribution proves the assertion. At n = 0 the raw period crosses a change of signature, so it need not give a period of Z there.
-/

theorem surPeriod (n : Nat) :
    surSemionSum (n+4) = surSemionSum n := by
  simp [surSemionSum, surPhase, surCMul, surAdd]

/-!

**Lemma 51.2 · Cancellation at two.** The raw sum vanishes for n = 2 and the next three raw sums are 1−i, two and 1+i, respectively.

**Proof.** The powers of i along this part of its orbit are −1, −i, 1 and i. Adding the unit contribution gives the four values. Together with the period this detects all positive coefficients for which the invariant vanishes.
-/

theorem surPeriodValues :
    surSemionSum 2 = (0,0) ∧ surSemionSum 3 = (1,-1) ∧
    surSemionSum 4 = (2,0) ∧ surSemionSum 5 = (1,1) := by
  decide

/-!
## A comparison at fixed first homology

The numerator of the filling fraction gives the order of first homology. The denominator can affect the surgery sum even with this order fixed. We compare L(5,1) and L(5,2). The second is the positive Hopf chain with framings three and two. Its matrix has positive first principal minor and determinant five, hence is positive definite. Completing a square gives the same test, with positive coefficients three and five thirds. Thus the signature is two. Its raw sum consists of four terms. The mixed coloring has exponent three plus two plus twice the linking number.

**Exercise 51.3 · Raw Hopf sum.** Evaluate those four terms for L(5,2).

**Solution.** The exponents are 0, 3, 2 and 7. Their phases are 1, −i, −1 and −i, giving −2i. Reversing the orientation of one component changes the mixed exponent by four, so the answer is independent of that choice.
-/

theorem surLensFiveTwo :
    surAdd (surSemionSum 3)
      (surAdd (surPhase 2) (surPhase 7)) = (0,-2) := by
  decide

/-!

**Exercise 51.4 · Comparing both lens spaces.** Determine the two normalized answers and check whether they agree after reversing orientation.

**Solution.** For L(5,1), the sum 1+i cancels the factor κ up to √2, giving 1/√2 after division by two. For L(5,2) the factor κ⁻² = −i changes −2i to −2 and the denominator is D³ = 2√2. Thus the second answer is −1/√2. Both numbers are real, so reversal preserves their difference. This example also warns against inserting the rational number 5/2 directly as an exponent of a categorical twist. The surgery operation has been specified by a whole chain.
-/

theorem surLensSigns :
    surCMul (1,-1) (surSemionSum 5) = (2,0) ∧
    surCMul (0,-1) (0,-2) = (-2,0) := by
  decide

/-!
# 52. The torus and its two preferred moves

What does the matrix S have to do with an actual change of coordinates on a torus? View a standard solid torus as a cobordism from the empty surface to its boundary. Inserting a ribbon along its core with simple label j gives a state eⱼ. The torus part of the Reshetikhin–Turaev modular functor theorem identifies these states as a basis, using a standard choice of framing and meridian. It identifies the pairing with the oppositely oriented boundary by the corresponding dual states. We take the existence and nondegeneracy of this construction as input. The evaluations below explain the matrices directly in this basis.

Use the integral matrices s and t acting on columns by

s(p,q) = (−q,p),     t(p,q) = (p+q,q).

The first exchanges a meridian and longitude up to sign. The second is the positive twist about a meridian in our convention. A diffeomorphism of the torus acts on first homology preserving the intersection pairing, so its determinant is one. The classification of torus mapping classes identifies this group with SL(2,ℤ). We use lower case letters for its elements and capital letters for chosen linear operators on the states. Operator products act on the rightmost vector first.

## Reading the matrix coefficients by closing the cobordism

The meridian twist extends over the solid torus and adds one full positive twist to the core ribbon. The corresponding operator in the chosen lift is T. Sewing two solid tori with meridians exchanged gives the three-sphere. Their cores are a Hopf link. With the dual label on the testing side, the evaluation divided by D is Hᵢⱼ/D, exactly Sᵢⱼ. The bare link evaluation is multiplied by the empty three-sphere value Z(S³) = 1/D. In particular the vacuum coefficient S₀₀ is 1/D, whereas the identity gluing in the state pairing gives one. The latter closes the empty solid torus to S² × S¹.

A meridian measurement on label j, given by a loop of label dual to i, acts on eⱼ by Hᵢⱼ/dⱼ = Sᵢⱼ/S₀ⱼ. Indeed closing the core strand multiplies the scalar by dⱼ. Along the longitude a parallel copy instead fuses with the core. Thus exchanging meridian and longitude will relate diagonal operators to fusion matrices. The direction in which the measuring loop runs specifies whether the label or its dual occurs.
-/

def surS (u : SurSlope) : SurSlope := (-u.2, u.1)

def surT (a : Int) (u : SurSlope) : SurSlope :=
  (u.1 + a*u.2, u.2)

/-!

**Lemma 52.1 · Coordinates of a twist.** Successive meridian twists with integral exponents a and b combine by addition.

**Proof.** The longitude coefficient q remains fixed. The meridian coefficient gains bq and then aq, altogether (a+b)q. Negative values give the inverse twists.
-/

theorem surTwistAdd (a b : Int) (v : SurSlope) :
    surT a (surT b v) = surT (a+b) v := by
  apply Prod.ext <;> simp only [surT] <;> grind

/-!

**Proposition 52.2 · The continued fraction word.** The prefix operation of Chapter 46 is t raised to a followed in matrix notation by s, that is, tᵃs acting on a column.

**Proof.** Apply s first to get (−q,p). The twist adds ap to the first entry, giving (ap−q,p). Consequently the word t raised to a₁ times s through t raised to aᵣ times s sends the standard meridian to the chain slope. The identification follows by induction on the list of coefficients.
-/

theorem surWord (a : Int) (v : SurSlope) :
    surT a (surS v) = surPrefix a v := by
  apply Prod.ext <;> simp only [surS, surT, surPrefix] <;> grind

/-!
For a single integral surgery the matrix coefficient of the word S T^p S is particularly simple between vacuum states. In explicit notation it is

(S T^p S)₀₀ = Σⱼ S₀ⱼ θⱼ^p Sⱼ₀ = D⁻² Σⱼ dⱼ² θⱼ^p.

Comparison with Chapter 51 shows the exact missing factor κ raised to the negative signature. The matrices represent mapping classes projectively. A word describing a three-manifold carries a choice of lift, and the surgery normalization corrects that choice. Treating this matrix coefficient by itself as a closed oriented invariant would give a wrong answer even for the sphere.

**Exercise 52.3 · A change of marking.** Verify that the exchange s squared reverses both slopes, and interpret this effect on a core state.

**Solution.** Two exchanges carry (p,q) to (−p,−q). The unoriented meridian is unchanged, but the core orientation reverses. Thus its simple label becomes the dual. This is the geometric content of S² = C.
-/

theorem surHalfTurn (v : SurSlope) :
    surS (surS v) = surScale (-1) v := by
  simp [surS, surScale]

/-!

**Exercise 52.4 · Tracking the first column.** Use t³s t²s on the standard meridian. Then apply one more s on the left. Why are the two resulting columns different?

**Solution.** The first word gives (5,2). Applying the leftmost s gives (−2,5). The first column describes the filling slope in the original knot coordinates. The last exchange uses the complementary solid torus coordinates, in which its meridian is the old longitude up to sign. This exchange is part of computing a vacuum pairing.
-/

theorem surComplement :
    surT 3 (surS (surT 2 (surS (1,0)))) = (5,2) ∧
    surS (5,2) = (-2,5) := by
  decide

/-!
# 53. The projective action and the anomaly

For the transformations of the preceding chapter the usual presentation of SL(2,ℤ) has relations

s⁴ = 1,     (st)³ = s².

The first is explained by the half turn. To see why these generators suffice, use powers of t to subtract integer multiples of the second coordinate from the first, and s to exchange their roles with a sign. The Euclidean algorithm carries any primitive first column to (1,0), allowing s² at the last step. A determinant-one matrix with this first column is a power of t. Completeness of the two displayed relations is the classical presentation theorem for the modular group with its central sign retained.

On torus states the first relation holds exactly because duality on simple classes is involutive. The second relation in our chosen lift becomes

(ST)³ = κ S².

Here the phase in the surgery formula reappears. We use the modular twist identity as an input, in the normalized form S T S = κ T⁻¹ S T⁻¹. For example, in the notation of Bruillard, Ng, Rowell and Wang the unnormalized matrix is H and the scalar on the right in that identity is p₊. Dividing both sides by D² gives our formula. Multiplying the normalized identity on the right by T S T yields κ T⁻¹ S² T. Since dual labels have equal twists, charge conjugation commutes with T, giving the stated relation. Thus the two relations hold after quotienting the linear group by nonzero scalars, which is precisely a projective representation.
-/

def surST (v : SurSlope) := surS (surT 1 v)

/-!

**Proposition 53.1 · The integral relation.** Three successive applications of st give the half turn on every integral column.

**Proof.** The first image of (p,q) is (−q,p+q). The second is (−p−q,p). Applying st once more gives (−p,−q).
-/

theorem surSTCube (v : SurSlope) :
    surST (surST (surST v)) = surS (surS v) := by
  apply Prod.ext <;> simp only [surST, surS, surT] <;> omega

/-!
## A phase seen on every state

At level one clear the denominator √2 of S and write M for the resulting H T. It has rows (1,i) and (1,−i). A vector is now a pair of complex numbers, each represented by two integral coordinates when we test the integral matrix identity. The symbolic calculation extends to complex coordinates by linearity. We check the full matrix cube, since a vacuum coefficient by itself could miss a relative phase on the other simple.
-/

abbrev SurWave := SurSlope × SurSlope

def surM (v : SurWave) : SurWave :=
  (surAdd v.1 (surCMul (0,1) v.2),
   surAdd v.1 (surCMul (0,-1) v.2))

def surWaveScale (z : SurSlope) (v : SurWave) : SurWave :=
  (surCMul z v.1, surCMul z v.2)

/-!

**Lemma 53.2 · The semion cube.** The cube of M is the scalar 2+2i times the identity.

**Proof.** Multiplying the two rows into the columns once gives first row (1+i,1+i) and second row (1−i,−1+i). Multiplication by M again cancels both off-diagonal entries and gives 2+2i on each diagonal. The denominator of the normalized cube is 2√2. The quotient is κ, as S² acts trivially on these self-dual labels.
-/

theorem surMCube (v : SurWave) :
    surM (surM (surM v)) = surWaveScale (2,2) v := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := v
  simp only [surM, surWaveScale, surCMul, surAdd, Prod.mk.injEq]
  omega

/-!
## Two ways to keep track of the phase

On the torus alone choose a scalar z with z³ = κ⁻¹. Replacing T by zT gives a linear representation of SL(2,ℤ) by the presentation. There are three possible roots. This new operator has vacuum eigenvalue z. Losing track of the distinction between this operator and the ribbon twist T would alter every surgery computation involving a framing.

For surfaces in general one can use the extended cobordism formulation of the Reshetikhin–Turaev theory. A surface is equipped with a Lagrangian subspace of its real first homology for the intersection form. A cobordism carries an integer weight. Composition includes a correction by the Maslov index, an integer signature associated to three Lagrangians at the seam. We use the extended gluing theorem, including its associativity, as an external input. The discussion by Gilmer and Masbaum gives a detailed convention for these extensions. Changing the sign convention for the integer generator inverts its assigned scalar. We choose that generator to act by κ. The word discrepancy above then represents one unit of weight. No particular cube root is needed to remember a weight.

**Exercise 53.3 · Repeating a relator.** In the semion theory, how many repetitions of the projectively trivial word (ST)³ S⁻² first act by the identity in the chosen lift?

**Solution.** The scalar is exp(πi/4), so its order is eight. Equivalently the unnormalized number 1+i has fourth power −4 and eighth power 16. Dividing by the corresponding powers of √2 gives −1 and 1, ruling out every smaller divisor of eight.
-/

theorem surPhaseOrder :
    surCMul (0,2) (0,2) = (-4,0) ∧
    surCMul (-4,0) (-4,0) = (16,0) := by
  decide

/-!

**Exercise 53.4 · Correcting the torus lift.** Measure phases in units of π/12 for the semion theory. Which integral shift on each T cancels the phase discrepancy in the cube?

**Solution.** The discrepancy is three units. A shift of minus one on each occurrence gives zero in the cube. The other choices modulo twenty-four are seven and fifteen units, differing successively by eight units, the phase of a cube root of unity.
-/

theorem surLiftChoices :
    3 + 3*(-1 : Int) = 0 ∧
    (3 + 3*7) % 24 = 0 ∧ (3 + 3*15) % 24 = 0 := by
  decide

/-!
# 54. Gluing cobordisms and taking traces

A closed manifold gives a number. Cutting it along a surface should express that number as a contraction, and the vectors on either side must depend only on the pieces with their boundary identifications. This is the structural content of a three-dimensional topological quantum field theory, abbreviated TQFT. We first spell out the ordinary oriented axioms. In the presence of a framing anomaly use the extended data of Chapter 53 throughout, so all compositions below carry their prescribed weights.

**Figure 54 · Gluing.** Two cobordisms composed in succession give one linear map. Its factorization through the state space of the seam is the gluing law.

For a closed oriented surface Σ assign a finite dimensional complex vector space V(Σ). A compact oriented cobordism W from Σ to Γ has incoming boundary identified with the orientation reverse of Σ and outgoing boundary identified with Γ. It gives a linear map V(Σ) to V(Γ). A diffeomorphism respecting these identifications preserves the map. A product cylinder gives the identity, and sewing the outgoing end of W to the incoming end of U gives the composite in the order Z(U)Z(W). Disjoint unions give tensor products, compatibly with interchanging components. The empty surface has space the ground field. These are the rules of a symmetric monoidal functor on the appropriate cobordism category.

## Duality without choosing an inner product

Bend a cylinder to regard both ends as incoming. Its value pairs V of the reversed surface with V(Σ). Bending in the opposite direction supplies a coevaluation tensor. Gluing one end of each together straightens to the cylinder, so the two composites in the duality identities are identities. In particular the pairing is perfect. If vᵢ is a basis and φᵢ its dual, the coevaluation tensor in the appropriate order is Σᵢ vᵢ ⊗ φᵢ. Substituting a new basis introduces two mutually inverse change-of-basis matrices, hence leaves the tensor unchanged. In a unitary theory reflection also gives a Hermitian structure. The pairing just constructed is bilinear on two different spaces.

Cut a closed manifold into a piece from the empty surface to Σ and a piece in the reverse direction. The value is the second functional applied to the first vector. For a nonseparating cut we obtain an endomorphism instead. Contraction of its two boundary indices gives the trace. These statements are deductions from the axioms. Constructing the spaces and cobordism maps from a modular category and proving that the closed sector has the normalization of Chapter 49 is the Reshetikhin–Turaev TQFT theorem, which we invoke here.
-/

abbrev SurOperator := SurSlope × SurSlope

def surApply (a : SurOperator) (v : SurSlope) : SurSlope :=
  (surDot a.1 v, surDot a.2 v)

def surClose (a : SurOperator) : Int := a.1.1 + a.2.2

def surProduct (a b : SurOperator) : SurOperator :=
  ((a.1.1*b.1.1 + a.1.2*b.2.1, a.1.1*b.1.2 + a.1.2*b.2.2),
   (a.2.1*b.1.1 + a.2.2*b.2.1, a.2.1*b.1.2 + a.2.2*b.2.2))

/-!

**Lemma 54.1 · Cutting twice.** In an integral two-state model the map represented by the product of two matrices acts by successive applications, the right factor first.

**Proof.** Each output coordinate sums over the two intermediate states. Distribute the two coefficients of the outer map and collect the contributions from each input coordinate. This gives the row of the product paired with the original vector.
-/

theorem surSew (a b : SurOperator) (v : SurSlope) :
    surApply (surProduct a b) v = surApply a (surApply b v) := by
  apply Prod.ext <;>
    simp only [surApply, surProduct, surDot] <;> grind

/-!

**Proposition 54.2 · Moving a cut.** Closing a two-state product gives the same answer in either cyclic order.

**Proof.** The sum over the two indices has four terms. Exchanging the order of the factors swaps the two mixed terms and reverses scalar products. In arbitrary finite dimensions even the source and target spaces of one factor may differ, since the argument simply interchanges two finite summations.
-/

theorem surTraceCyclic (a b : SurOperator) :
    surClose (surProduct a b) = surClose (surProduct b a) := by
  simp only [surClose, surProduct]
  grind

/-!
## Mapping tori

An orientation preserving diffeomorphism f of Σ gives a cylinder with one boundary marking changed by f. Closing that cylinder gives the mapping torus. Its value is the trace of the operator of the cylinder, with the lift induced by the closure. If f is the identity, take the product structure with the unshifted weight. We obtain Z(Σ × S¹) = dim V(Σ). Thus the characteristic numbers of a family of closed three-manifolds must be nonnegative integers. For a general mapping class a projective operator has no intrinsic trace. Its scalar must be fixed by the extended data before this assertion can be used.

**Exercise 54.3 · Testing the product.** Compute the product of the torus with a circle in the semion theory, using the trace and then the surgery sum.

**Solution.** There are two basis labels, giving trace two. For a separate check use the classical surgery description of the three-torus by the Borromean rings with all framings zero. Their linking matrix vanishes although the link is nonsplit. Every one of the eight binary colorings therefore contributes one in the semion theory. Division by D⁴ = 4 gives two. The cited Borromean presentation is an additional topological fact.
-/

theorem surThreeTorus :
    surClose ((1,0),(0,1)) = 2 ∧ (2 : Nat)^3 = 4*2 := by
  decide

/-!

**Exercise 54.4 · A gluing contraction.** For a vector with coordinates (2,−1), a map with rows (1,2) and (3,1), and a final functional with row (4,−2), evaluate the closed contraction.

**Solution.** The intermediate vector is (0,5). Its pairing with the functional is −10. Contracting the map with the functional first gives the row (−2,6), leading to the same scalar. There is no positivity requirement on a general bilinear gluing of different pieces.
-/

theorem surContraction :
    surDot (4,-2) (surApply ((1,2),(3,1)) (2,-1)) = -10 ∧
    surDot (-2,6) (2,-1) = -10 := by
  decide

/-!
# 55. Sewing labeled surfaces

A circle cut on a two-dimensional surface introduces two boundary circles. To reconstruct the state space one needs to remember what is allowed to pass through the cut. For a modular category the answer is a finite sum over simples. This is the sewing axiom of its modular functor. We now use the labeled version of that theorem, with marked circles or, equivalently here, their capped disks carrying labeled points and tangent data. The additional markings fix how to align the ribbons during gluing.

**Figure 55 · Sewing two pairs of pants.** The inside circles are matched with dual labels. For each label contract the two corresponding states, then sum over the label.

Orient boundary circles consistently with the surface. The sewing rule for a cut along one circle expresses the old space as a direct sum of the spaces on the cut surface with labels i and its dual assigned to the two new circles. When the cut separates the surface, each summand is a tensor product of the spaces of its two pieces. No extra dᵢ multiplies the dimension of this summand. Factors depending on normalizations of particular gluing maps disappear on taking dimensions, since each summand is included once by an isomorphism.

## The pair of pants

For a sphere with labeled points a₁ through aₙ, all taken in the same outgoing convention, the space is the morphism space from the tensor unit to the ordered tensor product of those labels. Choose parenthesizations and arcs for this description. Braiding and associativity give the comparisons when those choices change. For two labels the space is one-dimensional if they are dual and zero otherwise, by rigidity and Schur's lemma. For three labels a,b and the dual of c the space is isomorphic to the multiplicity space of c in a tensored with b. This is the basic pair of pants calculation.

There is a useful proof of the four-point dimension rule that exposes the role of the cut. Let U be a tensored with b and V be c tensored with d. Resolve U as the sum of its simple constituents tensored with their multiplicity spaces. The space of maps from the unit to U tensored with V becomes the direct sum over i of

Hom(i,U) ⊗ Hom(dual of i,V).

The map from a summand inserts coevaluation for i followed by the two specified morphisms. Its inverse can be written by composing with projections from U and using rigidity. Semisimplicity makes the sum of the inclusion-projection pairs the identity. Thus a decomposition along the other pairing of four points gives equal total dimension. The resulting comparison of bases is an associativity matrix, often called an F-matrix. An equality of dimension counts alone never determines its individual entries.

At level two, four copies of x give two independent states. The first two x labels can combine to the unit or to y, and each choice forces the last two to have the matching output. Six copies give more possibilities. We will count them without drawing each tree.
-/

def surWalk : Nat → SurFusion
  | 0 => (1,0,0)
  | n+1 => surByX (surWalk n)

/-!

**Lemma 55.1 · Two more punctures.** The multiplicity vector for n+2 copies of x is the sum of the vector for n copies and its reversal.

**Proof.** Starting from the unit, each new x applies multiplication by x. The square of that operator is the identity plus multiplication by y. The latter reverses the two outside coordinates, proving the recurrence.
-/

theorem surTwoSteps (n : Nat) :
    surWalk (n+2) =
    surPlus3 (surWalk n) (surByY (surWalk n)) := by
  exact surFusionSquare (surWalk n)

/-!

**Proposition 55.2 · Even numbers of x labels.** For 2r+2 copies of x the multiplicities of the unit and y are both 2 to the power r, and the multiplicity of x vanishes.

**Proof.** Two copies give one unit and one y. If the vector is symmetric with vanishing middle entry it equals its own reversal. Adding that reversal therefore doubles both outside entries and preserves the zero. This proves the claim by induction and gives the dimension of the corresponding punctured sphere as the first entry.
-/

theorem surEvenWalk (r : Nat) :
    surWalk (2*r+2) = ((2 : Int)^r,0,(2 : Int)^r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)+2 = 2*r+2+2 by omega, surTwoSteps, ih]
    simp [surPlus3, surByY, Int.pow_succ]
    omega

/-!
The initial empty sphere deserves its own case. Its space is the endomorphism space of the unit and has dimension one. The exponent formula above starts at two points. Also the scalar count only detects the dimension of the invariant subspace in a tensor power. It does not tell us that a braid acts trivially there. Already the two possible intermediate labels for four x points carry different twist scalars, so a twist about the separating circle distinguishes these channels.

**Exercise 55.3 · An odd number of points.** Determine the full output for an odd number of x labels and the dimension of its sphere space.

**Solution.** Starting with one x gives multiplicity one on x alone. Adding two more x labels doubles this vector by the same reversal argument. Thus 2r+1 copies have 2 to the power r copies of x and no unit summand. The sphere space is zero. That vanishing is compatible with a large nonzero tensor product.
-/

theorem surOddWalk (r : Nat) :
    surWalk (2*r+1) = (0,(2 : Int)^r,0) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2*(r+1)+1 = 2*r+1+2 by omega, surTwoSteps, ih]
    simp [surPlus3, surByY, Int.pow_succ]
    omega

def surChannels (u v : SurFusion) : Int :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

/-!

**Exercise 55.4 · Counting across two different cuts.** On a sphere with six x points compare a cut separating three from three with a cut separating two from four.

**Solution.** Three copies have output x with multiplicity two. Pairing with three copies on the other side gives four states. Two copies have outputs unit and y once each, while four copies have each twice. The second cut gives two plus two states. The equality checks the channel sum for these decompositions.
-/

theorem surSixPoints :
    surChannels (surWalk 3) (surWalk 3) = 4 ∧
    surChannels (surWalk 2) (surWalk 4) = 4 := by
  decide

/-!
# 56. Diagonalizing fusion and the Verlinde formula

The sphere calculation is efficient for a few labels. With many labels it asks for products of large matrices of nonnegative integers. Torus measurements give simultaneous eigenvalues and turn those products into products of scalars. This is also a conceptual explanation of the appearance of the Hopf link matrix in the dimensions of spaces on surfaces of arbitrary genus.

For a fixed simple j write χⱼ(i) = Sᵢⱼ/S₀ⱼ. This is well defined because S₀ⱼ = dⱼ/D is positive. It is the scalar obtained by encircling the j strand with a meridian labeled by the dual of i. A pair of separated meridians, labeled by the duals of a and b, acts by the product χⱼ(a)χⱼ(b). Bring the two meridians together as parallel circles in the annulus. Cabling interprets them as one loop carrying the tensor product. By rigidity and braiding this object decomposes as the sum of the duals of k with multiplicities N(a,b,k). Additivity of the categorical trace therefore gives

χⱼ(a)χⱼ(b) = Σₖ N(a,b,k) χⱼ(k).

The unit maps to one. Hence χⱼ extends to an algebra homomorphism from the complex fusion algebra to the complex numbers. This argument uses the ribbon identities and the chosen directions of the loops. Reversing all measuring loops would conjugate the characters.

## Inverting the character table

The evaluation map sending z to the list of χⱼ(z) is an algebra isomorphism to a product of copies of the ground field. Indeed its matrix is the transpose of S followed by division in row j by S₀ⱼ. Both matrices are invertible. In particular the fusion algebra is semisimple, without requiring any independent diagonalizability assumption on its multiplication operators.

Multiply the preceding identity by S₀ⱼ, then by the conjugate of S(c,j), and sum over j. Unitarity collapses the right side to the multiplicity of c. Writing the indices as arguments to avoid ambiguity, the Verlinde formula becomes

N(a,b,c) = Σⱼ S(a,j) S(b,j) conjugate(S(c,j)) / S(0,j).

Here N(a,b,c) is the number of copies of c in a tensored with b. With a column convention for multiplication by a, the rows of the evaluation map are left eigenvectors, which explains the conjugate on the output entry in the inverse. When c is the unit the formula gives the Kronecker delta pairing a with the dual of b by S² = C. For arbitrary c the answer is a nonnegative integer because of its construction as a multiplicity, even when the summands are complicated algebraic numbers.

## Testing all three characters

For the level-two theory the three characters on a vector (u,v,w) in the unit, x, y basis are

u + √2 v + w,     u − w,     u − √2 v + w.

The radical coordinate arithmetic of Chapter 47 lets us test them simultaneously on integral inputs, retaining both irrational eigenvalues. Once evaluated on multiplication by the generators x and y, equality on the entire fusion algebra follows by linearity.
-/

def surEvaluate (z : SurFusion) : SurRow :=
  ((z.1 + z.2.2, z.2.1), (z.1 - z.2.2, 0),
   (z.1 + z.2.2, -z.2.1))

def surPointwise (u v : SurRow) : SurRow :=
  (surRootMul u.1 v.1, surRootMul u.2.1 v.2.1,
   surRootMul u.2.2 v.2.2)

/-!

**Proposition 56.1 · Eigenvalues of x.** Applying the character table after tensoring with x multiplies the three evaluations by √2, zero and −√2 respectively.

**Proof.** Substitute (v,u+w,v) in the displayed characters. The first becomes 2v + √2(u+w), the middle vanishes and the third becomes 2v − √2(u+w). These are precisely the three pointwise products.
-/

theorem surDiagonalX (z : SurFusion) :
    surEvaluate (surByX z) =
    surPointwise surRx (surEvaluate z) := by
  obtain ⟨u,v,w⟩ := z
  simp only [surEvaluate, surByX, surPointwise, surRx,
    surRootMul, Prod.mk.injEq]
  omega

/-!

**Lemma 56.2 · Eigenvalues of y.** Applying the character table after tensoring with y preserves both outside evaluations and negates the middle one.

**Proof.** Interchanging u and w preserves their sum and negates their difference. The radical coefficients remain unchanged. The three eigenvalues are therefore 1, −1 and 1.
-/

theorem surDiagonalY (z : SurFusion) :
    surEvaluate (surByY z) =
    surPointwise ((1,0),(-1,0),(1,0)) (surEvaluate z) := by
  obtain ⟨u,v,w⟩ := z
  simp only [surEvaluate, surByY, surPointwise,
    surRootMul, Prod.mk.injEq]
  omega

/-!

**Exercise 56.3 · Undoing the transform.** Reconstruct twice the unit coefficient of an integral vector from the rational parts of its first two evaluations.

**Solution.** The rational parts are u+w and u−w. Their sum is 2u and their difference is 2w. The radical coefficient of the first evaluation supplies v. Thus no information is lost, even though arbitrary prescribed integral coordinates in the target need not come from an integral vector.
-/

theorem surRecover (z : SurFusion) :
    (surEvaluate z).1.1 + (surEvaluate z).2.1.1 = 2*z.1 ∧
    (surEvaluate z).1.1 - (surEvaluate z).2.1.1 = 2*z.2.2 ∧
    (surEvaluate z).1.2 = z.2.1 := by
  simp only [surEvaluate]
  grind

/-!

**Exercise 56.4 · A product in character coordinates.** Recover the square of x from its three eigenvalues.

**Solution.** Their squares are 2, zero and 2. The preceding reconstruction yields u = w = 1 and v = 0. This is the unit plus y, matching the two allowed intermediate labels for two x points. The middle zero distinguishes the product from twice the unit even though both have dimension two.
-/

theorem surRecoverSquare :
    surPointwise surRx surRx = surEvaluate (1,0,1) ∧
    surEvaluate (1,0,1) ≠ surEvaluate (2,0,0) := by
  decide

/-!
# 57. Counting states in higher genus

Let Σ be a connected surface of genus g with n marked points carrying simple outgoing labels a₁ through aₙ. We seek the dimension of its state space. Cut along g disjoint nonseparating circles chosen so that the cut surface is connected of genus zero. Each cut introduces a pair of labels, one the dual of the other, to be summed over by the sewing rule. In the fusion algebra define the handle element

h = Σᵢ i · (dual of i).

Let ε take the coefficient of the unit. The labeled sphere rule and the distributive law now give

dim V(Σ) = ε(a₁ … aₙ h^g).

Indeed expanding h^g chooses one label for each of the cuts and ε counts the morphisms from the unit on the sphere for that choice. This proof works for g = 0 with the empty power interpreted as the unit. The dimensions computed this way are independent of the arcs selected to describe the sphere because fusion is associative and commutative.

## The higher genus formula

By unitarity of S the value of χⱼ on the dual of i is the complex conjugate of χⱼ(i). To see this, symmetry and unitarity give the conjugate matrix as S⁻¹, while S² = C gives S⁻¹ = CS. The first row is real. Hence χⱼ(h) is the sum of the squared absolute values of the character on all simples. The jth column of S has squared norm one, so

χⱼ(h) = 1/S(0,j)².

Inverting the character table at the unit gives ε(z) = Σⱼ S(0,j)² χⱼ(z), as one sees first on a simple using S² and then by linearity. Apply this functional to the product of the point labels and the handle powers to obtain

dim V(Σ) = Σⱼ S(0,j)^(2−2g−n) S(a₁,j) … S(aₙ,j).

For the unmarked sphere the sum is one. For the unmarked torus every term is one and we recover the size of the simple label set. In the unmarked case of general genus, each term is (D/dⱼ) raised to 2g−2. This formula and the mapping torus trace together compute the closed invariant of the product of the surface with a circle.

There is an asymptotic consequence. For every simple j its product with its dual contains the unit once. Positivity gives dⱼ² at least one, with equality exactly when the product consists of the unit alone, equivalently when j is invertible. Divide the unmarked dimension by D raised to 2g−2 and let g tend to infinity. Each summand with dⱼ greater than one tends to zero, leaving the number of invertible labels. Thus the sequence of dimensions contains information about the distinguished subgroup of invertible objects.

## A closed calculation at level two

The handle element at level two is three copies of the unit plus one y. Its powers involve just these two labels. Write their coefficients as (u,w). Adding a handle acts by (3u+w,u+3w). The sum of the coefficients grows by a factor four and their difference by a factor two. This gives an elementary verification of the spectral calculation above. All coordinates of this particular recursion are nonnegative, but integral subtraction makes the two eigendirections easy to compare.
-/

def surHandle (v : SurSlope) : SurSlope :=
  (3*v.1 + v.2, v.1 + 3*v.2)

def surGenus : Nat → SurSlope
  | 0 => (1,0)
  | g+1 => surHandle (surGenus g)

/-!

**Lemma 57.1 · Two growth rates.** After one handle the sum of the coordinates is four times its old value and the difference is twice its old value.

**Proof.** Add 3u+w to u+3w to get 4u+4w. Subtract them in that order to get 2u−2w. These are the two eigenvalue equations for the coordinate functionals.
-/

theorem surHandleRates (v : SurSlope) :
    (surHandle v).1 + (surHandle v).2 = 4*(v.1+v.2) ∧
    (surHandle v).1 - (surHandle v).2 = 2*(v.1-v.2) := by
  simp only [surHandle]
  omega

/-!

**Proposition 57.2 · All genera at level two.** The sum and difference after g handles are respectively the gth powers of four and two.

**Proof.** On the empty product both functionals take value one. Iterate the one-handle identities, using the power recursion. Adding the resulting equations shows that twice the unmarked dimension is 4^g + 2^g. This agrees with the three summands of the Verlinde formula since the first and third dimensions are one and the middle dimension is √2.
-/

theorem surGenusRates (g : Nat) :
    (surGenus g).1 + (surGenus g).2 = (4 : Int)^g ∧
    (surGenus g).1 - (surGenus g).2 = (2 : Int)^g := by
  induction g with
  | zero => decide
  | succ g ih =>
    have h := surHandleRates (surGenus g)
    rw [surGenus, Int.pow_succ, Int.pow_succ]
    omega

/-!

**Exercise 57.3 · One marked point.** Compute the unmarked dimensions at genera two and three and the corresponding dimensions with one point labeled y.

**Solution.** The vectors after the first three handles are (3,1), (10,6) and (36,28). The unit coefficient supplies the unmarked answer. Multiplication by y interchanges the two coordinates, so the marked answers are six and twenty-eight. A single x would give zero since neither unit nor y becomes the unit on multiplication by x.
-/

theorem surGenusValues :
    surGenus 2 = (10,6) ∧ surGenus 3 = (36,28) := by
  decide

/-!

**Exercise 57.4 · A separating neck.** Cut a genus-three surface into pieces of genera one and two, each with a single new marking. Recover the unmarked dimension of genus three.

**Solution.** The x channel contributes zero. The unit channel contributes three times ten and the y channel contributes one times six. Thus the total is thirty-six. This checks a separating sewing against a calculation using three nonseparating cuts, with the y channel accounting for the entire difference between the answer and the product of the unmarked dimensions.
-/

theorem surSeparating :
    surDot (surGenus 1) (surGenus 2) = (surGenus 3).1 := by
  decide

/-!
# 58. An untwisted finite gauge theory

The preceding theory builds a topological number by correcting a framed link sum. Here is another route to a three-manifold invariant. Fix a finite group G. A field on a manifold M will be a principal G-bundle, with gauge transformations given by its bundle isomorphisms over M. Since the group is discrete these bundles are covering spaces with an additional action on each fiber. We assign weight one to each field before accounting for its symmetries. This is the untwisted finite gauge theory of Dijkgraaf and Witten, treated in detail by Freed and Quinn.

Assume first that M is connected. A basepoint and a point of the fiber identify a bundle by its holonomy homomorphism from the fundamental group to G. Conversely the universal cover times G modulo the diagonal action specified by a homomorphism constructs the bundle with that holonomy. Changing the lift of the basepoint conjugates the homomorphism, and automorphisms of a field are the elements centralizing its holonomy image. Thus the groupoid of bundles, whose arrows are all invertible, is equivalent to the action groupoid of G on the set of homomorphisms by conjugation.

## Why the denominator matters

For a groupoid with finitely many isomorphism classes and finite automorphism groups define its cardinality to be the sum over classes of reciprocal automorphism orders. For a finite group action on X the contribution from an orbit with stabilizer of order h is 1/h. Its size is the group order divided by h, so the total is the size of X divided by the group order. Consequently the closed partition function for connected M is

Z(G,M) = number of homomorphisms from π₁(M) to G divided by the order of G.

For a disjoint union take the product. This follows from the product of groupoids, since both the sets of classes and the automorphism groups form products. The empty manifold has one empty field and trivial symmetry. For a connected simply connected manifold the value is the reciprocal of the group order. An unweighted count of isomorphism classes would give one there, overlooking a symmetry group as large as G itself.

Connected sum of closed connected three-manifolds gives a free product of fundamental groups by van Kampen. A homomorphism from the free product is a pair of homomorphisms with no relation between their images. Hence the invariant of the connected sum is the product of the two values times the order of G. This agrees with the pattern of the surgery formula with D equal to the group order. We will explain that match using a category in Chapter 60.

**Lemma 58.1 · The orbit denominator.** Suppose a group of order n acts with two orbits of sizes r and s and stabilizer orders h and k, so n = rh = sk. Then the common numerator identity n(h+k) = (r+s)hk holds.

**Proof.** In the term nh replace n by sk, and in nk replace it by rh. Factoring out hk gives the result. Division by the positive product nhk gives exactly 1/h + 1/k = (r+s)/n. Summing the one-orbit equality proves the general assertion above.
-/

theorem surOrbitWeights (n r s h k : Nat)
    (a : n = r*h) (b : n = s*k) :
    n*(h+k) = (r+s)*h*k := by
  rw [Nat.mul_add]
  calc
    _ = s*k*h + r*h*k := by rw [← b, ← a]
    _ = _ := by grind

/-!
## Cyclic holonomy

For M = L(p,q) with p positive, an allowed holonomy is an element of G whose pth power is the identity. In an additive cyclic group of order n it is a residue x with n dividing px. Write d for the greatest common divisor of p and n. Cancelling d and using coprimality of the reduced factors shows that x runs over multiples of n/d. There are d such residues, giving the answer d/n. Thus every untwisted finite gauge theory has equal values on lens spaces of fixed p, since the fundamental group already determines the entire count. Compare this to the sign difference at p = 5 in Chapter 51.

For p = 0 the group of the three-manifold is infinite cyclic, so every element of G is allowed. The value is one even if G is nonabelian. Below we count solutions for one explicit cyclic group by filtering a list of representatives.
-/

def surCyclicCount (n p : Nat) : Nat :=
  ((List.range n).filter fun x => p*x % n == 0).length

/-!

**Proposition 58.2 · A six-element gauge group.** For cyclic G of order six and p equal to zero, two, three or five, the respective counts before division are six, two, three and one.

**Proof.** At zero all residues qualify. At two the residues are zero and three. At three the even residues qualify, and at five only zero survives. Dividing by six gives the four partition functions.
-/

theorem surSixGroup :
    surCyclicCount 6 0 = 6 ∧ surCyclicCount 6 2 = 2 ∧
    surCyclicCount 6 3 = 3 ∧ surCyclicCount 6 5 = 1 := by
  decide

/-!

**Exercise 58.3 · A nonabelian check.** Use the permutation group on three letters for a lens space with p = 2. Compare the homomorphism count with the sum over orbits.

**Solution.** The identity and three transpositions square to the identity. There are two conjugacy classes of solutions, with centralizers of orders six and two respectively. The weighted result is 1/6 + 1/2 = 4/6. An unweighted answer of two fails the comparison. The integer identity below clears a common denominator of twelve.
-/

theorem surTranspositions :
    (1 : Nat)*2 + 1*6 = 4*2 ∧
    3*2 = 6 := by
  decide

/-!

**Exercise 58.4 · Free generators.** For a connected sum of g copies of S² × S¹ compute the count for any finite group of order n.

**Solution.** There is a free generator for each summand. Its image can be chosen independently in n ways. The count is n^g, and dividing by n gives n raised to g−1 for g positive, with the reciprocal interpretation at zero. The checked identity verifies that adding a free generator multiplies the numerator by n.
-/

theorem surFreeGenerator (n g : Nat) :
    n^(g+1) = n^g*n := by
  exact Nat.pow_succ n g

/-!
# 59. Finite sums on a cut manifold

To give finite gauge theory a gluing law we need to choose what is held fixed on the common boundary. Let B(X) denote the groupoid of G-bundles on X. A state on a closed oriented surface Σ is a complex function on the set of isomorphism classes in B(Σ). This is a finite dimensional space because the surface group is finitely generated and G is finite. The oppositely oriented surface has the dual space identified by the bilinear pairing

⟨f,g⟩ = Σᵦ f(b) g(b) / |Aut(b)|.

The sum is over classes b, with one representative understood for computing the automorphism order. The pairing is perfect since in the delta function basis all diagonal entries are nonzero. In the unitary inner product one conjugates the first factor. The untwisted theory requires no phase when reversing the orientation of the action.

## Pulling back and summing forward

A cobordism W from Σ to Γ has restriction functors p and q from B(W) to the incoming and outgoing groupoids. Pull back a function f on the incoming classes by p. For a class c on Γ, the output is

Z(W)f(c) = Σₓ f(p(x)) |Aut(c)| / |Aut(x)|,

where the sum ranges over classes x on W with q(x) isomorphic to c. The factor in the numerator counts possible identifications of the outgoing restriction with the chosen representative of c. The denominator counts symmetries before imposing the identification. This formula includes the closed invariant by taking both boundary groupoids to be the one-object trivial groupoid of the empty surface. For a cylinder the restrictions are equivalences, so there is just one term at each class and the two orders cancel. This is a useful way to check where the numerator belongs.

Consider another cobordism U with incoming surface Γ. A field on the composite is described by a field x on W, a field y on U and an isomorphism between their restrictions to Γ. Indeed a bundle can be glued from these data using a boundary collar, and a morphism of glued bundles is exactly a pair of morphisms commuting with the identification. This is a groupoid version of a fiber product. A literal equality of isomorphism classes would discard choices of identifications.

For fixed classes x and y with matching boundary class c there are |Aut(c)| identifications, acted on by Aut(x) times Aut(y). The orbit denominator calculation therefore assigns the total mass

|Aut(c)| / (|Aut(x)| |Aut(y)|).

Multiplying by the final outgoing automorphism order and summing gives exactly the composite of the two displayed operators. If the classes do not match there is no identification and the contribution vanishes. This proves gluing, using only descent of bundles over collars and the finite orbit formula.

**Lemma 59.1 · Two possible incoming fields.** Suppose two incoming fields have automorphism orders a and b, and both restrict to the same boundary class of automorphism order c. Fix one following field of automorphism order e with that incoming class and final boundary order d. The two contributions to the outgoing value are the weights cd/(ae) and cd/(be). Applying the two cobordism operators successively gives the same answer.

**Proof.** Give the incoming fields coefficients u and v from a test function. The first operator gives uc/a + vc/b on the seam and the second multiplies this by d/e. Clear the positive common denominator abe. The result is (ucb + vca)d, equal to the sum of the two glued numerators ucdb and vcda. The identity below works with formal integral coefficients and extends to complex values by linearity.
-/

theorem surGlueWeight (a b c d u v : Int) :
    (u*c*b + v*c*a)*d = u*c*d*b + v*c*d*a := by
  grind

/-!
## Counting torus states for a nonabelian group

For a torus the isomorphism classes are simultaneous conjugacy classes of commuting pairs. Choose a representative x for the first conjugacy class. The second element must lie in its centralizer C(x), and the remaining change of representative acts on the second element by conjugation inside C(x). Thus the torus dimension is the sum over conjugacy class representatives of the numbers of conjugacy classes in the corresponding centralizers.

For the permutation group on three letters the identity has centralizer the whole group, with three classes. A transposition has cyclic centralizer of order two, and a three-cycle has cyclic centralizer of order three. The dimension is 3 + 2 + 3 = 8. We can test it against the value of the three-torus by enumerating commuting triples. Use the action on the three residues modulo three by the maps z ↦ a + ez, where e is one or minus one. There are six maps and all permutations occur. We record a map by its translation a and a Boolean specifying the negative sign.
-/

abbrev SurPerm := Int × Bool

def surPermutations : List SurPerm :=
  [(0,false),(1,false),(2,false),(0,true),(1,true),(2,true)]

def surAction (x : SurPerm) (a : Int) : Int :=
  (x.1 + if x.2 then -a else a) % 3

def surCommutes (x y : SurPerm) : Bool :=
  surAction x y.1 == surAction y x.1

def surPairCount (xs : List SurPerm) : Nat :=
  (xs.flatMap fun x => xs.filter (surCommutes x)).length

def surCentral (x : SurPerm) :=
  surPermutations.filter (surCommutes x)

/-!

**Proposition 59.2 · Three centralizers.** In this permutation model the numbers of ordered commuting pairs in the centralizers of the identity, a reflection and a nontrivial translation are eighteen, four and nine.

**Proof.** Two affine permutations commute exactly when their composites have equal translation terms, since their linear coefficients commute. For the full group sum the orders of the centralizers, getting six plus three times two plus two times three. In each cyclic centralizer all ordered pairs commute. The enumeration uses the translation test directly.
-/

theorem surCentralPairs :
    surPairCount (surCentral (0,false)) = 18 ∧
    surPairCount (surCentral (0,true)) = 4 ∧
    surPairCount (surCentral (1,false)) = 9 := by
  decide

/-!

**Exercise 59.3 · A trace without a basis.** Compute the three-torus invariant by summing the pair counts over all possible first holonomies.

**Solution.** A commuting triple is a first element together with a commuting pair in its centralizer. The total is 18 + 3 times 4 + 2 times 9, or 48. Division by six gives the predicted dimension eight. The checked count sums over all six elements before division, so it is independent of our choice of three conjugacy representatives.
-/

theorem surCommutingTriples :
    (surPermutations.map fun x =>
      surPairCount (surCentral x)).sum = 6*8 := by
  decide

/-!

**Exercise 59.4 · Which delta functions are fixed?** Let G be cyclic of order three. Under the permutation (a,b) ↦ (a,b+a) of torus holonomies, how many basis delta functions are fixed?

**Solution.** Conjugation is trivial, so there are nine basis elements. A fixed pair has a = 0 while b is arbitrary. The permutation operator has trace three. Pullback by its inverse gives the same fixed count, so this test is insensitive to a choice between the two conventions for the action on functions.
-/

theorem surFixedPairs :
    (((List.range 3).flatMap fun a =>
      (List.range 3).filter fun b => (b+a)%3 == b).length) = 3 := by
  decide

/-!
# 60. State sums, centers and doubling

Surgery begins with a global presentation by a link. A triangulation offers another way to cut a three-manifold into manageable pieces. In the finite gauge theory one can see the cut explicitly. Take a triangulation of a connected closed three-manifold and put a group element on each oriented edge, with reversal giving the inverse. Require the product along any two sides of a triangle to agree with the direct edge having the same endpoints. With a consistent path multiplication convention this means gᵢⱼ gⱼₖ = gᵢₖ. Such an assignment is flat.

Change the local trivialization independently at each vertex. A tuple of group elements hᵢ acts by sending the label on an edge from i to j to hᵢ gᵢⱼ hⱼ⁻¹. The two factors at any intermediate vertex cancel, so flatness is preserved. If v is the number of vertices, divide the number of flat assignments by the group order raised to v. The result is the cardinality of this action groupoid.

To compare with Chapter 58 choose a maximal tree and fix the trivialization at its root. There is exactly one choice of changes at the other vertices making every tree label the identity, obtained recursively along the unique paths. The remaining labels give a homomorphism out of the fundamental group. In the usual cellular presentation each edge outside the tree gives a generator and each triangle a relation, while three-cells do not change the fundamental group. Every homomorphism occurs, and the freedom to change the root acts by simultaneous conjugation. Thus the flat count before division is the number of homomorphisms times the group order raised to v−1. We have proved triangulation independence in this example without needing to relate two triangulations by moves.

**Lemma 60.1 · An added vertex.** If the number of flat assignments is multiplied by n when the number of vertices increases by one, the count divided by n raised to the vertex count stays unchanged for positive n.

**Proof.** Cross multiply the proposed equality. The identity n^(v+1) = n^v n makes the two sides equal. In the tree argument above n is the group order and the extra factor is the new choice of a trivialization.
-/

theorem surVertex (n v f : Nat) :
    (f*n)*n^v = f*n^(v+1) := by
  rw [Nat.pow_succ]
  grind

/-!
## The categorical state sum

A spherical fusion category generalizes this prescription. In the Turaev–Viro–Barrett–Westbury construction one sums over simple labels on oriented edges, with reversal using duals. Triangle spaces are the appropriate multiplicity spaces for fusing two labels to the third. Tetrahedra contribute tensors built from associativity and trace duality, and shared faces contract dual multiplicity spaces. With the usual spherical normalization the edge dimension factors and a reciprocal global dimension per vertex complete the state sum. Basis choices on faces cancel against the dual basis choices. The pentagon identity controls the replacement of two tetrahedra by three, and duality and the dimension identities enter the subdivision that inserts a vertex.

We invoke the full state sum invariance theorem here. Its hypotheses and normalization matter. Take a unitary fusion category C with its positive spherical structure. Its global dimension is the sum of the squared simple dimensions. The sphere invariant in the state sum is the reciprocal of this global dimension. For the category of finite dimensional G-graded vector spaces with ordinary associator, simples are group elements, all have dimension one, and a triangle space is one-dimensional precisely on the flat assignments. The tetrahedral coefficients in the canonical bases are one. The preceding elementary count is therefore this state sum, including each vertex factor.

A bridge to surgery is the center theorem of Turaev and Virelizier. The Drinfeld center of C consists of objects equipped with a natural family of isomorphisms moving that object past every other object in the tensor product, satisfying the half-braiding coherence condition. The center is modular in the setting above. The state sum of C agrees on closed oriented three-manifolds with the Reshetikhin–Turaev invariant of its center. The global dimension of the center is the square of the global dimension of C, so the D of the center is the global dimension of C itself. In particular the two normalizations on the sphere agree. This is a theorem comparing the full constructions, much stronger than matching one calibration.

## When a square really occurs

If C itself is unitary modular, the standard factorization theorem identifies its center with the tensor product of C and its reverse braided category with reversed twist. The two factors supply opposite half-braidings. Surgery evaluations multiply under this tensor product, since the labels are pairs, link evaluations factor, dimensions multiply and the two Gauss phases are inverse. The reverse theory gives complex conjugate answers. In this case the state sum on M equals the squared absolute value of Z from C.
-/

def surConj (z : SurSlope) : SurSlope := (z.1,-z.2)

/-!

**Proposition 60.2 · Removing a phase.** For integral complex coordinates multiplication by the conjugate gives a real pair with first coordinate the sum of the squares.

**Proof.** Multiply a + bi by a − bi. The mixed products cancel and the last term is positive b². The same polynomial identity over real coordinates shows directly why multiplying a complex number by any phase leaves the doubled answer unchanged.
-/

theorem surNormSquare (z : SurSlope) :
    surCMul z (surConj z) = (z.1*z.1 + z.2*z.2,0) := by
  apply Prod.ext <;> simp only [surCMul, surConj] <;> grind

/-!

**Exercise 60.3 · A distinction lost by doubling.** What happens to the semion comparison of L(5,1) and L(5,2) after passing to its state sum?

**Solution.** The normalized answers were opposite real numbers of magnitude 1/√2. Both state sums are consequently one half. Clearing the common square root denominator reduces the equality to the two integral squares below. A phase distinction meaningful in an oriented surgery theory can disappear after doubling.
-/

theorem surDoubledLens :
    surCMul (1,0) (surConj (1,0)) = (1,0) ∧
    surCMul (-1,0) (surConj (-1,0)) = (1,0) := by
  decide

/-!

**Exercise 60.4 · Same fusion rule, different state sums.** Compare the untwisted graded category for the group of order two with the fusion category underlying the semion theory on L(2,1).

**Solution.** In the untwisted count both group elements are permitted, giving two divided by two, hence one. In the semion calculation the raw surgery sum is zero, so its doubled value vanishes. Although the simple multiplication rules agree, the associator of the semion theory cannot be the trivial group associator, as already indicated by its braiding in Chapter 50. The difference of state sums detects data hidden by the fusion ring.
-/

theorem surTwoAssociators :
    surCyclicCount 2 2 = 2 ∧
    surCMul (surSemionSum 2) (surConj (surSemionSum 2)) =
    (0,0) := by
  decide

/-!
We have repeatedly compressed a collection of vector spaces and maps into a number, by taking dimensions, traces, or sums over labels. The last example records a cost of this procedure. Keeping more structure at the stage of a diagram can reveal distinctions that a final scalar forgets. The next part of the book takes up that question for knot polynomials, with chain complexes and homology as the additional structure.
-/

/-!
# 61. Keep the states before adding them

Return to the oriented diagram of Chapter 7. Its bracket is a sum over choices of smoothing. A term of the sum remembers how many circles appeared. The sum forgets which circles on neighboring states were merged or split. Khovanov’s construction keeps this information in maps between free abelian groups.

**Figure 61 · A face of the cube.** Starting at 00, change the first bit or the second bit. Both routes end at 11. Exactly one of the four directed edges carries a minus sign.

## A cube with directions

Order the crossings from one through N. At each crossing call the A smoothing zero and the inverse A smoothing one. Thus at a positive downward braid crossing the vertical smoothing is zero, and at its mirror it is one. Rotate the local pictures with the crossing. A state s is a word of N bits. Write r for the number of ones and k for the number of circles after all smoothings. Direct each edge by changing a single zero to one. Give the vertex the free abelian group on all ways of labeling its k circles by the two symbols 1 and X.

Order the circles temporarily to write that group as the tensor power of a rank two group V. A different order permutes factors by the ordinary flip. We impose no signs from the degrees of the circle labels in this permutation. The signs we will need arise from the ordering of the crossings.

In the plane the two smoothings in one disk reconnect four endpoints. Outside that disk the resolved circles give a noncrossing matching on those endpoints and possibly extra disjoint circles. Indeed the complement on the sphere is itself a disk. Of the two possible noncrossing matchings, one closes the inside strands separately and the other joins them. Thus a directed edge either merges two circles into one or splits one into two. It cannot preserve the number of circles.
-/

def khRank (k : Nat) := 2^k

/-!

**Lemma 61.1 · Splitting doubles the group rank.** When an edge is a split, the next free group has twice the rank of the previous one.

**Proof.** There is one additional circle and its two labels can be chosen independently of the remaining labels. This is a dimension statement. It gives no prescription for the image of either label under the edge map.
-/

theorem khDouble (k : Nat) : khRank (k+1) = 2*khRank k := by
  unfold khRank
  rw [Nat.pow_succ, Nat.mul_comm]

/-!
## A first square

For the positive Hopf diagram of Chapter 12 the all-zero smoothing gives two circles. Both one-step states have one circle. The final state has two circles because the second paired resolution adds an internal loop. Thus before any shift there are groups of ranks four, four and four in successive positions. It would be a mistake to assign a single copy of the rank two group to the middle position merely because the two pictures are isotopic.

**Exercise 61.2 · Keep the copies distinct.** Compute the total number of enhanced states for the Hopf square. Find the incorrect alternating rank obtained by identifying its two middle vertices.

**Solution.** The total is twelve. Keeping both middle copies gives alternating rank four. Identifying the pair would leave just two generators in the middle and give six. A polynomial coefficient arising twice must contribute twice to the chain group.
-/

theorem khSquareCount :
    khRank 2+2*khRank 1+khRank 2 = 12 ∧
    4-2*khRank 1+4 = 4 ∧ 4-khRank 1+4 = 6 := by
  decide

/-!
## A parity conserved by edges

The sum k+r changes by zero or two along a directed edge. Every state is reached from the all-zero state by some sequence of such edges. The parity of this sum is therefore fixed. It will explain why all generators have a common parity in the normalized quantum grading.

**Proposition 61.3 · Edge parity.** If consecutive circle counts differ by one and the second state has one more selected crossing, the two sums have equal remainder modulo two.

**Proof.** For a merge the decrease of k exactly pays for the increase of r. For a split both terms increase by one.
-/

theorem khParity (k l r : Nat) (h : k+1=l ∨ l+1=k) :
    (k+r)%2 = (l+(r+1))%2 := by
  omega

/-!

**Exercise 61.4 · The empty resolution.** In a crossingless diagram of k circles, how many vertices and enhanced states are there? Include the empty diagram. Explain which convention for the first circle appears here.

**Solution.** A word of length zero is unique. The number of labelings is two raised to k. For k zero this is one, the generator of the ground ring. For one circle the number is two. We have retained the full circle factor, as in a planar trace.
-/

theorem khVacuum :
    khRank 0 = 1 ∧ khRank 1 = 2 ∧ khRank 3 = 8 := by
  decide

/-!
# 62. The algebra of a saddle

At an edge think of the changing circles as the boundary of a saddle between two nearby time slices. The surface that goes from two circles to one should multiply labels. Reversing it requires a map in the other direction. The identity of these maps with their own time reversals is not an axiom. A pairing will specify the reverse map.

**Figure 62 · A circle splits.** The unit splits into two different labelings, each with coefficient one. Their total internal degree is one lower than the degree of the input.

## Multiplication and trace

Work over the integers. Set V equal to the quotient of the polynomial ring by X squared. The symbols 1 and X of Chapter 61 now form a basis. The multiplication m has unit 1, takes either mixed product to X and sends X times X to zero. The trace ε reads the coefficient of X. In particular it sends 1 to zero. The pairing of u and v is ε of their product. Its matrix in the stated basis has zero diagonal and both off-diagonal entries one. Its determinant is minus one, so it identifies V with its full integral dual.

In the following checks a Boolean stands for a basis label with false denoting 1 and true denoting X. An optional label distinguishes a basis term from the zero vector. Formulas on arbitrary inputs then follow by linearity.
-/

def khM (x y : Bool) : Option Bool :=
  if x && y then none else some (x || y)

/-!

**Proposition 62.1 · The order of merging.** The product of three labels is independent of which pair is multiplied first.

**Proof.** With at least two X labels both orders give zero. With just one the result is X and with none it is 1. These eight basis cases establish associativity on all elements by trilinearity.
-/

theorem khAssoc (x y z : Bool) :
    (khM x y).bind (fun w => khM w z) =
    (khM y z).bind (fun w => khM x w) := by
  cases x <;> cases y <;> cases z <;> rfl

/-!
## Derive the reverse saddle

Use the product pairing on two factors. The adjoint Δ of m is characterized by pairing Δw against u tensor v and obtaining ε of uvw. The basis dual to 1,X is X,1. Thus the coefficient of a label pair in Δw is obtained by multiplying their dual labels with w and applying ε. Direct substitution gives

Δ1 = 1 ⊗ X + X ⊗ 1,     ΔX = X ⊗ X.

For instance the coefficient of X tensor X in Δ1 is ε of 1, which vanishes. The coefficient in ΔX is ε of X, which is one. The two mixed terms of Δ1 must both occur. Omitting one breaks the pairing identity on a mixed input.
-/

def khD (w u v : Bool) : Nat :=
  if w then if u && v then 1 else 0
  else if u == v then 0 else 1

def khPair (x y : Bool) : Nat := if x == y then 0 else 1

/-!

**Lemma 62.2 · The adjunction test.** The coefficient in Δw with output labels dual to u and v equals the pairing of w with the product uv.

**Proof.** If u and v both equal X their product vanishes and neither expansion contains 1 tensor 1. For mixed inputs the coefficient is one exactly for w equal to 1. For two units it is one exactly for w equal to X.
-/

theorem khAdjoint (w u v : Bool) :
    khD w (!u) (!v) = (match khM u v with
      | none => 0
      | some z => khPair w z) := by
  cases w <;> cases u <;> cases v <;> rfl

/-!

**Exercise 62.3 · The counit.** Split a circle and apply the trace to the first output. What remains on the second output?

**Solution.** The trace keeps precisely the terms with first label X. On input 1 only X tensor 1 survives. On input X we retain X tensor X. After removing the traced factor the answer is the original input. Symmetry gives the same result for the second output.
-/

theorem khCounit (w v : Bool) :
    khD w true v = if w = v then 1 else 0 := by
  cases w <;> cases v <;> rfl

/-!
-/

def khHandle (p : Int × Int) : Int × Int := (0,2*p.1)

/-!

**Exercise 62.4 · The handle operator.** Compute the composite of a split and a merge on a general input a+bX. Apply the composite twice. What is the value of a torus obtained by creating a unit, adding the handle and applying the trace?

**Solution.** The two mixed terms merge to give 2X and the double X term vanishes. Thus the endomorphism sends a+bX to 2aX. A second application kills this result. Closing a single handle on the unit gives two, while closing a sphere without the handle gives zero.
-/

theorem khHandleSquare (p : Int × Int) :
    khHandle (khHandle p) = (0,0) ∧
    (khHandle (1,0)).2 = 2 := by
  simp [khHandle]
/-!
# 63. Why two saddles commute

Take a face of the cube and suppress the circles untouched by its two changes. There are two paths from its bottom vertex to its top. Before introducing signs, we want their maps to agree. One case is immediate when the two saddles use disjoint components. Each acts on its own tensor factors. The interesting case occurs when the surface traced by the two operations is connected.

## Sort the surfaces by their ends

Both saddles are attached along arcs in disjoint crossing disks. Attaching one at an earlier height than the other or reversing these heights gives the same surface with the same boundary identification. To check algebraic equality directly, observe that two connected saddles have total Euler characteristic minus two. Every connected component used here has an input and an output. A connected orientable surface with these data has either four boundary circles and genus zero or two boundary circles and genus one. Equivalently list the possibilities for two successive changes of circle count.

Three inputs and one output give associativity, with permutations removed by commutativity. One input and three outputs give coassociativity by adjunction. One input and one output give the handle map of Chapter 62 in either order. With two inputs and two outputs, one route might first merge and then split while the other first splits an input and merges part of it with the other input. We need a compatibility law.
-/

abbrev KhElt := Int × Int

def khTimes (a b : KhElt) : KhElt :=
  (a.1*b.1,a.1*b.2+a.2*b.1)

def khByX (a : KhElt) : KhElt := (0,a.1)

/-!

**Lemma 63.1 · Move a dot.** Multiplying by X on either input before a merge gives the same output as multiplying by X afterwards.

**Proof.** On input a+bX and c+dX, all three expressions have zero constant term and coefficient ac at X. This small identity is also the algebra behind the marked circle in reduced homology.
-/

theorem khMove (a b : KhElt) :
    khTimes (khByX a) b = khByX (khTimes a b) ∧
    khTimes a (khByX b) = khByX (khTimes a b) := by
  simp [khByX, khTimes]

/-!
## The Frobenius law

Splitting an element u amounts to multiplying Δ1 by u in either tensor factor. For the unit this is immediate. For X, either multiplication leaves exactly X tensor X. Consequently Δ of uv can be obtained by multiplying Δv by u in its first factor or by multiplying Δu by v in its second. These are precisely the three connected pairings of pants with two incoming and two outgoing boundary circles. In particular the two routes on the difficult square agree as maps, before signs.

Write the coordinates of a split element in the order 11, 1X, X1, XX. Splitting a+bX gives (0,a,a,b). For clarity the next computation applies X to each tensor factor separately.
-/

abbrev KhFour := Int × Int × Int × Int

def khSplit (a : KhElt) : KhFour := (0,a.1,a.1,a.2)
def khDotL (p : KhFour) : KhFour := (0,0,p.1,p.2.1)
def khDotR (p : KhFour) : KhFour := (0,p.1,0,p.2.2.1)

/-!

**Proposition 63.2 · A compatible split.** Applying X to the input of Δ agrees with applying X to either one of the outputs.

**Proof.** Each expression has only the last coordinate possibly nonzero. In all three cases it equals the constant coefficient of the input. Linearity gives the corresponding law for any multiplier by expanding it in the basis 1,X.
-/

theorem khSplitX (a : KhElt) :
    khDotL (khSplit a) = khSplit (khByX a) ∧
    khDotR (khSplit a) = khSplit (khByX a) := by
  exact ⟨rfl,rfl⟩

/-!

**Exercise 63.3 · Three outputs.** Starting with a unit, compute both iterated splits. Which labelings of three circles occur? Repeat on X.

**Solution.** Splitting the first member of 1X gives 1XX and X1X. Splitting the first member of X1 gives XX1. Starting on the second factor produces the same three terms. The input X yields only XXX in either order. In the coefficient calculation the two summands correspond to the two possible intermediate labels.
-/

theorem khCoassoc (w a b c : Bool) :
    khD w false c * khD false a b +
    khD w true c * khD true a b =
    khD w a false * khD false b c +
    khD w a true * khD true b c := by
  cases w <;> cases a <;> cases b <;> cases c <;> rfl

/-!

**Exercise 63.4 · A disconnected test.** Two independent splits act on two X inputs. Compare the coefficient of an output with four X labels in the two orders. Generalize to arbitrary chosen input and output labels.

**Solution.** The coefficient is one in both orders for the given inputs. For specified general labels there is one coefficient from each split. Reversing their order exchanges two scalar factors. The external ordering of output circles must be kept fixed for this comparison.
-/

theorem khDisjoint (a b i j k l : Bool) :
    khD a i j * khD b k l = khD b k l * khD a i j := by
  exact Nat.mul_comm _ _

/-!
# 64. The differential and its two degrees

A cochain complex requires the two paths around a square to cancel. The previous chapter made them equal. Over the integers we need a sign on every edge, chosen so these two identical maps occur with opposite coefficients.

## An oriented cube

For the edge that changes crossing h let p be the number of ones in positions strictly before h at its source. Multiply the unsigned map by −1 to the power p. Extend by addition over all outgoing edges to obtain d. Consider a face changing positions h and k with h smaller. At the initial state let a and b be their respective prefix counts. Changing h first increases the prefix count for k by one. Changing k first leaves the prefix count for h unchanged. The products of the two edge signs therefore differ by a minus sign.

Every possible nonzero two-step composite changes two distinct bits from zero to one. For a fixed source and target at distance two there are exactly two such paths. By the commutative square calculation their signed sum is zero. This proves d squared is zero in all cube dimensions. Over the field of two elements the signs coincide and equal terms already cancel.
-/

def khSign (p : Nat) : Int := (-1)^p

/-!

**Theorem 64.1 · The square sign.** The signed coefficients with prefix counts a,b+1 in one order and b,a in the other sum to zero for all initial counts.

**Proof.** The extra unit in the exponent contributes a factor of −1. Commute the remaining scalar factors. Their sum with its negative is zero.
-/

theorem khSquareSign (a b : Nat) :
    khSign a * khSign (b+1) + khSign b * khSign a = 0 := by
  unfold khSign
  rw [Int.pow_succ, Int.mul_comm ((-1 : Int)^b) ((-1)^a)]
  simp [Int.mul_neg]
  omega

/-!
## Normalize the gradings

Let P and M count the positive and negative crossings. A state with r ones has cohomological degree i = r−M. Assign internal degree one to the label 1 and minus one to X and let l be the sum of the label degrees. Set

j = l + r + P − 2M.

Every nonzero term of a saddle lowers l by one. For multiplication this follows on 11 and on the two mixed inputs. For the split it follows on 1 and X from the two expansions. As r increases by one the changes cancel in j, while i increases by one. Thus we have a separate cochain complex in every quantum degree j. Its cohomology at i is written Kh in bidegree (i,j). In the customary term Khovanov homology the differential may still raise the first index. Here it always raises it.
-/

def khBideg (P M r l : Int) := (r-M,l+r+P-2*M)

/-!

**Lemma 64.2 · An edge has degree (1,0).** A change of one selected crossing with internal label loss one fixes the second degree and raises the first degree by one.

**Proof.** Substitute r+1 for r and l−1 for l in the two definitions. This calculation also applies to negative degrees, where natural subtraction would give wrong results.
-/

theorem khDegree (P M r l : Int) :
    khBideg P M (r+1) (l-1) =
      ((khBideg P M r l).1+1,(khBideg P M r l).2) := by
  simp only [khBideg, Prod.mk.injEq]
  omega

/-!
-/

def khSwap (a b : Bool) : Int := if a && b then -1 else 1

/-!

**Exercise 64.3 · Change the ordering.** Swap two adjacent crossings in the ordering. Find a sign on each vertex that conjugates the old differential to the new one.

**Solution.** Multiply a vertex by minus one exactly when both swapped bits are one. An edge outside the pair has unchanged prefix count and unchanged vertex sign. For an edge inside the pair the prefix changes parity exactly when the other bit is one. Precisely in this case the vertex signs differ at the two ends. This defines an invertible chain map because each multiplier squares to one. Adjacent swaps generate every reordering.
-/

theorem khSwapTest (b : Bool) :
    khSwap true b = khSign b.toNat * khSwap false b ∧
    khSwap b true = khSign b.toNat * khSwap b false := by
  cases b <;> decide

/-!

**Exercise 64.4 · Why j has one parity.** For k circles of which x carry X, compute l and deduce that j has fixed parity on all enhanced states.

**Solution.** The k−x units and x other labels give l equal to k−2x. Thus j agrees modulo two with k+r+P. Chapter 61 shows that k+r has constant parity across the cube. Changing the labels on a fixed resolution cannot alter that parity either.
-/

theorem khLabelParity (P M r k x : Int) :
    (khBideg P M r (k-2*x)).2 % 2 = (k+r+P)%2 := by
  unfold khBideg
  omega

/-!
# 65. The polynomial returns

Form the graded Euler characteristic by assigning to every free generator of bidegree (i,j) the signed monomial with coefficient −1 to the power i and exponent j in the variable v. Sum these contributions. The usual Euler argument says the same sum can be taken on the free ranks of the cohomology groups. We first compute it directly from the vertices.

## A change of variables with a sign

At a vertex with k circles the sum of the internal monomials is the k-th power of v plus its inverse in parentheses. Thus the vertex contributes this power times v raised to r+P−2M and the sign of r−M. Put v = −A⁻². The circle term becomes δ. The combined sign is the parity of 2r+P−3M, which agrees with the writhe P−M. The A exponent is −2r−2P+4M.

In the bracket expansion the same state has A exponent N−2r, where N = P+M. The writhe correction contributes minus three times P−M to this exponent. Their sum gives exactly the previous expression. The normalized nonempty link bracket counts k−1 circles in the state. We have counted k. Therefore the graded Euler characteristic after substitution equals δ times the normalized Jones polynomial of Chapter 11, with its chosen square root A⁻². For links one must specify that square root when using half powers.
-/

def khBracketExp (P M r : Int) := P+M-2*r-3*(P-M)

/-!

**Theorem 65.1 · State-by-state normalization.** After the sign substitution the monomial exponents agree and the two sign exponents have the same parity.

**Proof.** Expand the writhe correction and combine the coefficients of P and M separately. Subtract the two sign exponents. Their difference is twice r−M in parentheses, an even integer.
-/

theorem khState (P M r : Int) :
    -2*(r+P-2*M) = khBracketExp P M r ∧
    (r-M+(r+P-2*M))%2 = (P-M)%2 := by
  unfold khBracketExp
  omega

/-!
## Why the differential disappears

Fix a quantum degree. Work over the rationals or take free rank in the integral groups. The dimension of a cochain group is the sum of its kernel dimension and its outgoing rank. The kernel dimension is the sum of the incoming rank and the cohomology dimension. Each edge between consecutive cochain degrees in this last accounting contributes the rank of the total differential there twice with opposite signs. Finiteness of the cube makes cancellation legitimate. Taking the rank of each separate saddle and adding those ranks could overcount a common image.

**Lemma 65.2 · A three-term cancellation.** Suppose three successive dimensions equal the cohomology dimensions plus the incoming and outgoing ranks, with no maps outside these degrees. Then the alternating sums agree.

**Proof.** The first differential contributes in the first and second position. The second contributes in the second and third. Both pairs cancel.
-/

theorem khEuler (x y z a b : Int) :
    (x+a)-(a+y+b)+(b+z) = x-y+z := by
  omega

/-!

**Exercise 65.3 · A first circle and a second one.** Find the graded Euler polynomials for the unknot and the two-component unlink. Compare with their normalized polynomials.

**Solution.** Both diagrams have a unique vertex in degree zero. The unknot gives v plus its inverse. The unlink gives v squared plus two plus its inverse square. After substitution these are δ and δ squared. Removing one circle factor gives one and δ respectively. The two degree zero mixed labelings of the unlink account for the coefficient two.
-/

theorem khTwoCircles (x y : Int) :
    (x+y)*(x+y) = x*x+2*(x*y)+y*y := by
  simp only [Int.add_mul,Int.mul_add,Int.mul_comm y x]
  omega

/-!

**Exercise 65.4 · A polynomial cannot see the distinction.** Compare the two-term complexes of free rank one groups in adjacent degrees with maps multiplication by one and by two. Keep the same quantum degree. Show that the Euler characteristics agree while the cokernels differ.

**Solution.** Each Euler characteristic is zero. Multiplication by one is surjective. Multiplication by two misses one and has image exactly the even integers, giving a cyclic cokernel of order two. A unit multiple of a generator is enough to contract a pair over the integers. A nonzero coefficient alone does not suffice.
-/

theorem khMiss :
    (∀ z : Int, ∃ y, 1*y = z) ∧
    ¬ ∃ y : Int, 2*y = 1 := by
  constructor
  · intro z
    exact ⟨z,by simp⟩
  · omega
/-!
# 66. What contracts at a curl?

A diagram move can change the size of the cube. Even an isolated curl doubles the number of vertices. We will find the excess generators and contract them in pairs. This illustrates why chain homotopy equivalence is the correct invariance statement.

## A positive curl

Place the new crossing last in the order. For each resolution of the old diagram keep the circle through the curl as the first factor and the extra small circle as the second. Other factors are spectators. The positive curl gives the map m from V tensor V to V. The summand consisting of a tensor 1 maps isomorphically onto V. The kernel is the image of

a ↦ a ⊗ X − aX ⊗ 1.

Indeed write an arbitrary input as b tensor 1 plus a tensor X. Its product is b+aX. Subtracting the section of this product leaves precisely the displayed element. The map from a is injective by the coefficient of the second label X. The degree of the surviving generator is the old internal degree minus one. The positive crossing adds one to P and its zero resolution leaves r unchanged. Both normalized degrees of the kernel therefore equal the old ones.
-/

def khPlusKer (a : KhElt) : KhFour := (0,a.1,-a.1,a.2)
def khMerge (p : KhFour) : KhElt := (p.1,p.2.1+p.2.2.1)

/-!

**Proposition 66.1 · Coordinates of the surviving pair.** The proposed positive-curl map lands in the kernel. Conversely any vector killed by the merge has this form with the two coordinates read from the terms ending in X.

**Proof.** The coefficient of 11 must vanish and those of 1X and X1 must be opposite. The coefficient of XX is free. These conditions leave exactly the two stated parameters.
-/

theorem khCurlKernel (a : KhElt) (p : KhFour) :
    khMerge (khPlusKer a) = (0,0) ∧
    (khMerge p = (0,0) →
      khPlusKer (p.2.1,p.2.2.2) = p) := by
  rcases p with ⟨u,v,w,z⟩
  simp only [khMerge,khPlusKer,Prod.mk.injEq,true_and,and_true]
  omega

/-!
## The negative curl

For the negative curl the map runs from V to V tensor V and is Δ. Projection onto the coefficient of the last label X is a left inverse. The quotient can be written by the map sending b tensor 1 plus a tensor X to b−aX. Its kernel consists of the pairs with b=aX, exactly the image of Δ. Representatives b tensor 1 have internal degree raised by one. The new crossing is now resolved as one in the surviving group, raising r and M together. The change in j is 1+1−2, so both normalized degrees remain fixed.
-/

def khCurlOut (p : KhFour) : KhElt := (p.1,p.2.2.1-p.2.1)

/-!

**Lemma 66.2 · A split quotient.** The negative-curl quotient kills Δ and is the identity on the copy represented by tensoring with the unit.

**Proof.** In Δ the two mixed coefficients coincide and the coefficient of 11 vanishes. The representative of a+bX has first coefficient a and third coefficient b with the other two zero.
-/

theorem khCurlQuot (a : KhElt) :
    khCurlOut (khSplit a) = (0,0) ∧
    khCurlOut (a.1,0,a.2,0) = a := by
  simp [khCurlOut,khSplit]

/-!
## Compatibility with the other crossings

The direct decompositions just used involve identity maps on outside factors, fixed labels on the small circle and multiplication by X on the continuing circle. Moving that multiplication across a merge or split is justified by Chapter 63. Thus the decompositions are preserved by the old differential. Because the curl is last, its edge sign is the parity sign of the old state height. On the isomorphic pair use the inverse map with the same sign in the reverse direction as a contracting homotopy. It cancels the vertical isomorphism. Its two composites with an old edge cancel each other since that edge changes the height by one. Consequently this is a contraction of the entire discarded subcomplex.

**Exercise 66.3 · Check both shifts.** Verify the two changes in normalized bidegree for an arbitrary old height, internal degree and pair of crossing counts.

**Solution.** The positive survivor is in the zero resolution with internal shift minus one. The negative survivor is in the one resolution with internal shift plus one. Substitute these changes into Chapter 64.
-/

theorem khBothCurls (P M r l : Int) :
    khBideg (P+1) M r (l-1) = khBideg P M r l ∧
    khBideg P (M+1) (r+1) (l+1) = khBideg P M r l := by
  simp only [khBideg,Prod.mk.injEq,true_and]
  omega

/-!

**Exercise 66.4 · A warning about cancellation.** In a two-term complex with differential given by the matrix with rows (1,b) and (c,d), eliminate the first generator pair by integral row and column operations. What differential is left?

**Solution.** Subtract c times the first row from the second, then subtract b times the first column from the second. Both operations have integral inverses. The remaining differential is d−cb. Merely deleting the pivot row and column would leave d and could change the cohomology.
-/

theorem khPivot (b c d x y : Int) :
    c*x+d*y-c*(x+b*y) = (d-c*b)*y := by
  rw [Int.mul_add, Int.sub_mul, Int.mul_assoc c b y]
  omega

/-!
The full Reidemeister invariance theorem is due to Khovanov. For the second and third moves we use that theorem, with Bar-Natan’s local treatment as a reference for the chain equivalences. The proof compares complexes after splitting and contracting isomorphic summands. A matching bracket or a check of the first move alone would leave this step open.
-/

/-!
# 67. Integral cohomology of the Hopf link

Use the two positive crossings of Chapter 12 in top-to-bottom order. In the square of Chapter 61 put the middle groups in order 10,01. The incoming differential has both components m. The edge from 10 to 11 has a single earlier one and therefore has a minus sign. The other outgoing edge has a plus sign. With the two final circles in a fixed order the second map is

**Figure 67 · The positive Hopf complex.** The middle group contains two copies of the one-circle module. Equal multiplication maps feed them, and the two splittings leave with opposite signs.

(u,v) ↦ Δ(v−u).

## The middle group vanishes

The first map has image the entire diagonal, since m is onto. The second has kernel exactly that diagonal, since Δ is injective. Their composite vanishes and the middle cohomology is zero over the integers. Comparing just the ranks of the two maps would not rule out a subgroup of finite index. Here every diagonal element has a specified integral preimage.

**Theorem 67.1 · Diagonal kernel.** The split of the coordinate difference is zero exactly when the two inputs agree.

**Proof.** Read the second and fourth coordinates of the split. They are the coordinates of v−u. Vanishing of both is equivalent to equality of the two inputs.
-/

theorem khDiagonal (u v : KhElt) :
    khSplit (v.1-u.1,v.2-u.2) = (0,0,0,0) ↔ u = v := by
  rcases u with ⟨x,y⟩
  rcases v with ⟨a,b⟩
  simp only [khSplit,Prod.mk.injEq,true_and]
  omega

/-!
## The two ends

In degree zero the kernel of m has generators XX and 1X−X1. Their internal degrees are −2 and zero. The shift is two. Thus the two classes have j equal to zero and two. At the top take the quotient by ΔV. The term XX vanishes and the two mixed terms are opposite. Independent representatives are 11 and X1, of internal degrees two and zero. The shift is four. The surviving groups in cohomological degree two are therefore at j equal to six and four.

**Exercise 67.2 · No hidden torsion.** Show directly that the last quotient is free by subtracting the split of a chosen input from an arbitrary four-coordinate vector.

**Solution.** For a vector (a,b,c,d) subtract Δ of b+dX. This leaves (a,0,c−b,0). Such a representative is unique because a split with second and fourth coordinates zero vanishes. The final quotient is freely generated by the first and third coordinate axes.
-/

theorem khHopfRemainder (a b c d : Int) :
    let s := khSplit (b,d)
    (a-s.1,b-s.2.1,c-s.2.2.1,d-s.2.2.2) =
      (a,0,c-b,0) := by
  simp [khSplit]

/-!

**Lemma 67.3 · Locate the generators.** The four representatives at the ends have bidegrees (0,0), (0,2), (2,4) and (2,6).

**Proof.** Substitute the internal degrees and the two state heights into the normalization with two positive and no negative crossings. The earlier mixed difference is homogeneous because both terms have the same label sum.
-/

theorem khHopfDegrees :
    khBideg 2 0 0 (-2) = (0,0) ∧
    khBideg 2 0 0 0 = (0,2) ∧
    khBideg 2 0 2 0 = (2,4) ∧
    khBideg 2 0 2 2 = (2,6) := by
  decide

/-!
## Compare with a polynomial

All four generators have even cohomological degree. Their Euler polynomial is 1+v²+v⁴+v⁶. Factor it as (1+v²)(1+v⁴). Removing the circle v plus its inverse gives v+v⁵. At v = −A⁻² we obtain the two negative terms of the positive Hopf polynomial. This sign is easy to miss if one treats a half power of t as a purely formal square root unrelated to the bracket convention.

**Exercise 67.4 · Reverse just one component.** Both crossing signs change. The underlying smoothing cube stays fixed. Find the uniform shift of the two gradings and the effect on the Euler polynomial.

**Solution.** P changes from two to zero and M from zero to two. Thus i decreases by two and j decreases by six on every generator. The differential is unchanged and the Euler sign is preserved. The polynomial is multiplied by v to the power minus six, which becomes A to the power twelve. This agrees with a change of writhe from two to minus two.
-/

theorem khReverseHopf (r l : Int) :
    khBideg 0 2 r l =
      ((khBideg 2 0 r l).1-2,(khBideg 2 0 r l).2-6) := by
  simp only [khBideg,Prod.mk.injEq]
  omega
/-!
# 68. The trefoil complex through height two

Take the positive three-crossing closure of Chapter 13. The numbers of circles at successive heights are two, one, two and three, constant on each height. For a nonempty selection of paired smoothings each interval between consecutive selected crossings in cyclic order contributes one circle. The interval wrapping through the outside closure counts just like the others. There are respectively one, three, three and one vertices. Thus the cochain ranks are four, six, twelve and eight. The shifts of the quantum degree are three, four, five and six.

## A cyclic order for the columns

Denote the crossings by A,B,C in order. At height one denote the three input elements of V by a,b,c. In the height two group put the states in cyclic order AB, BC, CA. For the third state reverse the sign of its whole basis compared with the ordinary AC state. The differential now has the convenient form

(a,b,c) ↦ (Δ(b−a), Δ(c−b), Δ(a−c)).

Indeed the first two rows have the signs of the Hopf calculation. The AC row would have Δ(c−a) and has been negated. The three outgoing signs from the new height two groups are all positive, since the ordinary edges from AB, BC and AC have signs plus, plus and minus.

The height zero map is m into each of the three identical copies. Its kernel is generated by XX and 1X−X1 as before. The new quantum degrees are one and three. The next kernel consists of triples with equal entries by injectivity of Δ. Every such triple is hit. This completes degrees zero and one over the integers.
-/

def khCycle (a b c : Int) := (b-a,c-b,a-c)

/-!

**Lemma 68.1 · A primitive image.** The image of the cyclic difference map on integer triples consists of all triples of sum zero.

**Proof.** The three differences telescope. Conversely, for a triple x,y,z of sum zero take a zero, b equal to x and c equal to x+y. The third difference is then z. This gives an integral lift with no denominator.
-/

theorem khCyclicImage (x y z : Int) :
    (∃ a b c, khCycle a b c = (x,y,z)) ↔ x+y+z = 0 := by
  constructor
  · rintro ⟨a,b,c,h⟩
    simp only [khCycle,Prod.mk.injEq] at h
    omega
  · intro h
    refine ⟨0,x,x+y,?_⟩
    simp only [khCycle,Prod.mk.injEq]
    omega

/-!
## The three gaps

At the final state label the output circles by the gaps AB, BC, CA. At the height two state indexed by a gap i, that gap already gives a circle. The other circle will be split into the two remaining gaps by the last saddle. Put the retained label first. The image of XX is then XXX in each column. Thus at quantum degree three the map from height two sums three coefficients. The preceding map on the X inputs gives all triples of sum zero by Lemma 68.1. The map onto XXX is surjective, so this portion leaves no additional cohomology at heights two and three.

At quantum degree five write pᵢ for the coefficient of 1X and qᵢ for that of X1 in column i. The target basis consists of three words with a single 1. The term with coefficient pᵢ goes to the word with 1 at i. The term with coefficient qᵢ goes to the sum of the other two words. Thus the coefficient of the first output is p₁+q₂+q₃, with cyclic formulas for the others. Since the p terms alone cover all outputs, there is no cokernel here.
-/

def khMix (a b c x y z : Int) := (a+y+z,b+z+x,c+x+y)

/-!

**Proposition 68.2 · The remaining free class.** In the mixed kernel, the sum of the three q coordinates vanishes exactly when the p and q triples agree. With that sum zero these vectors are precisely the image of the previous differential.

**Proof.** If the sum is s, the three kernel equations say pᵢ = qᵢ−s. Equality holds precisely for s zero. The split of a unit is the sum of both mixed words. Consequently the previous differential has p and q equal to the same cyclic difference triple. Apply Lemma 68.1 to obtain every such integral triple of sum zero.
-/

theorem khMixTest (a b c x y z : Int)
    (h : khMix a b c x y z = (0,0,0)) :
    x+y+z = 0 ↔ a = x ∧ b = y ∧ c = z := by
  simp only [khMix,Prod.mk.injEq] at h
  omega

/-!

**Exercise 68.3 · A representative of a generator.** Find a mixed kernel vector with q sum equal to one. Use it to see that the cohomology in bidegree (2,5) is infinite cyclic.

**Solution.** Use q equal to (1,0,0). The required p is (0,−1,−1). The sum map from the kernel to the integers is therefore surjective, and its kernel is exactly the incoming image by the preceding argument. This also gives a representative for every multiple.
-/

theorem khMixedGenerator (n : Int) :
    khMix 0 (-n) (-n) n 0 0 = (0,0,0) ∧ n+0+0 = n := by
  simp only [khMix,Prod.mk.injEq]
  omega

/-!

**Exercise 68.4 · A rank check before the last block.** Compute the alternating sum of the four cochain ranks. Given the free classes found so far, what alternating rank must the unexamined portion contribute?

**Solution.** The sum is 4−6+12−8, equal to two. The two degree zero and one degree two classes already contribute three. The remaining contribution must be minus one. This does not say how many torsion classes remain.
-/

theorem khTrefoilRank :
    (4-6+12-8 : Int) = 2 ∧ (2+1-1 : Int) = 2 := by
  decide

/-!
# 69. The trefoil has an integral obstruction

The only unexamined terms have quantum degrees seven and nine. At degree seven the height two basis consists of one 11 per column. The output basis consists of three words, each with one X. Splitting the second unit produces a sum of two words, and the retained circle cannot carry X. The matrix therefore has zero diagonal and ones elsewhere.

**Figure 69 · Where a prime enters.** A nonunit diagonal entry can vanish after a field change. The resulting kernel and cokernel affect adjacent cohomological degrees.

## Solve the integral equations

On a triple a,b,c this matrix gives (b+c,c+a,a+b). Summing the outputs gives twice the sum of the inputs. Every output has even coordinate sum. Conversely take a triple x,y,z of sum twice s and use the inputs s−x,s−y,s−z. The formula recovers x,y,z. The kernel is zero, since three pair sums zero force twice every input to be zero. We have therefore computed both the integral kernel and the image. The cokernel is the two-element group by parity of the sum.
-/

def khLast (a b c : Int) := (b+c,c+a,a+b)

/-!

**Theorem 69.1 · Image of the final matrix.** An integral triple occurs as the image of the degree seven map exactly when its coordinate sum is even.

**Proof.** Add the three output equations in the forward direction. In the reverse direction take the half sum as a given witness of evenness and subtract each coordinate from that witness. No division in a general coefficient ring is used.
-/

theorem khEvenImage (x y z : Int) :
    (∃ a b c, khLast a b c = (x,y,z)) ↔
    ∃ s : Int, x+y+z = 2*s := by
  constructor
  · rintro ⟨a,b,c,h⟩
    simp only [khLast,Prod.mk.injEq] at h
    exact ⟨a+b+c,by omega⟩
  · rintro ⟨s,h⟩
    refine ⟨s-x,s-y,s-z,?_⟩
    simp only [khLast,Prod.mk.injEq]
    omega

/-!

**Exercise 69.2 · Change the ground field.** Compare the integral kernel with the kernel modulo two. Explain why reducing a list of integral cohomology generators modulo two can miss a class.

**Solution.** The equations over the integers force a=b=c=0. Modulo two they say only that all inputs agree. The constant triple one therefore survives at height two modulo two, and no term in height one has quantum degree seven. Integral cohomology in that bidegree is zero. This new class reflects the torsion one degree higher.
-/

theorem khLastKernel (a b c : Int) :
    (khLast a b c = (0,0,0) → a=0 ∧ b=0 ∧ c=0) ∧
    (1+1 : Int)%2 = 0 := by
  simp only [khLast,Prod.mk.injEq]
  omega

/-!
## Read the result

The degree nine word 111 in the last group has no possible predecessor, because two labels at height two have internal degree at most two. Thus the free part of the integral answer has one generator in each of (0,1), (0,3), (2,5) and (3,9). There is in addition one copy of the integers modulo two in (3,7). All other groups vanish. In particular the Euler series of the free part is

v + v³ + v⁵ − v⁹.

Divide by the circle factor. The quotient is v²+v⁶−v⁸. Substituting t = v² gives exactly t+t³−t⁴, the polynomial of the positive trefoil in Chapter 13. This recovers the sign of the final term independently of the braid multiplication.

**Proposition 69.3 · Check the quotient without inversion.** Multiply the normalized Jones expression by the circle factor and clear one negative power by multiplying by v. The result agrees with the shifted Euler expression at every integer v.

**Proof.** Multiply v²+v⁶−v⁸ by 1+v². The two degree eight terms cancel, leaving degrees two, four, six and ten with the last sign negative. This is the displayed Euler series multiplied by v.
-/

theorem khPolynomial (v : Int) :
    (1+v^2)*(v^2+v^6-v^8) = v^2+v^4+v^6-v^10 := by
  rw [Int.add_mul,Int.one_mul,Int.mul_sub,Int.mul_add]
  rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
  simp only [show 2+2=4 by rfl,show 2+6=8 by rfl,
    show 2+8=10 by rfl]
  omega

/-!

**Exercise 69.4 · See the element of order two.** Choose the first coordinate vector of the target in degree seven. Give an explicit preimage for its double and prove the original vector has none.

**Solution.** The vector (−1,1,1) maps to (2,0,0). A preimage of (1,0,0) would force the coordinate sum one to be even. This example supplies an integral certificate of the precise order of the class.
-/

theorem khTorsion :
    khLast (-1) 1 1 = (2,0,0) ∧
    ¬ ∃ a b c, khLast a b c = (1,0,0) := by
  constructor
  · decide
  · rw [khEvenImage]
    omega
/-!
# 70. Mark a point and remove one circle factor

Choose a point of the diagram away from crossings. Every complete smoothing now has a distinguished circle. We will compare two ways of reducing the complex and see why the reduced Euler characteristic has the Jones normalization without dividing by a Laurent polynomial.

## A subcomplex and a quotient

Use the subgroup generated by enhanced states whose marked circle carries X. An edge missing this circle leaves its label alone. A merge involving it either passes the X on or gives zero. A split sends X to XX, so whichever output contains the mark still carries X. Thus this subgroup is a subcomplex. Raise its j degree by one to compensate for the fixed degree minus one. This is our reduced complex.

There is also a quotient by that subgroup before shifting. Its basis can be represented by states with marked label 1. Lower the j degree of this quotient by one. Multiplying the marked label by X gives an isomorphism of the shifted quotient onto the shifted subcomplex. In the unshifted groups this operation lowers internal degree by two. The shifts exactly compensate. The identities in Chapter 63 show that multiplication follows the marked arc through a saddle. Edges elsewhere commute with it on separate factors.
-/

def khMarked (a : KhElt) := a.1

/-!

**Proposition 70.1 · A marked isomorphism.** At one vertex the coefficient of the unit determines the image under multiplication by X, and that operation hits every multiple of X. Its kernel is the marked subgroup.

**Proof.** Multiplying a+bX by X gives aX. Thus two inputs have the same image exactly when their unit coefficients agree. The input a times the unit maps to aX.
-/

theorem khMarkedIso (a b : KhElt) (n : Int) :
    (khByX a = khByX b ↔ khMarked a = khMarked b) ∧
    khByX (n,0) = (0,n) := by
  simp [khByX,khMarked]

/-!
## A long exact sequence can intervene

The original complex is an extension of a shifted reduced copy by another shifted reduced copy. In a state with k circles we now vary k−1 labels, the distinguished label contributing net degree zero. Euler characteristics therefore remove exactly one circle factor. At the level of cohomology the short exact sequence of complexes produces a connecting map. Nothing in the vertex count forces this map to vanish.

A local example explains the trouble. Choose a lift of a quotient generator by labeling the marked circle with 1. Suppose it splits and the first output is marked. The image is 1X+X1. In the quotient only 1X survives. Lifting this after splitting misses the X1 term in the subcomplex. The evident section on generators fails to be a chain map. This example alone does not preclude a more elaborate splitting in a particular complex.

**Exercise 70.2 · Locate the connecting term.** In the preceding split compute the coefficient of X1 before and after the proposed projection and lift. Why would equality be required for a chain section?

**Solution.** The actual split has coefficient one. Projection kills X1 and lifting the remaining term leaves coefficient zero. A chain section must commute with the total differential. For the components of that equation along this edge, the two specified composites already disagree.
-/

theorem khLiftFails : khD false true false = 1 ∧
    khD false true false ≠ 0 := by
  decide

/-!

**Lemma 70.3 · Normalized shifts agree.** If the sum of the unmarked label degrees is l, the reduced subcomplex and the shifted quotient give the same quantum degree on the corresponding two generators.

**Proof.** In the subcomplex the extra label subtracts one and the normalization adds it back. In the quotient these two operations are reversed. The homological degree is the same from the outset.
-/

theorem khReducedDegrees (P M r l : Int) :
    (khBideg P M r (l-1)).2 + 1 =
    (khBideg P M r (l+1)).2 - 1 := by
  unfold khBideg
  omega

/-!

**Exercise 70.4 · A marked Hopf calculation.** Mark a closing arc of the positive two-crossing Hopf diagram. Compute the reduced groups using the marked subcomplex and compare their Euler polynomial with Chapter 67.

**Solution.** At height zero the marked factor X times the unmarked 1 maps to the diagonal of the two middle X groups. The input with both labels X maps to zero. At height one the difference maps onto the final XX term. Thus only the initial XX and a final X1 survive, with marked factor listed first. The normalized bidegrees are (0,1) and (2,5). The result v+v⁵ agrees with the quotient in Chapter 67. In particular reduction in this example has a direct integral interpretation.
-/

theorem khMarkedHopf :
    khM true false = some true ∧ khM true true = none ∧
    (khBideg 2 0 0 (-2)).2+1 = 1 ∧
    (khBideg 2 0 2 0).2+1 = 5 := by
  decide

/-!
This construction starts from a marked diagram. The reduced theory of a based link uses equivalences respecting the basepoint. In a multi-component link one must record which component is marked before asking whether different choices agree. In the next chapter we return to the unreduced theory and change the multiplication itself.
-/

/-!
# 71. Lee's deformation of the circle algebra

Change just one product in the Khovanov circle algebra. Keep the vectors 1 and X but replace X² = 0 by X² = 1. The algebra becomes easier to decompose. The quantum grading becomes a filtration with consequences for smooth surfaces in the four-ball.

We work with the unreduced complex over the rational numbers in these four chapters. Keep the cube signs and shifts and let r count the 1-resolutions. A tensor of basis labels has homological grading i = r − n₋ and quantum degree

j = sum of the label degrees + r + n₊ − 2n₋,

where 1 has degree one and X has degree minus one.

## Recovering the split map

Use the rational algebra B with basis 1,X and relation X² = 1. Its unit is 1. Keep the counit ε(1) = 0 and ε(X) = 1. The matrix of the pairing ε(uv) in this basis has zeros on the diagonal and ones off the diagonal. The basis dual to 1,X is therefore X,1. Adjointness of comultiplication to multiplication prescribes

Δ(1) = 1 ⊗ X + X ⊗ 1,     Δ(X) = X ⊗ X + 1 ⊗ 1.

Indeed the first tensor is the coevaluation of the perfect pairing. Multiplying it by X in the first factor gives the second tensor. Multiplying in the second factor gives exactly the same result. This balanced action proves the bimodule identity for Δ by linearity. Coassociativity follows by taking adjoints of associativity using the tensor product pairings. Similarly the counit identity is adjoint to the unit identity.

In the cube use this multiplication at merges and this Δ at splits. The Frobenius identities make each unsigned square commute, including the square in which the order of a merge and a split is exchanged. The original cube signs then give a differential D with D² = 0. This is Lee's deformation. We check its structure constants in integral coordinates.
-/

abbrev LeeElement := Int × Int

def leeMul (u v : LeeElement) : LeeElement :=
  (u.1*v.1 + u.2*v.2, u.1*v.2 + u.2*v.1)

/-!

**Lemma 71.1 · A changed multiplication.** The pair product representing multiplication in B is associative.

**Proof.** The constant coefficient of a triple product is the sum of the term choosing three constants and the three terms choosing X from exactly two inputs. The X coefficient collects an odd number of choices of X. Both parenthesizations give these same two sums.
-/

theorem leeAssociative (u v w : LeeElement) :
    leeMul (leeMul u v) w = leeMul u (leeMul v w) := by
  apply Prod.ext <;> simp only [leeMul] <;> grind

/-!
## Two preferred lines

Put a = 1 + X and b = 1 − X. Then 1 = (a+b)/2 and X = (a−b)/2. Our b is the negative of the generator called b in one common presentation of the Lee complex. The sign is visible in the split map. The coefficient field matters here, since in characteristic two the two vectors would coincide.

**Proposition 71.2 · Orthogonal colors.** The products aa and bb are twice a and twice b, respectively, while ab is zero.

**Proof.** In the squares the constant contributions 1 and X² add, and the two mixed terms give twice the chosen sign of X. In the mixed product the constants subtract and the X terms cancel. Hence a/2 and b/2 are orthogonal idempotents summing to the unit.
-/

theorem leeColors :
    leeMul (1,1) (1,1) = (2,2) ∧
    leeMul (1,-1) (1,-1) = (2,-2) ∧
    leeMul (1,1) (1,-1) = (0,0) := by
  decide

def leeSplit (u : LeeElement) : Int × Int × Int × Int :=
  (u.2, u.1, u.1, u.2)

def leeTensor (u v : LeeElement) : Int × Int × Int × Int :=
  (u.1*v.1, u.1*v.2, u.2*v.1, u.2*v.2)

/-!

**Exercise 71.3 · The sign at a split.** In the tensor basis ordered by 1 with 1, 1 with X, X with 1 and X with X, compute the splits of a and b.

**Solution.** Adding the two displayed comultiplications gives four coefficients one, the tensor a with itself. Subtracting gives (−1,1,1,−1), the negative of b with itself. This minus sign also follows from ε(b) = −1 and the counit law.
-/

theorem leeColorSplit :
    leeSplit (1,1) = leeTensor (1,1) (1,1) ∧
    leeSplit (1,-1) = leeTensor (-1,1) (1,-1) := by
  decide

/-!

**Exercise 71.4 · A handle on one circle.** Identify the map obtained by a split followed by a merge. How does it act on the two preferred lines?

**Solution.** Applying the product to Δ(1) gives 2X. On Δ(X) the result is two. Thus the composite is multiplication by 2X and has eigenvalues two on a and minus two on b. It is invertible over the rationals. In the original algebra the corresponding multiplication by 2X was nilpotent.
-/

theorem leeHandle (v : LeeElement) :
    leeMul (0,2) v = (2*v.2,2*v.1) := by
  simp [leeMul]

/-!
# 72. Reading the filtration one page at a time

Write D = d + Φ, where d is the rational Khovanov differential. Only two operations have acquired new terms. The old zero product on X with X now gives 1, and the split of X acquires an extra 1 ⊗ 1. In each case the new term raises the sum of label degrees by three. The edge raises the number of 1-resolutions by one. Hence d has bidegree (1,0) and Φ has bidegree (1,4) in the coordinates i,j. Decomposing D² by quantum degree gives d² = 0, dΦ + Φd = 0 and Φ² = 0. In particular Φ acts on Khovanov cohomology, even though d and Φ need not vanish separately on a Lee cycle.

Use the decreasing filtration Fᵖ spanned by basis tensors of quantum degree at least p. The differential preserves each Fᵖ. On cohomology use the image of the map from the cohomology of Fᵖ into total Lee cohomology. A nonzero class has filtration level equal to the largest p for which it lies in that image. Thus we maximize the least degree over all cycle representatives.

**Lemma 72.1 · Where the new terms land.** Both new operations raise the quantum degree by four independently of the degree contribution from all other circles and of the old resolution height.

**Proof.** At a merge the two input labels contribute −2 and the new output contributes one. At a split the input contributes −1 and the additional output contributes two. In both cases add one for the change of resolution.
-/

theorem leeShift (j r : Int) :
    (j + 1 + (r+1)) - (j - 2 + r) = 4 ∧
    (j + 2 + (r+1)) - (j - 1 + r) = 4 := by
  omega

/-!
## The page convention

The cube is finite, so the spectral sequence of this bounded filtered complex converges to the associated graded of Lee cohomology. The differential on the associated graded complex is d. We will separate the four residue classes of j modulo four and count a rise of four as one filtration step. In this convention the associated graded complex is page zero and page one is rational Khovanov cohomology. The differential on page r for r positive has bidegree (1,4r). With the full integer filtration the same first possible change after taking d-cohomology would have index four.

For a leading term x₀ of degree j one first requires dx₀ = 0. The next obstruction is the class of Φx₀. If it vanishes choose x₁ in degree j+4 with dx₁ = −Φx₀. The differential of x₀ + x₁ is then Φx₁, of quantum degree j+8. Continuing in this fashion gives the successive obstructions, taken modulo the earlier images and representative choices on the corresponding pages. The surviving terms describe exactly the graded pieces of the induced filtration. This last identification uses convergence for a finite filtered complex. Rasmussen's filtered Reidemeister argument gives invariance from the Khovanov page onward and invariance of the induced filtration on Lee cohomology.

**Proposition 72.2 · A diagonal restriction.** A page r arrow changes the quantity j − 2i by 4r − 2. If the first page lies on two diagonals whose values differ by two, every page r with r at least two has zero differential.

**Proof.** Substitute the bidegree of the arrow. For r at least two the change is at least six, too large to occur within the stated support. Later pages are subquotients of the earlier ones at each bidegree, so no absent target can reappear.
-/

theorem leeDiagonal (i j r : Int) (h : 2 ≤ r) :
    (j+4*r-2*(i+1)) - (j-2*i) = 4*r-2 ∧ 6 ≤ 4*r-2 := by
  omega

/-!
## A model with a later obstruction

A degree-eight obstruction can arise without a degree-eight term in D. Consider this abstract example. In cohomological degree zero use x and z of quantum degrees zero and four. In cohomological degree one use y and w of quantum degrees four and eight. Define D(x) = y and D(z) = y + w, with zero differential out of degree one. The degree-preserving part carries z to y and kills x. Page one has the classes of x and w alone. The first obstruction from x is exact for the degree-preserving part, so both classes survive to page two.
-/

def leeToy (a b : Int) : Int × Int := (a+b,b)

/-!

**Exercise 72.3 · Correcting a representative.** Find the unique correction to x by a multiple of z that removes the y component of its differential. Determine the next page arrow.

**Solution.** The coefficients of the image of x + bz are (1+b,b). Killing the first forces b = −1. The corrected image is −w, so the second page differential is an isomorphism between the two surviving lines. The total cohomology vanishes, also visible from the invertible triangular matrix of D.
-/

theorem leeCorrection (b : Int) :
    ((leeToy 1 b).1 = 0 ↔ b = -1) ∧
    leeToy 1 (-1) = (0,-1) := by
  simp [leeToy]
  omega

/-!

**Exercise 72.4 · Counting cancellations.** A finite page has total dimension n and differential of total rank r. What is the change of dimension in passing to its cohomology?

**Solution.** Rank and nullity give a kernel of dimension n−r and the image inside the kernel has dimension r. Thus n drops by 2r. In particular a page of dimension four converging to dimension two must lose exactly one pair in total. Its position requires the bidegrees, which a dimension count alone cannot locate.
-/

theorem leePageRank (n r k h : Nat)
    (a : n = k+r) (b : k = h+r) :
    n = h + 2*r := by
  omega

/-!
# 73. Orientation classes and the two filtration levels

Changing every tensor factor to the a,b basis makes the total differential sparse. A merge of unlike colors is zero, a merge of like colors is twice that color, and a split repeats its color with coefficient one or minus one. An enhanced resolution in this basis induces a coloring of the arcs of the original diagram between crossings. Include a component with no crossings as a single arc. Every nonzero differential term preserves the arc coloring. This splits the underlying complex as a direct sum over arc colorings. The change of basis mixes quantum degrees, so this direct sum will first compute the unfiltered cohomology.

## Which summands survive?

Fix the colors of all arcs. At each crossing a smoothing is allowed if it joins ends of matching colors on both arcs it creates. When all four ends have the same color both smoothings are allowed. Otherwise at most one smoothing works. In particular a coloring that contributes a generator must have at every crossing either four equal colors or two equal adjacent pairs of opposite colors. The choices of allowed smoothings are independent, since equality on each joined pair propagates consistently around a resolved circle.

At a crossing allowing both smoothings, pair the states differing there. The differential in that direction is an isomorphism on each paired line, since its scalar is nonzero over the rationals. The subcube at the 1-resolution is a subcomplex and the quotient is the subcube at the 0-resolution. Their connecting morphism is induced by these isomorphisms, with the degree shift and signs supplied by the cube. The anticommuting squares show that it induces an isomorphism on cohomology. The long exact sequence therefore kills the whole summand. Only colorings with exactly one smoothing at every crossing contribute. Each such coloring contributes one line with zero differential in its summand.

Here is a local test with Boolean colors. In cyclic order call the four ends a,b,c,d. The two smoothings pair a with b or a with d, respectively. In a surviving coloring opposite ends on a strand of the original crossing have different colors.
-/

def leeFirst (a b c d : Bool) := (a == b) && (c == d)

def leeSecond (a b c d : Bool) := (a == d) && (b == c)

/-!

**Lemma 73.1 · The local test.** Exactly one smoothing is allowed if and only if the colors at a,c differ and the colors at b,d differ.

**Proof.** If a smoothing works but all colors agree, the other works as well. Otherwise its two pairs have different colors, forcing opposite ends to differ. Conversely if opposite ends differ then b agrees with exactly one of a and c, forcing the matching pair for d. This exhausts the binary possibilities.
-/

theorem leeLocal :
    ∀ a b c d : Bool,
      (leeFirst a b c d ≠ leeSecond a b c d) ↔
      (a ≠ c ∧ b ≠ d) := by
  decide

/-!
Checkerboard color the complementary regions of the diagram, taking the unbounded region white. Such a coloring is obtained by counting intersections of a generic path from infinity modulo two, since the mod-two diagram is a closed cycle in the plane. Give each component an orientation. On each arc use a when black is on its left and b otherwise. Following the component through a crossing exchanges the color on its left and hence switches the label. Conversely the local test ensures that orienting each arc by this left-hand rule gives a consistent orientation through every crossing. The allowed smoothing joins an incoming end to an outgoing end, because at adjacent ends the left region colors for two inward directions are opposite. Thus the unique smoothing is precisely the oriented resolution.

This proves Lee's rank theorem. For an m-component link the surviving lines are indexed by its 2^m orientations. For a knot the two orientations give the same smoothing and exchange all the colors. The oriented resolution uses exactly n₋ of the 1-resolutions, putting both lines in cohomological degree zero. Their cycles give the canonical orientation classes.

**Proposition 73.2 · Counting orientation choices.** Adding one further component doubles the number of possible assignments of directions to the components.

**Proof.** Restrict to the old components. Every assignment has exactly two extensions, one for each choice on the added component. The resulting count agrees with the recursion for powers of two.
-/

theorem leeOrientationCount (m : Nat) :
    2^(m+1) = (2 : Nat)^m + 2^m := by
  rw [Nat.pow_succ]
  omega

/-!
## Why the levels differ by two

For a knot all quantum degrees are odd. At the oriented resolution the parity is the number of Seifert circles plus the crossing count, odd because the Seifert surface has one boundary component. Along a cube edge the circle count and resolution height both change parity, preserving this conclusion. The Lee complex thus splits into the two residues one and three modulo four. Choose a point of the knot away from crossings. Multiplication by X on its resolved circle is a chain map by associativity and the bimodule identity for Δ. It squares to the identity and on standard labels changes quantum degree by either two or minus two. Hence it exchanges the two residue complexes and lowers filtration by at most two in either direction.

The resulting cohomology lines have equal dimension and total dimension two. Each one-dimensional filtered line has a single level, belonging to its own residue. Write l for the lower level and h for the higher. Mapping the higher line to the lower gives l at least h−2. Different odd residues force h at least l+2, proving the exact gap. The filtration is the direct sum of the two residue filtrations because projection to a residue preserves every filtration subspace.

**Exercise 73.3 · The basepoint operator.** Verify its involutivity and the eigenvalues on the canonical colors.

**Solution.** Multiplication by X exchanges the constant and X coefficients. It fixes a and negates b. Thus neither orientation class can lie in a single residue line, since this operator exchanges those lines. Each has nonzero components in both, so each has filtration level l.
-/

theorem leeBasepoint (v : LeeElement) :
    leeMul (0,1) (leeMul (0,1) v) = v ∧
    leeMul (0,1) (1,1) = (1,1) ∧
    leeMul (0,1) (1,-1) = (-1,1) := by
  simp [leeMul]

/-!

**Exercise 73.4 · The filtration gap.** Write the two odd levels as 2r+1 and 2t+1 in increasing order. Show that a loss of at most two forces consecutive values of r and t.

**Solution.** Strict increase gives t at least r+1 while the loss estimate gives t at most r+1. These combine to equality. The midpoint of the two levels is therefore even.
-/

theorem leeGap (r t : Int)
    (a : 2*r+1 < 2*t+1) (b : 2*t+1-2 ≤ 2*r+1) :
    t = r+1 := by
  omega

/-!
# 74. Rasmussen's invariant and smooth surfaces

For an oriented knot K in the three-sphere define s(K) to be the midpoint of the two filtration levels of its unreduced rational Lee cohomology. Equivalently s(K) = l+1 = h−1. The filtration invariance and the gap prove that this is an even integer knot invariant. Reversing the sole component preserves the crossing signs and interchanges the orientation classes, leaving s unchanged. For the crossingless unknot the complex is the single circle algebra in degree zero with zero differential. The two standard generators have levels one and minus one, so s of the unknot is zero.

## Movies of a surface

Slice a smooth oriented knot cobordism in the product of S³ with an interval at successive times. A generic movie consists of isotopies, Reidemeister moves and elementary Morse events. A birth inserts 1 and a death applies ε. Both have filtration degree one, meaning they send filtration p into filtration p+1. A saddle applies the Lee merge or split, with filtration degree minus one. Here a saddle is a change of the diagram by surgery on two arcs with no change of the cube height at existing crossings. Its ordinary terms lower label degree by one and its additional terms raise it by three. This distinguishes the saddle degree from that of an edge of a fixed cube.

Use Rasmussen's cobordism argument, specifically the filtered Reidemeister maps and the nonvanishing statement for oriented cobordisms in Section 4 of his paper. For a connected oriented surface between two knots the movie gives a filtered map of degree χ, the Euler characteristic of the surface. On a canonical generator it gives a nonzero multiple of the generator for the compatible outgoing orientation. We only need one such movie. The degree is the sum over births and deaths minus the number of saddles. Nonvanishing uses the orientation basis. A birth expands into a sum of two possible colors, a saddle kills incompatible colors and the coherent orientation of the surface selects a surviving extension. Connectedness to the incoming end matters. An extra disjoint sphere could give the composite ε(1) = 0.

For a connected surface of genus g with two boundary components, χ = −2g. Both orientation classes at either end have the lower filtration level of their respective knots. Thus l of the outgoing knot is at least l of the incoming knot less 2g. Turn the movie around to obtain the opposite inequality. Translating both levels by one gives the same inequalities for s.

**Proposition 74.1 · Two directions of a movie.** Suppose the lower levels u and v satisfy the two filtration estimates for a genus g cobordism. Then both signed differences of the corresponding Rasmussen invariants are at most 2g.

**Proof.** The forward estimate rearranges to u−v at most 2g, and the reverse one gives v−u at most 2g. Adding one to both levels cancels in each difference. In particular an annulus forces equality, proving smooth concordance invariance.
-/

theorem leeMovie (u v g : Int)
    (a : u-2*g ≤ v) (b : v-2*g ≤ u) :
    (u+1)-(v+1) ≤ 2*g ∧ (v+1)-(u+1) ≤ 2*g := by
  omega

/-!
Define the smooth slice genus g₄(K) as the smallest genus of a smooth compact connected orientable surface properly embedded in the four-ball with boundary K. Delete a small interior ball centered at a regular point of such a surface, meeting it in a standard disk. The remaining ambient manifold is a spherical shell and the punctured surface is a cobordism of the same genus to an unknot. The movie inequality proves

|s(K)| ≤ 2g₄(K).

A genus-zero bounding disk would force s = 0. This is a smooth obstruction. The argument makes no parallel assertion for arbitrary locally flat topological disks.

## A positive diagram

Suppose a knot diagram has c crossings, all positive, and k Seifert circles. Its oriented resolution is the all-zero resolution. There is no incoming differential in cohomological degree zero, since n₋ = 0 and the height is nonnegative. Each canonical cycle therefore has a unique representative in degree zero. Expand its labels 1 + X or 1 − X. The term with X on every circle occurs exactly once with coefficient one or minus one and has degree c−k. Any replacement of an X by 1 raises the degree by two. Hence l = c−k and s(K) = c−k+1.

The Seifert construction gives k disks connected by c bands, so the surface has Euler characteristic k−c. It is connected with one boundary component and therefore has genus (c−k+1)/2. Push its interior into the ball for an upper bound on the slice genus. The preceding lower bound is equal to it, proving that both the ordinary knot genus and the smooth slice genus equal this number.

**Lemma 74.2 · Matching bounds.** Suppose a surface genus g satisfies 1−2g = k−c and another genus h satisfies h at most g and c−k+1 at most 2h. Then h equals g.

**Proof.** The Euler characteristic identity changes the last lower bound to 2g at most 2h. Combined with the upper bound this forces equality. This is the numerical step that proves minimality of the positive diagram surface.
-/

theorem leeSharp (k c g h : Int)
    (a : 1-2*g = k-c) (b : h ≤ g) (d : c-k+1 ≤ 2*h) :
    h = g := by
  omega

/-!

**Exercise 74.3 · The positive trefoil.** Find the two Lee levels and the smooth slice genus of the closure of the positive two-strand braid with three crossings.

**Solution.** Vertical oriented smoothings leave two circles. Thus c = 3 and k = 2. The lower level is one, the higher three and the midpoint two. The Seifert surface has Euler characteristic minus one and genus one. The lower bound excludes a smooth disk.
-/

theorem leeTrefoil :
    (3 : Int)-2 = 1 ∧ 3-2+2 = (3 : Int) ∧
    3-2+1 = (2 : Int)*1 := by
  decide

/-!

**Exercise 74.4 · A family of positive knots.** Let p and q be relatively prime integers at least two. Use the closure of q repetitions of the positive braid passing successively through generators one to p−1 to compute s for the positive torus knot T(p,q).

**Solution.** A single repetition induces a p-cycle, whose qth power is still a single cycle by coprimality. Thus the closure is a knot. It has q(p−1) crossings and p circles after oriented resolution, so s equals (p−1)(q−1). The genus is half that product.
-/

theorem leeTorus (p q : Int) :
    q*(p-1)-p+1 = (p-1)*(q-1) := by
  grind

/-!
# 75. Reading guide and subject index

A good way to compare texts in quantum topology is to keep a page of small computations next to the notation. Put the positive curl, the two-component unlink, the zero-framed unknot used for surgery and the graded unknot on that page. Each tests a different convention. Compare a new source with all four before using the first complicated formula.

## Diagrams and representations

Louis Kauffman’s [introduction to knots](https://homepages.math.uic.edu/~kauffman/Tots/Knots.htm) is a visual companion to the first chapters. For the state model see his paper State models and the Jones polynomial in Topology 26, 1987. Compare the role of writhe in the state model with the original construction in Vaughan Jones, A polynomial invariant for knots via von Neumann algebras, Bulletin of the American Mathematical Society 12, 1985.

Joan Birman and Tara Brendle, [Braids, a survey](https://arxiv.org/abs/math/0409205), supplies the wider braid theory behind Chapters 17–20, including closure and the distinction between conjugacy and link equivalence. Stephen Bigelow’s [paper on the five-strand Burau representation](https://arxiv.org/abs/math/9904100) is a useful warning about the gap between satisfying defining relations and distinguishing every element.

For the expansion of projectors consult Kim Morrison, [A formula for the Jones–Wenzl projections](https://arxiv.org/abs/1503.00384). Compare the coefficient of the identity and the annihilation equations at two strands. Jonathan Belletête and Yvan Saint-Aubin, [Fusion and monodromy in the Temperley–Lieb category](https://arxiv.org/abs/1802.09203), connects this calculus to braided structure. Stephen Sawin’s [lectures on links and quantum groups](https://arxiv.org/abs/q-alg/9506002) provide a bridge from Chapters 21–40 to the invariant of a three-manifold.

## Surgery and field theory

Robion Kirby’s A calculus for framed links in the three-sphere, Inventiones Mathematicae 45, 1978, is the source for the completeness of the surgery calculus used in Chapter 45. For the ribbon construction read Reshetikhin and Turaev, Invariants of three-manifolds via link polynomials and quantum groups, Inventiones Mathematicae 103, 1991. The monographs Quantum Invariants of Knots and 3-Manifolds by Turaev and Monoidal Categories and Topological Field Theory by Turaev and Virelizier develop the categorical and gluing results used here.

Compare the modular identities with Section 2 of Bruillard, Ng, Rowell and Wang, [Rank-finiteness for modular categories](https://arxiv.org/abs/1310.7050). Test the first row before comparing the square of a matrix. The Hopf matrix in one convention can differ from another by a factor of total dimension or by dualizing one index. Patrick Gilmer and Gregor Masbaum, [Maslov index, Lagrangians, mapping class groups and TQFT](https://arxiv.org/abs/0912.4706), gives a geometric way to keep track of the projective scalar of Chapter 53.

For Chapters 58–60 see Daniel Freed and Frank Quinn, [Chern–Simons theory with finite gauge group](https://arxiv.org/abs/hep-th/9111004), and Vladimir Turaev and Alexis Virelizier, [On two approaches to 3-dimensional TQFTs](https://arxiv.org/abs/1006.3501). In the latter comparison it matters which category is replaced by its center. The dimensions change, even if a picture of the underlying triangulation stays fixed.

## Link homology and smooth surfaces

Mikhail Khovanov, [A categorification of the Jones polynomial](https://arxiv.org/abs/math/9908171), constructs the bigraded theory. For a practical comparison of signs and degree shifts see Dror Bar-Natan, [On Khovanov’s categorification of the Jones polynomial](https://arxiv.org/abs/math/0201043). His [treatment of tangles and cobordisms](https://arxiv.org/abs/math/0410495) explains the local equivalences behind the move arguments. The integral trefoil calculation of Chapters 68–69 is a useful check of any change of basis in a computer implementation.

Eun Soo Lee, [An endomorphism of the Khovanov invariant](https://arxiv.org/abs/math/0210213), is the source for the deformed theory and its orientation classes. Jacob Rasmussen, [Khovanov homology and the slice genus](https://arxiv.org/abs/math/0402131), develops the filtration invariant and the cobordism estimates used in Chapters 71–74. Compare the two levels for the unknot before using a genus inequality. A shift of one in the definition of a representative can change which of the two levels is being read.

## A reproducibility problem

Recompute the trefoil differential after reversing the crossing order. First use the vertex sign of Chapter 64 to transport the old complex. Then construct the new signs directly from prefix counts. Keep the three final gaps labeled by physical position throughout. The two matrices should differ by signed permutations of bases. Try the same calculation after replacing the ground ring by the field of two elements. The signs are no longer visible, but the rank of the last mixed matrix drops. Its integer cokernel and the new kernel over the field give independent ways to locate the same exceptional prime.

## Subject index by chapter

**A–C.** Adequacy 15–16. Anomaly 52–54. Braid group 9, 17–20, 23. Bracket 6–16. Burau representation 19. Cabling 28–31. Circle factor 6, 24, 65, 70. Colored Jones polynomial 29–31. Comultiplication 62–63. Contraction 66. Cube of resolutions 61–65.

**D–K.** Dehn filling 41, 46, 51. Duality 32–34. Euler characteristic 65, 67, 69–70. Filtration 71–74. Finite gauge theory 58–59. Framing 4, 30, 41–45. Frobenius law 63. Fusion 28, 37–40, 56. Hecke relation 20. Hopf link 12, 31, 47, 67, 70. Jones–Wenzl projector 25–29. Khovanov homology 61–74. Kirby color 48–49. Kirby moves 44–45.

**L–R.** Lee deformation 71–74. Lens space 46, 51. Linking form 43. Linking number 3, 12, 42. Markov moves 18. Modular data 40, 47, 52. Negligible ideal 38. Pants decomposition 55. Quantum group 35–40. Rasmussen invariant 74. Reduced homology 70. Reidemeister moves 2, 8–10, 66. Ribbon category 32–34.

**S–Z.** Semion 50. Signature 42, 45, 49. Slice genus 74. Spectral sequence 72. State sum 7, 60. Temperley–Lieb algebra 21–28. Torus 41, 52–53. Torsion 43, 69. Trace 24, 33, 54. Trefoil 13, 68–69, 74. Twist 10, 30, 33. Verlinde formula 56–57. Writhe 3–4, 10–11, 65.
-/

end X12
