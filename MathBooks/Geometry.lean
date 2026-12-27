import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section

/-!
# Geometry in Lean 4

[Open the book](books/Geometry.pdf#page=1)

Two circles drawn with the same compass setting appear to meet twice. A picture can suggest the candidates. How do we show there is no third point? Chapter 1 answers that question by finding a coordinate on a perpendicular bisector.

Reading routes. For Euclidean geometry read Chapters 1–5. For constructions follow §§1–5, 13–21 and 28–32. For geometry beyond the plane read §§1–3, 6–12, 21–24 and 33–47. The longer calculation in §42 can be read after §43.

Notation. The real plane consists of ordered pairs. For A = (a,b), the projections A.1 and A.2 are a and b. Addition and subtraction act coordinate by coordinate. Write d2 for squared distance, dot for the scalar product and det for the determinant. Exchanging the inputs of det reverses its sign. The function area2 returns signed double area.

Reading note. A statement P ↔ Q needs a proof in each direction. The symbol ∃! requests a witness together with a uniqueness argument. A proof by contradiction assumes the denial of the claim. In Lean, have introduces a fact, rw replaces equals, ring compares polynomial expansions and linarith combines linear equalities or inequalities.

A diagram shows one configuration. Check the hypotheses against coincident points, zero denominators and boundary cases before trying a proof. Each chapter workshop names a solved exercise. The scope notes distinguish equations in a chosen model from additional claims about physical constructions.

## 1. Euclidean constructions

[Read chapter 1](books/Geometry.pdf#page=6)

Prerequisites. Real coordinates, squares and square roots.

How can an equation distinguish two points that look identical in a drawing? Begin with a test for a right angle. Then use signed area to distinguish the two equilateral triangles on a given base. The last two sections turn a golden ratio into a periodic map and locate three classical centers on one line.

Workshop. Draw the two possible apices on a horizontal base and mark the sign of the determinant. Check your labels against Exercise 2.5.

Scope. Distances are squared. A right angle requires two nonzero arms. Equilateral apices use real square roots.
-/

namespace Geo

abbrev Pt := ℝ × ℝ
def d2 (A B : Pt) : ℝ := (A.1 - B.1)^2 + (A.2 - B.2)^2
def dot (u v : Pt) : ℝ := u.1 * v.1 + u.2 * v.2
def det (u v : Pt) : ℝ := u.1 * v.2 - u.2 * v.1
def mid (A B : Pt) : Pt := ((A.1 + B.1)/2, (A.2 + B.2)/2)
def area2 (A B C : Pt) : ℝ := det (B-A) (C-A)
end Geo

namespace Geo.C01

/-!
### §1 · Reading a triangle through its squares

A carpenter who knows the lengths of three sides can test a corner without measuring an angle. We work in the real Cartesian plane. The vector B − A points from A to B, d2 A B is the squared length of that vector, and dot multiplies corresponding coordinates and adds the products. We take a zero dot product as our test for orthogonality. To speak of an actual right angle, both arms must be nonzero.

Lemma 1.1. The cross term. For any three points A, B and C, the squared length of BC equals the sum of the squares on AB and AC minus twice the dot product at A.

Proof. Write B − C as (B − A) − (C − A). Square its first coordinate, then its second. For u = B − A and v = C − A, expand (u₁ − v₁)² + (u₂ − v₂)². The two mixed terms are precisely the two summands of the dot product multiplied by −2.
-/

theorem cross_term (A B C : Pt) :
    d2 B C = d2 A B + d2 A C - 2 * dot (B-A) (C-A) := by
  simp only [d2, dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-!
Theorem 1.2. Pythagoras in both directions. For any A, B and C the vectors AB and AC are orthogonal exactly when the square on BC equals the sum of the squares on AB and AC. This is the coordinate form of Euclid I.47–48.

Proof. Compare the preceding identity with the proposed sum. If A = B, the identity still holds but a collapsed arm defines no angle. The two expressions agree precisely when twice the dot product vanishes. Division by two is legitimate in the reals, and no length occurs in a denominator.
-/

theorem pythagoras (A B C : Pt) :
    dot (B-A) (C-A) = 0 ↔ d2 B C = d2 A B + d2 A C := by
  rw [cross_term]
  constructor <;> intro h <;> linarith

/-!
Example 1.3. A right angle on a slant. Verify that the two sides from (1, 2) to (4, 6) and (−7, 8) meet at a right angle.

Solution. The displacement vectors are (3, 4) and (−8, 6). Their dot product is −24 + 24. Alternatively, the three squared side lengths are 25, 100 and 125, so the converse of Pythagoras applies.
-/

theorem slanted_corner :
    dot (((4,6) : Pt) - (1,2)) (((-7,8) : Pt) - (1,2)) = 0 := by
  norm_num [dot]

/-!
Exercise 1.4. Two tangents from one point. Let B and C be equally distant from O. Suppose AB is orthogonal to OB and AC to OC. Prove that AB and AC have equal squared length.

Hint. Use AO as the common hypotenuse and write its square twice.

Solution. Use the right angles at B and C to express AO squared in two ways. Indeed AO² = BA² + BO² = CA² + CO². The radius terms cancel. The order of the endpoints in d2 has been chosen so the cancellation is literal. For distinct points of contact this compares the two tangent segments.
-/

theorem equal_tangents (A B C O : Pt) (hr : d2 B O = d2 C O)
    (hb : dot (A-B) (O-B) = 0) (hc : dot (A-C) (O-C) = 0) :
    d2 B A = d2 C A := by
  have b := (pythagoras B A O).mp hb
  have c := (pythagoras C A O).mp hc
  linarith

/-!
### §2 · The two intersections of a compass construction

Draw the two circles with centers A and B and radius AB. A diagram suggests two intersections. We will exhibit points on both circles and use a signed determinant to distinguish the two sides of the base. This gives an analytic existence argument for Euclid I.1. The proof checks the construction in real coordinates and does not formalize a language of permitted drawing operations.

Definition 2.1. Moving perpendicular to the base. Starting at the midpoint of AB, move by t times the vector obtained by turning B − A through a quarter turn counterclockwise. Denote the result by apex A B t.

Reading note. If the displacement along the base is (u, v), the turned vector is (−v, u). The dot product −uv + vu vanishes and the squared length remains u² + v², so t is a scale measured in units of AB.
-/

def apex (A B : Pt) (t : ℝ) : Pt :=
  ((mid A B).1 - t * (B.2 - A.2), (mid A B).2 + t * (B.1 - A.1))

/-!
Lemma 2.2. Measuring the two arms. For every real t, the squared distances from the apex to A and B both equal (1/4 + t²) times the squared base length.

Proof. Each arm consists of half the base, directed forward or backward, followed by the same perpendicular displacement. The cross terms vanish. The two remaining squares contribute a quarter and t² times the squared base length.
-/

theorem apex_lengths (A B : Pt) (t : ℝ) :
    d2 A (apex A B t) = (1/4 + t^2) * d2 A B ∧
    d2 B (apex A B t) = (1/4 + t^2) * d2 A B := by
  constructor <;> simp only [d2, apex, mid] <;> ring

/-!
Theorem 2.3. An equilateral triangle on any base. For any A and B there is a point C with AC² = AB² and BC² = AB². A nonzero base makes this an equilateral triangle.

Proof. Set t = √3/2. Squaring gives 3/4, so the scale factor in the lemma is 1. The same calculation works for the opposite sign. When A = B the formula still makes sense and returns that common point.
-/

theorem equilateral (A B : Pt) :
    ∃ C : Pt, d2 A C = d2 A B ∧ d2 B C = d2 A B := by
  refine ⟨apex A B (√3 / 2), ?_⟩
  have h := apex_lengths A B (√3 / 2)
  have he : (1:ℝ)/4 + (√3 / 2)^2 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  rw [he, one_mul] at h
  exact h

/-!
Lemma 2.4. Detecting the side of the base. The signed double area of the triangle with ordered vertices A, B and apex A B t equals t times AB squared.

Proof. Expand the determinant of B − A and the displacement to the apex. The half-base contribution has determinant zero with the base. The quarter-turn contribution gives t times the sum of the two squared coordinates.
-/

theorem apex_area (A B : Pt) (t : ℝ) :
    area2 A B (apex A B t) = t * d2 A B := by
  simp only [area2, det, apex, mid, d2, Prod.fst_sub, Prod.snd_sub]
  ring

/-!
Exercise 2.5. Distinguishing the two choices. Assume AB² > 0 and t > 0. Show that the apex obtained with t differs from the one obtained with −t.

Hint. Compare signed double areas before comparing coordinates.

Solution. Equal points would give equal signed areas. Their difference is 2t times AB², strictly positive by the two assumptions. In particular this argument applies to the two signs of √3/2.
-/

theorem distinct_apices (A B : Pt) (t : ℝ) (h : 0 < d2 A B)
    (ht : 0 < t) : apex A B t ≠ apex A B (-t) := by
  intro e
  have he := congrArg (area2 A B) e
  rw [apex_area, apex_area, neg_mul] at he
  linarith [mul_pos ht h]

/-!
Lemma 2.6. The perpendicular bisector in coordinates. Let AB have positive squared length. Any P equidistant from A and B equals apex A B t for t = area2 A B P / d2 A B.

Proof. Put u = B − A and w = P − mid A B. Subtract the two squared distances. Their difference is 2 dot(u,w), so this dot product is zero. Expand the two coordinates of dot(u,u) w. They are the coordinates of dot(u,w) u + det(u,w) (−u₂,u₁). The first term vanishes and det(u,w) is area2 A B P. Divide by the positive squared base length and add the midpoint.
-/

theorem bisector_parameter (A B P : Pt) (h : 0 < d2 A B)
    (e : d2 A P = d2 B P) :
    P = apex A B (area2 A B P / d2 A B) := by
  have hn := h.ne'
  apply Prod.ext
  · simp only [apex, mid]
    field_simp
    simp only [d2, area2, det, Prod.fst_sub, Prod.snd_sub] at e ⊢
    linear_combination (B.1 - A.1) * e
  · simp only [apex, mid]
    field_simp
    simp only [d2, area2, det, Prod.fst_sub, Prod.snd_sub] at e ⊢
    linear_combination (B.2 - A.2) * e

/-!
Theorem 2.7. No third intersection. Suppose AB² is positive. P is on both circles of radius AB centered at A and B if and only if P is the apex with parameter √3/2 or −√3/2. These are distinct by the preceding sign test.

Proof. The bisector lemma expresses any common point using a single parameter t. The arm formula gives (1/4 + t²) AB² = AB². Cancel the nonzero factor. Then t² = 3/4, so (t − √3/2)(t + √3/2) = 0. Either value works in both arm equations. The positive base hypothesis matters because a zero base gives one point.
-/

theorem all_apices (A B P : Pt) (h : 0 < d2 A B) :
    (d2 A P = d2 A B ∧ d2 B P = d2 A B) ↔
      P = apex A B (√3 / 2) ∨ P = apex A B (-(√3 / 2)) := by
  have root : (√3 / 2 : ℝ)^2 = 3/4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  constructor
  · rintro ⟨ha,hb⟩
    let t := area2 A B P / d2 A B
    have ep : P = apex A B t := bisector_parameter A B P h (ha.trans hb.symm)
    rw [ep, (apex_lengths A B t).1] at ha
    have eq : 1/4 + t^2 = (1:ℝ) := mul_right_cancel₀ h.ne' (ha.trans (one_mul _).symm)
    have sq : t^2 = (√3 / 2 : ℝ)^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with ht | ht
    · exact Or.inl (ep.trans (congrArg (apex A B) ht))
    · exact Or.inr (ep.trans (congrArg (apex A B) ht))
  · rintro (rfl | rfl)
    · have hp := apex_lengths A B (√3 / 2)
      rw [root, show (1:ℝ)/4 + 3/4 = 1 by norm_num, one_mul] at hp
      exact hp
    · have hp := apex_lengths A B (-(√3 / 2))
      rw [neg_sq, root, show (1:ℝ)/4 + 3/4 = 1 by norm_num, one_mul] at hp
      exact hp

/-!
### §3 · What the diagram leaves unsaid

A pair of distances can locate a point on either side of a baseline. To infer equality of the points we must specify a side, even if a drawing has quietly made the choice for us. We use a horizontal unit base to isolate the missing information.

Lemma 3.1. Recovering the horizontal coordinate. For every P, the squared distance to (0, 0) minus the squared distance to (1, 0) is twice the first coordinate of P minus one.

Proof. Subtract (x − 1)² + y² from x² + y². Both occurrences of y² disappear along with the x² terms. The difference is linear in x, so one coordinate is already determined by the two lengths.
-/

theorem base_difference (P : Pt) :
    d2 P (0,0) - d2 P (1,0) = 2 * P.1 - 1 := by
  simp only [d2]
  ring

/-!
Theorem 3.2. Uniqueness above the base. Suppose P and Q have nonnegative second coordinates. If they have equal distances to (0, 0) and equal distances to (1, 0), then P = Q.

Proof. The difference formula gives equal horizontal coordinates. Substitution into the first squared distance gives equal vertical squares. On the nonnegative half-line the square is injective, so the vertical coordinates agree as well. This includes points on the base.
-/

theorem same_side (P Q : Pt) (hp : 0 ≤ P.2) (hq : 0 ≤ Q.2)
    (h : d2 P (0,0) = d2 Q (0,0)) (k : d2 P (1,0) = d2 Q (1,0)) :
    P = Q := by
  have hx : P.1 = Q.1 := by
    linarith [base_difference P, base_difference Q]
  simp only [d2, sub_zero, hx, add_right_inj] at h
  exact Prod.ext hx ((sq_eq_sq₀ hp hq).mp h)

/-!
Example 3.3. A mirror pair. Find distinct points with the same two distances when the side restriction is removed.

Solution. The points (2, 1) and (2, −1) give squared distances 5 and 2 in the same order. Their second coordinates have opposite signs. Thus the two length tests alone cannot select one point.
-/

theorem mirror_pair :
    ∃ P Q : Pt, P ≠ Q ∧ d2 P (0,0) = d2 Q (0,0) ∧
      d2 P (1,0) = d2 Q (1,0) := by
  exact ⟨(2,1), (2,-1), by norm_num [d2]⟩

/-!
Exercise 3.4. The altitude to the hypotenuse. Take A = (0, h), B = (−b, 0) and C = (c, 0). If AB and AC are orthogonal, prove h² = bc.

Hint. Which two products occur in the dot product at the upper vertex?

Solution. The altitude foot is the origin. At A the two displacement vectors are (−b, −h) and (c, −h). Their dot product is −bc + h². Equating it to zero gives the required product, even as a signed identity for arbitrary real inputs.
-/

theorem altitude_product (b c h : ℝ)
    (hr : dot (((-b,0) : Pt) - (0,h)) (((c,0) : Pt) - (0,h)) = 0) :
    h^2 = b*c := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub] at hr
  linarith

/-!
### §4 · The golden cut and a five-step turn

The length of the longer piece of a unit segment cut in extreme and mean ratio satisfies q² = 1 − q. We follow that equation to a five-step recurrence. In coordinates relative to two unit vectors with dot product q/2, a pair (x, y) has squared length x² + qxy + y². The next calculation explains the appearance of five in the construction. It addresses closure and lengths, without a synthetic proof of the angle construction.

Definition 4.1. A segment divided by a radical. Let q be half the difference between √5 and 1. We call this candidate for the longer part of the cut gold.

Reading note. Completing the square in q² + q = 1 gives (2q + 1)² = 5. A nonnegative length must have 2q + 1 positive. Taking the positive square root leads directly to this expression.
-/

def gold : ℝ := (√5 - 1) / 2

/-!
Lemma 4.2. A positive solution of the golden equation. The number gold lies strictly between 1/2 and 1 and satisfies gold² + gold = 1.

Proof. Squaring √5 gives 5. As the root is nonnegative, comparison with the squares of 2 and 3 puts it strictly between 2 and 3. Substitution now gives the bounds and the quadratic identity. In particular gold is the longer piece.
-/

theorem cut : 1/2 < gold ∧ gold < 1 ∧ gold^2 + gold = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  unfold gold
  constructor
  · nlinarith
  constructor <;> nlinarith

/-!
Exercise 4.3. Eliminate a second cut. Suppose x is nonnegative and x² = 1 − x. Show that x equals gold.

Hint. Subtract the two quadratic equations and factor out the difference of the roots.

Solution. Subtraction of the two quadratic equations factors into (x − gold)(x + gold + 1) = 0. The second factor is positive. Only the first factor can vanish, which gives the claim.
-/

theorem cut_unique (x : ℝ) (hx : 0 ≤ x) (h : x^2 = 1 - x) :
    x = gold := by
  have hf : (x - gold) * (x + gold + 1) = 0 := by
    nlinarith [cut.2.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith [cut.1]))

/-!
Definition 4.4. Advancing one vertex. For a real parameter q define T(x, y) = (−y, x + qy). Here (x, y) gives coefficients in the two-vector basis from the introduction.

Reading note. The map sends the first basis vector to the second. Its action on the latter, (−1, q), is chosen so that the sum of the preceding and following vectors is q times the current vector.
-/

def step (q : ℝ) (P : Pt) : Pt := (-P.2, P.1 + q * P.2)

/-!
Lemma 4.5. The conserved square. For any real q, applying T leaves the expression x² + qxy + y² unchanged.

Proof. Substitute −y and x + qy. The term q²y² from the last square cancels with the mixed product’s contribution −q²y². The remaining mixed terms total qxy. The identity works even where the expression fails to define a positive length square.
-/

theorem step_square (q : ℝ) (P : Pt) :
    (step q P).1^2 + q * (step q P).1 * (step q P).2 + (step q P).2^2 =
    P.1^2 + q * P.1 * P.2 + P.2^2 := by
  simp only [step]
  ring

/-!
Theorem 4.6. Five steps return to the start. For every real q with q² + q = 1 and any starting vector P, applying T five times returns P.

Proof. Write P = (x, y). The second image is (−x − qy, qx − qy) after replacing q² by 1 − q. The third is (−qx + qy, −qx − y), and the fourth is (qx + y, −x). One more application returns (x, y). In particular the longer segment gold gives this closure.
-/

theorem closes (q : ℝ) (h : q^2 + q = 1) (P : Pt) :
    step q (step q (step q (step q (step q P)))) = P := by
  have hx := congrArg (fun t => t * P.1) h
  have hy := congrArg (fun t => t * P.2) h
  have h2 : step q (step q P) = (-P.1 - q*P.2, q*P.1 - q*P.2) := by
    apply Prod.ext <;> simp only [step] <;> linarith
  have h3 : step q (step q (step q P)) = (-q*P.1 + q*P.2, -q*P.1-P.2) := by
    rw [h2]
    apply Prod.ext <;> simp only [step] <;> linarith
  have h4 : step q (step q (step q (step q P))) = (q*P.1+P.2, -P.1) := by
    rw [h3]
    apply Prod.ext <;> simp only [step] <;> linarith
  rw [h4]
  apply Prod.ext <;> simp only [step] <;> ring

/-!
### §5 · The centers of a triangle

Midpoints give access to the centroid, and a known circumcenter gives a short route to the orthocenter. We prove identities for arbitrary triples of points, including degenerate ones when the formulas still make sense. The altitude calculation assumes a supplied circumcenter O. This makes the dependency on equal radii visible and keeps the separate question of constructing O out of the argument.

Lemma 5.1. The segment joining two midpoints. For any triangle ABC, twice the displacement from the midpoint of AB to the midpoint of AC equals C − B.

Proof. The two midpoint formulas both contain half of A. Subtract them and A disappears, leaving half of C − B. Equality of vectors supplies direction and magnitude simultaneously, including the zero vector in the collapsed case.
-/

theorem mid_segment (A B C : Pt) :
    (mid A C - mid A B) + (mid A C - mid A B) = C - B := by
  apply Prod.ext <;> simp only [mid, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] <;> ring

/-!
Definition 5.2. The barycenter of three equal masses. Write G for the point obtained by averaging the coordinates of A, B and C with equal weights.

Reading note. Two of the masses can be combined at their midpoint with twice the weight of the remaining vertex. The next result expresses this observation as a vector identity and explains the familiar two-to-one ratio.
-/

def centroid (A B C : Pt) : Pt :=
  ((A.1 + B.1 + C.1)/3, (A.2 + B.2 + C.2)/3)

/-!
Theorem 5.3. All three medians. For G the centroid, G − A equals twice the vector from G to the midpoint of BC. Both cyclic permutations hold for the same G.

Proof. Multiplying the defining formula by three gives 3G = A + B + C. Subtract A and twice G to get G − A = B + C − 2G. The right side is twice the required displacement. Repeating for B and C proves simultaneous incidence.
-/

theorem medians (A B C : Pt) :
    let G := centroid A B C
    G-A = (mid B C-G) + (mid B C-G) ∧
    G-B = (mid C A-G) + (mid C A-G) ∧
    G-C = (mid A B-G) + (mid A B-G) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Prod.ext <;>
    simp only [centroid, mid, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add] <;> ring

/-!
Theorem 5.4. An orthocenter from the circumcenter. If A, B and C are equidistant from O, then H = A + B + C − O − O lies on the three altitudes in the sense of orthogonality.

Proof. The displacement H − A equals (B − O) + (C − O). Its dot product with B − C is the difference of the squared radii to B and C. This vanishes by hypothesis. The same cancellation proves the remaining two equations.
-/

theorem altitudes (A B C O : Pt) (h : d2 A O = d2 B O)
    (k : d2 B O = d2 C O) :
    let H := A + B + C - O - O
    dot (H-A) (B-C) = 0 ∧ dot (H-B) (C-A) = 0 ∧ dot (H-C) (A-B) = 0 := by
  simp only [d2, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add] at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-!
Exercise 5.5. The Euler line. Take G and H as above. Show that H − G is twice G − O. This vector identity holds for every O when H is defined by the formula.

Hint. Replace G by one third of the vertex sum and collect copies of O.

Solution. Replace A + B + C by 3G in H = A + B + C − 2O. Subtract G and factor out two. For a circumcenter O the preceding theorem gives the altitude interpretation. If G = O the identity forces H = G as well.
-/

theorem euler_line (A B C O : Pt) :
    let G := centroid A B C
    let H := A + B + C - O - O
    H - G = (G-O) + (G-O) := by
  apply Prod.ext <;> simp only [centroid, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, Prod.snd_add] <;> ring

end Geo.C01

/-!
## 2. Incidence and congruence

[Read chapter 2](books/Geometry.pdf#page=15)

Prerequisites. Implications, equality and signed coordinates.

An axiom specifies what may be inferred from a configuration. Start with a plane of only three points and ask how far incidence alone will take you. Then add order, segment measurements and angle data. The final test is the uniqueness of a parallel through a point.

Workshop. Make the three-by-three incidence table for §6. Read each column as a line and test the two assertions of Exercise 6.4.

Scope. Incidence alone gives no lengths. Later statements name the order, metric or congruence rule they use.
-/

namespace Geo.C02

/-!
### §6 · How much does incidence force?

A point can be an element of any type P, and a line an element of any type L. The predicate I p l asserts that point p belongs to line l. The incidence axioms require a unique join for two distinct points, at least two points on each line and the existence of three noncollinear points. We isolate the first condition, then check all three in a small model.

Definition 6.1. The unique join condition. Joins I says that every two distinct points are incident with exactly one common line. The symbol ∃! combines existence and uniqueness.

Reading note. The inequality comes before the existential quantifier. This allows many lines through a single point. The formal condition also allows empty point sets, so nondegeneracy has to be checked separately.
-/

def Joins {P L : Type*} (I : P → L → Prop) : Prop :=
  ∀ a b, a ≠ b → ∃! l, I a l ∧ I b l

/-!
Theorem 6.2. A pair of lines has at most one intersection. Under Joins I, suppose a and b each lie on two distinct lines l and m. Then a = b.

Proof. If a and b were distinct, their unique join would have to be both l and m. Uniqueness equates any two witnesses. That conclusion contradicts the given inequality of the lines.
-/

theorem one_intersection {P L : Type*} {I : P → L → Prop} (h : Joins I)
    {l m : L} (hne : l ≠ m) {a b : P} (al : I a l) (am : I a m)
    (bl : I b l) (bm : I b m) : a = b := by
  by_contra hab
  exact hne ((h a b hab).unique ⟨al, bl⟩ ⟨am, bm⟩)

/-!
Example 6.3. The three-point geometry. Label both the points and lines by 0, 1, 2. A line omits just the point bearing its own label. Prove the unique join condition for this model.

Solution. For the pair 0 and 1 choose line 2. The other pairs use the same rule, taking the unused label. In each case either of the other lines misses one required point. Lean checks the finite list of ordered pairs and all candidate labels.
-/

theorem three_joins : Joins (fun p l : Fin 3 => p ≠ l) := by
  unfold Joins
  simp only [ExistsUnique]
  decide

/-!
Exercise 6.4. Completing the incidence check. In this model, show that every line contains two distinct points and no line contains all three labels 0, 1 and 2.

Hint. For a fixed line label, list the other two labels first.

Solution. Removing any one label leaves the other two. Thus each line contains two distinct points. A line containing the given triple would have to have a label different from every available label. Finite elimination checks both assertions.
-/

theorem three_model :
    (∀ l : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ a ≠ l ∧ b ≠ l) ∧
    ¬ ∃ l : Fin 3, 0 ≠ l ∧ 1 ≠ l ∧ 2 ≠ l := by
  decide

/-!
### §7 · Crossing a line

Give each point a signed height relative to a line. For the horizontal axis, height means the second coordinate. More generally, an affine function ax + by + c with at least one of a and b nonzero defines such a height. Along a segment the height varies as (1 − t)u + tv. The order of real numbers supplies a model of betweenness. We will derive the sign argument behind Pasch’s axiom B4.

Lemma 7.1. A crossing parameter. For endpoint heights u < 0 < v there exists a unique t strictly between zero and one with interpolated height zero.

Proof. Solve u + t(v − u) = 0 for t. The denominator v − u is positive and exceeds −u, so −u/(v − u) is strictly inside the unit interval. Any other solution has the same product with v − u, which fixes the parameter.
-/

theorem crossing (u v : ℝ) (hu : u < 0) (hv : 0 < v) :
    ∃! t : ℝ, 0 < t ∧ t < 1 ∧ (1-t)*u + t*v = 0 := by
  have hd : 0 < v-u := by linarith
  refine ⟨-u/(v-u), ⟨div_pos (by linarith) hd, ?_, ?_⟩, ?_⟩
  · exact (div_lt_one hd).mpr (by linarith)
  · field_simp
    ring
  · intro s hs
    apply (eq_div_iff hd.ne').mpr
    linarith [hs.2.2]

/-!
Lemma 7.2. A segment stays on one side. If u and v are both strictly positive, then every convex combination (1 − t)u + tv with 0 < t < 1 is strictly positive.

Proof. Both coefficients t and 1 − t are positive. Multiplying them by positive endpoint heights and adding keeps the result positive. Applying the same argument to the negatives gives the analogous statement below the axis.
-/

theorem same_half (u v t : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (hk : t < 1) : 0 < (1-t)*u + t*v :=
  add_pos (mul_pos (sub_pos.mpr hk) hu) (mul_pos ht hv)

/-!
Exercise 7.3. The sign test for Pasch. Suppose the first two vertex heights satisfy u < 0 < v and the third height w is nonzero. Show that exactly one of uw and vw is negative and the other is positive.

Hint. Separate the possibilities w < 0 and w > 0 before multiplying inequalities.

Solution. If w is positive, only the side from u to w changes sign. If w is negative, only the side from w to v changes sign. The crossing and same-side lemmas turn this sign test into the segment interpretation for an affine height.
-/

theorem pasch_sign (u v w : ℝ) (hu : u < 0) (hv : 0 < v) (hw : w ≠ 0) :
    (u*w < 0 ∧ 0 < v*w) ∨ (0 < u*w ∧ v*w < 0) := by
  rcases hw.lt_or_gt with h | h
  · exact Or.inr ⟨mul_pos_of_neg_of_neg hu h, mul_neg_of_pos_of_neg hv h⟩
  · exact Or.inl ⟨mul_neg_of_neg_of_pos hu h, mul_pos hv h⟩

/-!
### §8 · Congruence and the transport of lengths

A segment may be represented by its two endpoints, by a subset of a line or by an abstract object. The congruence rule C2 uses only the last viewpoint. It assumes reflexivity and says that two objects congruent to a common first object are congruent to one another. We examine its logical content, then test the transport and addition rules in real coordinates.

Theorem 8.1. One relation, three laws. Suppose R on any type is reflexive and R a b together with R a c implies R b c. Then R is an equivalence relation.

Proof. Apply the common-first-object rule to R a b and R a a. This gives R b a, proving symmetry. To combine R a b and R b c, reverse the first relation and use the rule with b as the common first object.
-/

theorem common_first {S : Type*} (R : S → S → Prop) (hr : ∀ a, R a a)
    (h : ∀ a b c, R a b → R a c → R b c) : Equivalence R := by
  have hs : ∀ a b, R a b → R b a := fun a b hab => h a b a hab (hr a)
  exact ⟨hr, fun {a b} => hs a b,
    fun {a b c} hab hbc => h b a c (hs a b hab) hbc⟩

/-!
Example 8.2. Transport along a ray. From a point c on the real axis, lay off a length r ≥ 0 along the increasing ray. Prove there is exactly one d ≥ c satisfying (d − c)² = r².

Solution. Take d = c + r. The ray condition follows from r ≥ 0. For uniqueness any candidate has d − c nonnegative. Hence equality of squares is equality of these nonnegative lengths, giving d = c + r again.
-/

theorem lay_off (c r : ℝ) (hr : 0 ≤ r) :
    ∃! d : ℝ, c ≤ d ∧ (d-c)^2 = r^2 := by
  refine ⟨c+r, ⟨by linarith, by ring⟩, ?_⟩
  intro d hd
  have h := (sq_eq_sq₀ (sub_nonneg.mpr hd.1) hr).mp hd.2
  linarith

/-!
Exercise 8.3. Adding two measured pieces. On the real line assume a ≤ b ≤ c and x ≤ y ≤ z. If the two corresponding adjacent pieces have equal squared lengths, prove equality of the total lengths c − a and z − x.

Hint. Use the order assumptions to recover unsquared differences before adding.

Solution. The order assumptions make all four differences nonnegative. Extract each equality before adding. The intermediate coordinates b and y cancel. Squared lengths themselves would usually fail to add because of their mixed product.
-/

theorem add_pieces (a b c x y z : ℝ) (ab : a ≤ b) (bc : b ≤ c)
    (xy : x ≤ y) (yz : y ≤ z) (h : (b-a)^2 = (y-x)^2)
    (k : (c-b)^2 = (z-y)^2) : c-a = z-x := by
  have e := (sq_eq_sq₀ (sub_nonneg.mpr ab) (sub_nonneg.mpr xy)).mp h
  have f := (sq_eq_sq₀ (sub_nonneg.mpr bc) (sub_nonneg.mpr yz)).mp k
  linarith

/-!
### §9 · How angles interact with lengths

For two unit direction vectors in the real plane the dot product records the cosine of their angle. Giving the cosine determines a direction on a specified side of a fixed ray. We first work above the positive horizontal ray. Then we change the length rule while retaining ordinary right angles. The experiment reveals why the compatibility of segments and angles in Hilbert’s SAS axiom C6 matters.

Lemma 9.1. The upper unit semicircle. For a real c strictly between −1 and 1 there is exactly one positive y with c² + y² = 1.

Proof. The product (1 − c)(1 + c) is strictly positive and equals 1 − c². Its positive square root gives the desired y. Two candidates with the same square coincide because both are positive. At the excluded endpoints the only solution has y = 0.
-/

theorem unit_direction (c : ℝ) (hl : -1 < c) (hu : c < 1) :
    ∃! y : ℝ, 0 < y ∧ c^2 + y^2 = 1 := by
  have hp : 0 < 1-c^2 := by
    nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 1+c by linarith)]
  have hs := Real.sq_sqrt hp.le
  refine ⟨√(1-c^2), ⟨Real.sqrt_pos.mpr hp, by linarith⟩, ?_⟩
  intro y hy
  exact (sq_eq_sq₀ hy.1.le (Real.sqrt_nonneg _)).mp (by linarith [hy.2])

/-!
Theorem 9.2. A side determined by two arms and their product. For two pairs of vectors u, v and w, z with matching squared lengths and matching dot products, the squared lengths connecting their tips agree.

Proof. The square on the connecting side is the sum of the two squared lengths less twice the dot product. All three terms agree. For nonzero arms of equal corresponding lengths, matching the dot products is the analytic form of matching the included angles.
-/

theorem side_from_data (u v w z : Pt) (hu : dot u u = dot w w)
    (hv : dot v v = dot z z) (ha : dot u v = dot w z) :
    d2 u v = d2 w z := by
  unfold dot at *
  unfold d2
  linarith

/-!
Definition 9.3. The taxicab length. For a displacement u, let taxi u be the sum of the absolute values of its two coordinates.

Reading note. This is the distance traveled by moving horizontally through the required displacement and then vertically. Directions along the axes agree with the usual Euclidean rule, whereas diagonal directions generally give different lengths.
-/

def taxi (u : Pt) : ℝ := |u.1| + |u.2|

/-!
Exercise 9.4. Two taxicab triangles. Give two pairs of ordinary perpendicular vectors whose four taxicab lengths are one but whose connecting sides have distinct taxicab lengths.

Hint. Compare the two coordinate directions with a pair of half-diagonals of the unit square.

Solution. Use the two positive axis directions, then use (1/2, 1/2) and (−1/2, 1/2). Each pair has dot product zero. The first connecting displacement has two coordinates of absolute value one. The second displacement is purely horizontal with length one.
-/

theorem taxi_failure :
    ∃ u v w z : Pt, taxi u = 1 ∧ taxi v = 1 ∧ taxi w = 1 ∧ taxi z = 1 ∧
      dot u v = 0 ∧ dot w z = 0 ∧ taxi (u-v) ≠ taxi (w-z) := by
  refine ⟨(1,0), (0,1), (1/2,1/2), (-1/2,1/2), ?_⟩
  norm_num [taxi, dot]

/-!
### §10 · A triangle read in reverse

Hilbert planes use incidence, betweenness, and the six congruence axioms. The parallel postulate is separate. To see the power of one congruence rule, compare a triangle with itself after interchanging two vertices. We first work with abstract labels for side and angle classes. Later we derive a side-side-side calculation in real coordinates. These arguments use different assumptions, which are visible in their statements.

Theorem 10.1. The base angles of an isosceles triangle. Fix a vertex and encode each arm b by a side label s b. Write a b c for the included angle label and f b c for the angle at the tip of b. Assume that a is symmetric and matching arm labels and included angles force matching first tip angles. If s b = s c, then f b c = f c b.

Proof. Compare the ordered pair (b, c) with (c, b). The two equalities of arm labels are the given equality and its reverse. Symmetry supplies the included angle. Apply the stated part of SAS. This abstract argument uses only the supplied comparison rule on the chosen domain.
-/

theorem base_angles {B S T : Type*} (s : B → S) (a f : B → B → T)
    (sym : ∀ b c, a b c = a c b)
    (sas : ∀ b c d e, s b = s d → s c = s e →
      a b c = a d e → f b c = f d e)
    (b c : B) (h : s b = s c) : f b c = f c b :=
  sas b c c b h h.symm (sym b c)

/-!
Lemma 10.2. Three squared lengths recover an inner product. For any three points A, B and C, twice the dot product at A is AB² + AC² − BC².

Proof. Expand the square of the difference of the two vectors from A. The individual squares cancel the two positive terms on the right, leaving twice the sum of the coordinate products. This rearranges the cross-term identity from §1.
-/

theorem polar (A B C : Pt) :
    2 * dot (B-A) (C-A) = d2 A B + d2 A C - d2 B C := by
  simp only [dot, d2, Prod.fst_sub, Prod.snd_sub]
  ring

/-!
Exercise 10.3. Side-side-side in coordinates. Suppose triangles ABC and DEF have matching squared side lengths in the order AB, AC, BC and DE, DF, EF. Show equality of the dot products at A and D.

Hint. Subtract the two cross-term identities for the opposite sides.

Solution. Apply the preceding formula at A and D. Substitution of the three length equalities identifies their right sides. Cancel two to obtain the desired equality. For nonzero sides, dividing by the product of the two arm lengths would also identify the cosines.
-/

theorem sss_product (A B C D E F : Pt) (h : d2 A B = d2 D E)
    (k : d2 A C = d2 D F) (l : d2 B C = d2 E F) :
    dot (B-A) (C-A) = dot (E-D) (F-D) := by
  linarith [polar A B C, polar D E F]

/-!
### §11 · Circles and a horizontal line

A line can pass through a circle, just touch it or miss it altogether. To distinguish these three outcomes, place the center at the origin and use the horizontal line of height b. The equation for a point (x, b) is x² + b² = r². This treatment uses square roots in the real numbers. Their existence is an important assumption when comparing different geometric models.

Theorem 11.1. The intersection criterion. For real b and r, there is some x with x² + b² = r² if and only if b² ≤ r². For a circle the radius is taken positive.

Proof. Any intersection gives r² − b² = x² ≥ 0. Conversely, when b² ≤ r² the nonnegative square root of the difference is defined and its square equals the difference. This supplies an explicit point of intersection.
-/

theorem hit (b r : ℝ) : (∃ x : ℝ, x^2 + b^2 = r^2) ↔ b^2 ≤ r^2 := by
  constructor
  · rintro ⟨x, hx⟩
    linarith [sq_nonneg x]
  · intro h
    exact ⟨√(r^2-b^2), by linarith [Real.sq_sqrt (sub_nonneg.mpr h)]⟩

/-!
Example 11.2. The tangent case. When b² = r² the line of height b has exactly one solution, x = 0.

Solution. Substitution shows that x = 0 is a solution. Subtracting b² from the equation for an arbitrary solution leaves x² = 0. A real number whose square is zero must vanish.
-/

theorem just_touches (b r : ℝ) (hb : b^2 = r^2) :
    ∃! x : ℝ, x^2 + b^2 = r^2 := by
  refine ⟨0, by simpa using hb, ?_⟩
  intro x hx
  exact sq_eq_zero_iff.mp (by linarith : x^2 = 0)

/-!
Exercise 11.3. Both secant points and no others. If b² < r², find a positive a such that the complete set of solutions on the horizontal line consists of a and −a.

Hint. Isolate the horizontal square and use the sign of the radicand.

Solution. Set a = √(r² − b²), which is positive. The circle equation becomes x² = a². The factorization (x − a)(x + a) = 0 forces one of the two signs, and substitution verifies each. Positivity distinguishes them.
-/

theorem secant (b r : ℝ) (h : b^2 < r^2) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, x^2 + b^2 = r^2 ↔ x = a ∨ x = -a := by
  have hp := sub_pos.mpr h
  refine ⟨√(r^2-b^2), Real.sqrt_pos.mpr hp, ?_⟩
  intro x
  rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hp.le]
  constructor <;> intro hx <;> linarith

/-!
### §12 · Playfair’s axiom as a transitivity law

In this chapter a line is parallel to itself. For distinct lines parallelism means the absence of a common point. Playfair’s axiom P says that through a specified point at most one line is parallel to a specified line. With this definition we can prove its equivalence to transitivity of parallelism using only incidence language. We close by supplying a circumcenter in Cartesian coordinates.

Definition 12.1. Parallel lines. For an incidence predicate I, lines l and m are parallel when they coincide or every point on l lies outside m.

Reading note. The first alternative deliberately includes the case of equal lines. Without that alternative, symmetry and transitivity would force a contradiction for any pair of distinct disjoint lines.
-/

def Par {P L : Type*} (I : P → L → Prop) (l m : L) : Prop :=
  l = m ∨ ∀ p, I p l → ¬ I p m

/-!
Lemma 12.2. Symmetry. For any incidence predicate, if l is parallel to m then m is parallel to l.

Proof. Reverse equality in the first case. In the disjoint case a point common to m and l would also be common to l and m. Exchanging the two incidence hypotheses produces the contradiction.
-/

theorem par_symm {P L : Type*} {I : P → L → Prop} {l m : L}
    (h : Par I l m) : Par I m l := by
  rcases h with e | d
  · exact Or.inl e.symm
  · exact Or.inr fun p pm pl => d p pl pm

/-!
Theorem 12.3. When parallelism is transitive. For any incidence predicate I, Playfair’s at-most-one condition holds if and only if parallelism is transitive.

Proof. If l and n are parallel to m, a common point forces l = n by Playfair. Thus they coincide or are disjoint. Conversely, transitivity and symmetry make any two parallels to m parallel to one another. If both contain a given point, the disjoint case is impossible.
-/

theorem playfair {P L : Type*} (I : P → L → Prop) :
    (∀ p l m n, I p l → I p n → Par I l m → Par I n m → l = n) ↔
    (∀ l m n, Par I l m → Par I m n → Par I l n) := by
  constructor
  · intro h l m n lm mn
    by_cases e : l = n
    · exact Or.inl e
    · exact Or.inr fun p pl pn => e (h p l m n pl pn lm (par_symm mn))
  · intro h p l m n pl pn lm nm
    exact (h l m n lm (par_symm nm)).resolve_right fun d => d p pl pn

/-!
Exercise 12.4. Locating the circumcenter. Take A = (0, 0), B = (1, 0), C = (u, v) with v nonzero. Find a point O equidistant from A, B and C.

Hint. The first two vertices force the center onto x = 1/2.

Solution. The first two points require O to have horizontal coordinate 1/2. With O = (1/2, y), subtraction of the squared distances to A and C gives 2vy = u² + v² − u. Divide by 2v. Substitution verifies both required equalities, with no restriction on the sign of v.
-/

theorem circumcenter (u v : ℝ) (hv : v ≠ 0) :
    ∃ O : Pt, d2 O (0,0) = d2 O (1,0) ∧ d2 O (0,0) = d2 O (u,v) := by
  refine ⟨(1/2, (u^2+v^2-u)/(2*v)), ?_, ?_⟩
  · simp only [d2]
    ring
  · simp only [d2]
    field_simp
    ring

end Geo.C02

/-!
## 3. Planes over fields

[Read chapter 3](books/Geometry.pdf#page=23)

Prerequisites. Linear equations and the coordinate products of §1.

Which properties of the number system does a drawing use? Solving two linear equations works over any field with a nonzero determinant. Crossing a line needs an order. Transporting a diagonal to an axis can require a square root that the field does not contain.

Workshop. Try to move a diagonal of the unit square onto a rational axis. Locate the first step that would leave the field in Exercise 16.4.

Scope. A field permits division by nonzero scalars. Order, square roots and the Archimedean property are separate hypotheses.
-/

namespace Geo.C03

/-!
### §13 · Three altitudes, two equations

Put a triangle anywhere in the real Cartesian plane. An altitude consists of the points H for which the displacement from one vertex to H is perpendicular to the opposite side. Dot products express this even when the side is vertical. We will solve two equations, then explain why the third costs no further work.

Lemma 13.1. Two independent tests. Let u and v be real plane vectors with nonzero determinant. For any real r and s there is exactly one point H with u · H = r and v · H = s.

Proof. Multiply the first equation by the second coordinate of v and subtract the second times the second coordinate of u. This leaves det(u,v) times the first unknown. Eliminating the first unknown similarly gives the other coordinate. Division is valid by hypothesis. Substitution verifies both equations, and the same elimination forces every solution to have these coordinates.
-/

theorem solve (u v : Pt) (r s : ℝ) (h : det u v ≠ 0) :
    ∃! H : Pt, dot u H = r ∧ dot v H = s := by
  refine ⟨((r*v.2 - s*u.2) / det u v,
           (s*u.1 - r*v.1) / det u v), ?_, ?_⟩
  · constructor <;> simp only [dot] <;> field_simp <;>
      unfold det <;> ring
  · rintro H ⟨h₁, h₂⟩
    unfold dot at h₁ h₂
    apply Prod.ext
    · apply (eq_div_iff h).mpr
      unfold det
      linear_combination v.2 * h₁ - u.2 * h₂
    · apply (eq_div_iff h).mpr
      unfold det
      linear_combination u.1 * h₂ - v.1 * h₁

/-!
Lemma 13.2. The redundant equation. For arbitrary real points A, B, C and H, the three cyclic dot products of a side vector with the displacement from the opposite vertex to H sum to zero.

Proof. In the first coordinate, each occurrence of H cancels because the three directed side components sum to zero. The remaining cross terms cancel in pairs. Apply the same argument to the second coordinate and add.
-/

theorem altitude_sum (A B C H : Pt) :
    dot (B-A) (H-C) + dot (C-B) (H-A) + dot (A-C) (H-B) = 0 := by
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  ring

/-!
Theorem 13.3. Existence and uniqueness of the orthocenter. Every real triangle ABC of nonzero signed area has exactly one point H on all three altitudes.

Proof. Use the normals B − A and C − A. Their determinant is twice the signed area and hence nonzero. The lemma on two tests fixes a unique H on the altitudes through C and B. Reversing the second normal only changes a sign. The cyclic sum forces the altitude through A. Any common point must already solve the original two tests.
-/

theorem orthocenter (A B C : Pt) (h : area2 A B C ≠ 0) :
    ∃! H : Pt, dot (B-A) (H-C) = 0 ∧ dot (C-A) (H-B) = 0 ∧
      dot (C-B) (H-A) = 0 := by
  have move (u H X : Pt) : dot u (H-X) = 0 ↔ dot u H = dot u X := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro he <;> linarith
  obtain ⟨H, ⟨h₁, h₂⟩, hu⟩ :=
    solve (B-A) (C-A) (dot (B-A) C) (dot (C-A) B) h
  have ha := (move _ _ _).mpr h₁
  have hb := (move _ _ _).mpr h₂
  refine ⟨H, ⟨ha, hb, ?_⟩, ?_⟩
  · have hs := altitude_sum A B C H
    rw [ha] at hs
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hs hb ⊢
    linarith
  · rintro P ⟨h₃, h₄, _⟩
    exact hu P ⟨(move _ _ _).mp h₃, (move _ _ _).mp h₄⟩

/-!
Exercise 13.4. Locate a center outside the triangle. For real a, b and c with b positive, verify the altitude equations at H = (0, −ac/b) for vertices (a,0), (0,b) and (c,0). Show H lies below the horizontal axis if ac is positive.

Hint. Write the unknown height as k. Which linear equation does a horizontal coordinate contribute?

Solution. The base is horizontal, so the altitude through the upper vertex is vertical. The other dot products reduce, up to sign, to ac + b times the height of H. Substitution gives zero. Since b and ac are positive, the height is negative. The equations remain valid even if the two base vertices coincide, when uniqueness need not hold.
-/

theorem outside (a b c : ℝ) (hb : 0 < b) :
    let A : Pt := (a, 0)
    let B : Pt := (0, b)
    let C : Pt := (c, 0)
    let H : Pt := (0, -(a*c)/b)
    dot (B-A) (H-C) = 0 ∧ dot (C-A) (H-B) = 0 ∧
    dot (C-B) (H-A) = 0 ∧ (0 < a*c → H.2 < 0) := by
  dsimp only [dot, Prod.fst_sub, Prod.snd_sub]
  refine ⟨?_, ?_, ?_, fun hac => div_neg_of_neg_of_pos (neg_neg_of_pos hac) hb⟩
  all_goals field_simp; ring

/-!
### §14 · Incidence over an arbitrary field

Many coordinate arguments only need field arithmetic. Here K can even be finite. Represent a nonvertical line by the pair (m,b) in y = mx + b. This makes equality of lines easy to check by comparing coefficients. A vertical line has equation x = c and requires a separate case.

Theorem 14.1. Two points determine a graph. Over a field K two points with distinct first coordinates lie on exactly one graph y = mx + b.

Proof. Subtract the equations at the two points. The difference of their first coordinates is nonzero, so division fixes m. Either equation then fixes b. Take the proposed slope and intercept from this calculation and substitute them back to establish existence as well.
-/

theorem graph_line {K : Type*} [Field K] (x y u v : K) (h : x ≠ u) :
    ∃! L : K × K, y = L.1*x + L.2 ∧ v = L.1*u + L.2 := by
  have hn := sub_ne_zero.mpr h
  let m := (y-v)/(x-u)
  have he : m*(x-u) = y-v := div_mul_cancel₀ _ hn
  refine ⟨(m, y-m*x), ⟨by dsimp; ring, ?_⟩, ?_⟩
  · change v = m*u + (y-m*x)
    linear_combination he
  · rintro ⟨p,q⟩ ⟨hy,hv⟩
    dsimp only at hy hv
    have hp : p = m := by
      apply (eq_div_iff hn).mpr
      linear_combination hv - hy
    subst p
    exact Prod.ext rfl (by dsimp only; linear_combination -hy)

/-!
Lemma 14.2. A vertical line cannot be a graph. For any field K and fixed c, no graph y = mx + b passes through both (c,0) and (c,1).

Proof. The two ordinate equations have identical right sides. If both were true then 0 = 1, which is impossible in a field. In particular a pair of distinct points with the same abscissa needs the vertical case.
-/

theorem vertical {K : Type*} [Field K] (c m b : K) :
    ¬ (0 = m*c+b ∧ 1 = m*c+b) := by
  rintro ⟨h₀, h₁⟩
  exact zero_ne_one (h₀.trans h₁.symm)

/-!
Exercise 14.3. When do graphs intersect? For m, n, b and c in any field, suppose m ≠ n. Prove that the graphs with coefficients (m,b) and (n,c) agree at exactly one abscissa.

Hint. Move both slope terms to the same side before dividing.

Solution. Collect the x terms on one side to obtain (m − n)x = c − b. The slope difference can be cancelled. Conversely, multiplying the proposed quotient by m − n and rearranging gives equality of the two graph values.
-/

theorem meet_graphs {K : Type*} [Field K] (m n b c : K) (h : m ≠ n) :
    ∃! x : K, m*x + b = n*x + c := by
  have hn := sub_ne_zero.mpr h
  refine ⟨(c-b)/(m-n), ?_, ?_⟩
  · field_simp
    ring
  · intro x hx
    apply (eq_div_iff hn).mpr
    linear_combination hx

/-!
Exercise 14.4. Pappus on two parallel lines. Over a field K put A, B, C at abscissas a, b, c on y = u and A′, B′, C′ at a′, b′, c′ on y = v, with u ≠ v. Suppose AC′ is parallel to CA′ and BC′ to CB′. Show that AB′ is parallel to BA′.

Hint. Factor the common vertical separation from each determinant.

Solution. Direct every crossing segment from the first line to the second. Its vertical displacement is v − u. Because this is nonzero, a vanishing determinant of two displacements forces their horizontal components to agree. The first two parallelisms therefore give c′ − a = a′ − c and c′ − b = b′ − c. Subtract to obtain b′ − a = a′ − b, which makes the last determinant zero.
-/

theorem pappus_parallel {K : Type*} [Field K]
    (a b c a' b' c' u v : K) (h : u ≠ v)
    (h₁ : (c'-a)*(v-u) - (a'-c)*(v-u) = 0)
    (h₂ : (c'-b)*(v-u) - (b'-c)*(v-u) = 0) :
    (b'-a)*(v-u) - (a'-b)*(v-u) = 0 := by
  have hn := sub_ne_zero.mpr h.symm
  have p := mul_right_cancel₀ hn (sub_eq_zero.mp h₁)
  have q := mul_right_cancel₀ hn (sub_eq_zero.mp h₂)
  have e : b'-a = a'-b := by linear_combination p - q
  rw [e, sub_self]

/-!
### §15 · Order and crossings

Give the field K a total order compatible with addition and multiplication. On a nonvertical line, betweenness is read from the x coordinates, and on a vertical one from the y coordinates. To see the role of order in Pasch’s axiom, work in coordinates where the cutting line is x = 0. First locate the meeting point on one edge, then decide which other edge must cross.

Lemma 15.1. A parameter inside the edge. In an ordered field assume a < 0 < b. There is a parameter t strictly between zero and one with (1 − t)a + tb = 0.

Proof. Solving for t gives −a/(b − a). The denominator is positive and the numerator is positive but smaller than the denominator. This proves both inequalities. Substitution then gives zero, so the interpolated point really is on the cutting line.
-/

theorem edge_parameter {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : a < 0) (hb : 0 < b) :
    ∃ t : K, 0 < t ∧ t < 1 ∧ (1-t)*a + t*b = 0 := by
  have hd : 0 < b-a := sub_pos.mpr (ha.trans hb)
  refine ⟨-a/(b-a), div_pos (neg_pos.mpr ha) hd, ?_, ?_⟩
  · rw [div_lt_one hd]
    linarith
  · field_simp
    ring

/-!
Theorem 15.2. Pasch’s sign calculation. Write a, b and c for the abscissas of three vertices over an ordered field. If a < 0 < b and c ≠ 0, exactly one of ac and bc is negative and the other is positive.

Proof. A negative c reverses the signs of both a and b. A positive c preserves them. These are all the cases, since the third vertex is off the cutting line. Opposite signs on an edge give an interior crossing by the preceding calculation.
-/

theorem pasch_sign {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b c : K) (ha : a < 0) (hb : 0 < b)
    (hc : c ≠ 0) :
    (a*c < 0 ∧ 0 < b*c) ∨ (0 < a*c ∧ b*c < 0) := by
  rcases lt_or_gt_of_ne hc with hn | hp
  · exact Or.inr ⟨mul_pos_of_neg_of_neg ha hn, mul_neg_of_pos_of_neg hb hn⟩
  · exact Or.inl ⟨mul_neg_of_neg_of_pos ha hp, mul_pos hb hp⟩

/-!
Exercise 15.3. The sign of a reciprocal. Show that in any ordered field the inverse of a positive element is positive.

Hint. Multiply a proposed sign inequality by the positive original element.

Solution. If the inverse were zero or negative, its product with the given positive element would be nonpositive. This product is one, a contradiction. Lean packages the sign rule and its converse in the equivalence inv\_pos.
-/

theorem reciprocal {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a : K) (ha : 0 < a) : 0 < a⁻¹ := by
  exact inv_pos.mpr ha

/-!
Exercise 15.4. Count all square roots. A positive element a of an ordered field has a square root b. Find a positive root r and show that the full set of roots consists of r and −r, with −r negative.

Hint. Choose the absolute value of the given root, then factor a difference of squares.

Solution. Since b² = a > 0, b cannot vanish. Set r equal to the absolute value of b. It has the same square and is positive. Factoring x² − r² gives (x − r)(x + r). A field has no zero divisors, so the factors give precisely the two claimed roots.
-/

theorem both_roots {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b : K) (ha : 0 < a) (hb : b^2 = a) :
    ∃ r : K, 0 < r ∧ -r < 0 ∧ ∀ x : K, x^2 = a ↔ x = r ∨ x = -r := by
  have hn : b ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0)] at hb
    exact ha.ne hb
  have h := abs_pos.mpr hn
  refine ⟨|b|, h, neg_neg_of_pos h, fun x => ?_⟩
  rw [← hb, ← sq_abs b, sq_eq_sq_iff_eq_or_eq_neg]

/-!
### §16 · Can a segment be laid on an axis?

Squared distances make sense over an ordered field even when lengths escape it. A segment with displacement (a,b) can be transferred to the horizontal axis precisely when a² + b² is a square. If one root exists, taking its absolute value gives the nonnegative length.

Definition 16.1. The Pythagorean condition. A field K satisfies our Pythagorean condition when 1 + x² has a square root in K for each x in K.

Reading note. Choosing a unit horizontal displacement singles out this one family of sums of squares. The next calculation shows why the unit condition captures every displacement. No choice of a particular square root is needed.
-/

def Pythagorean (K : Type*) [Field K] : Prop :=
  ∀ x : K, ∃ y : K, y^2 = 1 + x^2

/-!
Theorem 16.2. From one family to all sums of two squares. Over every field K, the Pythagorean condition is equivalent to the assertion that every sum a² + b² has a square root in K.

Proof. If a vanishes, use b. Otherwise divide through by a² and choose y with y² = 1 + (b/a)². Then ay has the required square. In the converse direction take a = 1 and b = x. The equivalence itself needs no order.
-/

theorem square_sum_iff {K : Type*} [Field K] :
    Pythagorean K ↔ ∀ a b : K, ∃ z : K, z^2 = a^2 + b^2 := by
  constructor
  · intro h a b
    by_cases ha : a = 0
    · exact ⟨b, by simp [ha]⟩
    obtain ⟨y, hy⟩ := h (b/a)
    refine ⟨a*y, ?_⟩
    rw [mul_pow, hy]
    field_simp
  · intro h x
    simpa using h 1 x

/-!
Example 16.3. The real plane passes the test. The real field is Pythagorean.

Solution. For every real x, the sum 1 + x² is at least one, so its real square root squares back to the original number. This nonnegativity check matters because the square root function in Lean is total.
-/

theorem real_pythagorean : Pythagorean ℝ := by
  intro x
  exact ⟨Real.sqrt (1+x^2), Real.sq_sqrt (by positivity)⟩

/-!
Exercise 16.4. The missing rational diagonal. Prove that the rational field fails the Pythagorean condition. Use the displacement (1,1) of a unit square.

Hint. What length would the horizontal copy of the diagonal have to represent?

Solution. A rational witness would have square two. Embed it into the reals and take its absolute value, obtaining √2. Its absolute value is still rational, contradicting the irrationality of √2. Thus two rational endpoints can determine a segment whose length cannot be transferred to the rational axis.
-/

theorem rational_failure : ¬ Pythagorean ℚ := by
  intro h
  obtain ⟨q,hq⟩ := h 1
  norm_num at hq
  have he : (q : ℝ)^2 = 2 := by exact_mod_cast hq
  apply irrational_sqrt_two.ne_rat |q|
  rw [← he, Real.sqrt_sq_eq_abs, Rat.cast_abs]

/-!
### §17 · Rotations and the third side

A coordinate formula acquires geometric meaning when we check what it preserves. We will verify that a real rotation is bijective and preserves squared distances, as required for a rigid motion. Then we give an analytic form of side–angle–side using the dot product. For fixed nonzero adjacent lengths this product records the cosine of the included angle, multiplied by those lengths.

Definition 17.1. A rotation candidate. For real c and s send (x,y) to (cx − sy, sx + cy). Call this map spin. We impose c² + s² = 1 when using it as a rotation.

Reading note. The first coordinate vector moves to (c,s), and the second to (−s,c). These images are perpendicular and equally long. Keeping the formula available for arbitrary c and s lets us see exactly where the unit condition enters.
-/

def spin (c s : ℝ) (P : Pt) : Pt :=
  (c*P.1 - s*P.2, s*P.1 + c*P.2)

/-!
Lemma 17.2. Scale factor of the map. For arbitrary real c and s, applying spin to both endpoints multiplies squared distance by c² + s².

Proof. Write the coordinate differences as x and y. Expand (cx − sy)² + (sx + cy)². The mixed terms are opposite, leaving (c² + s²)x² + (c² + s²)y². Factoring gives the stated scale factor.
-/

theorem spin_scale (c s : ℝ) (A B : Pt) :
    d2 (spin c s A) (spin c s B) = (c^2+s^2)*d2 A B := by
  simp only [d2, spin]
  ring

/-!
Theorem 17.3. A bijective distance map. If c² + s² = 1 in the real numbers, then spin is bijective and preserves every squared distance.

Proof. Replace s by −s to obtain the inverse. In either order the composition multiplies both coordinates by c² + s², which equals one. A left inverse gives injectivity and a right inverse gives surjectivity. The scale formula now proves distance preservation.
-/

theorem spin_isometry (c s : ℝ) (h : c^2+s^2 = 1) :
    Function.Bijective (spin c s) ∧
    ∀ A B : Pt, d2 (spin c s A) (spin c s B) = d2 A B := by
  have inv (t : ℝ) (ht : c^2+t^2 = 1) (A : Pt) :
      spin c (-t) (spin c t A) = A := by
    apply Prod.ext <;> simp only [spin]
    · linear_combination A.1 * ht
    · linear_combination A.2 * ht
  refine ⟨⟨Function.LeftInverse.injective (inv s h), ?_⟩, ?_⟩
  · intro P
    refine ⟨spin c (-s) P, ?_⟩
    simpa only [neg_neg] using inv (-s) (by simpa using h) P
  · intro A B
    rw [spin_scale, h, one_mul]

/-!
Exercise 17.4. Side–angle–side in dot products. Two triangles with a vertex at the origin have other vertices u,v and p,q in the real plane. Suppose the corresponding squared lengths from the origin agree and u · v = p · q. Prove equality of the remaining squared lengths.

Hint. Expand each third side as a difference of position vectors.

Solution. Expand the square of the difference of the vectors. It is the sum of their squared lengths minus twice their dot product. Those three quantities agree by assumption. This computation even covers zero vectors, for which a geometric angle may be undefined.
-/

theorem sas_dot (u v p q : Pt) (hu : d2 u 0 = d2 p 0)
    (hv : d2 v 0 = d2 q 0) (ha : dot u v = dot p q) :
    d2 u v = d2 p q := by
  simp only [d2, Prod.fst_zero, Prod.snd_zero, sub_zero, dot] at hu hv ha ⊢
  linear_combination hu + hv - 2*ha

/-!
### §18 · Beyond every finite scale

An ordered field is Archimedean if its natural numbers exceed every prescribed element. When this fails, a positive length can remain below the unit even after any finite number of copies. To see the geometric consequence, restrict the plane to points whose coordinates are bounded by integers. Two lines may then lose their only intersection.

Definition 18.1. A positive infinitesimal. In an ordered field K, call e a positive infinitesimal when e > 0 and ne < 1 for every natural number n.

Reading note. For n positive, dividing by n gives e < 1/n. The extra case n = 0 is automatic. This is the positive part of the symmetric definition on p. 159, with multiplication used to avoid zero denominators.
-/

def Tiny {K : Type*} [Field K] [LinearOrder K] (e : K) : Prop :=
  0 < e ∧ ∀ n : ℕ, (n : K)*e < 1

/-!
Theorem 18.2. When infinitesimals exist. An ordered field is non-Archimedean if and only if it has a positive infinitesimal.

Proof. Failure of the Archimedean property supplies an element M strictly larger than every natural number. Its reciprocal e is positive, and n < M gives ne < 1. Conversely, an infinitesimal e makes every n smaller than 1/e. The natural numbers cannot be cofinal in the field.
-/

theorem nonarch_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    ¬ Archimedean K ↔ ∃ e : K, Tiny e := by
  rw [archimedean_iff_nat_le]
  constructor
  · intro h
    push Not at h
    obtain ⟨M, hM⟩ := h
    have hm : 0 < M := by simpa using hM 0
    refine ⟨1/M, one_div_pos.mpr hm, fun n => ?_⟩
    rw [← mul_div_assoc, mul_one, div_lt_one hm]
    exact hM n
  · rintro ⟨e, he, ht⟩ h
    obtain ⟨n, hn⟩ := h (1/e)
    exact (not_lt.mpr ((div_le_iff₀ he).mp hn)) (ht n)

/-!
Example 18.3. No such real length. No positive real number is an infinitesimal.

Solution. The real numbers form an Archimedean field. A purported positive infinitesimal would contradict that instance by the backward direction of the equivalence. In concrete terms, choose a natural number at least as large as the reciprocal of the length.
-/

theorem no_tiny_real (e : ℝ) : ¬ Tiny e := by
  intro he
  exact nonarch_iff.mpr ⟨e, he⟩ inferInstance

/-!
Exercise 18.4. A lost intersection. Suppose e is a positive infinitesimal. Show that y = ex stays below y = 1 whenever x is bounded above by a natural number. Yet this graph passes through (0,0) and differs from the horizontal axis at x = 1.

Hint. Find the intersection in the full field first and compare its abscissa with an arbitrary natural bound.

Solution. If x ≤ n, multiply by e > 0 to obtain ex ≤ en < 1. At zero the ordinate is zero, while at one it is e > 0. Thus the horizontal axis and this sloping graph give distinct lines through the origin avoiding y = 1 in the bounded part of the plane.
-/

theorem lost_intersection {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (e : K) (he : Tiny e) :
    (∀ x : K, (∃ n : ℕ, x ≤ (n : K)) → e*x < 1) ∧
    e*0 = 0 ∧ e*1 ≠ 0 := by
  refine ⟨?_, mul_zero e, by rw [mul_one]; exact he.1.ne'⟩
  rintro x ⟨n,hx⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hx he.1.le).trans_lt (he.2 n)

end Geo.C03

/-!
## 4. Segment arithmetic

[Read chapter 4](books/Geometry.pdf#page=31)

Prerequisites. Determinants and noncollinearity from §13.

Fix a unit and a pair of axes. A parallel line can then encode multiplication. Two secants can encode a number independent of direction. The final section turns this invariant into a way to test an apparently harmless assumption in the radical center theorem.

Workshop. Draw the three equal circles of §21 before solving the power equations. Compare their pairwise crossings with their three axes in Exercise 21.8.

Scope. Power is squared distance minus squared radius. Only noncollinear centers guarantee a unique radical center.
-/

namespace Geo.C04

/-!
### §19 · A unit segment and a product

What does a product of two lengths look like on a drawing? Choose a unit on the horizontal axis. Join (1,0) to (0,b), then draw a parallel through (a,0). Read its vertical intercept as a signed length. We work inside the real plane, so this construction interprets the field operations geometrically. Deriving a field from an abstract plane would require a separate representation theorem.

Lemma 19.1. The intercept equation. For real a, b and y, the vectors (−1,b) and (−a,y) have zero determinant exactly when y = ab.

Proof. The determinant is (−1)y − b(−a), which reduces to ab − y. Its vanishing determines just one value of y. Using vectors avoids division by a and keeps the collapsed case a = 0 meaningful.
-/

theorem intercept (a b y : ℝ) :
    det (-1, b) (-a, y) = 0 ↔ y = a*b := by
  simp only [det]
  constructor <;> intro h <;> linarith

/-!
Theorem 19.2. Adding two intercepts. If two parallel constructions with the same b give heights y and z at horizontal inputs a and c, the construction at a + c gives y + z.

Proof. Use the intercept equation twice to replace y and z by ab and cb. Their sum is (a + c)b by distributivity in ℝ. Apply the equation backwards to turn the answer into a determinant condition.
-/

theorem add_intercepts (a b c y z : ℝ)
    (h : det (-1,b) (-a,y) = 0) (k : det (-1,b) (-c,z) = 0) :
    det (-1,b) (-(a+c),y+z) = 0 := by
  rw [intercept] at h k ⊢
  rw [h, k, add_mul]

/-!
Example 19.3. A fractional intercept. At horizontal input 3/2 and vertical reference 4/3 the height is 2. Verify the determinant exactly.

Solution. The two fractions are exact real expressions. Their product is 12/6, so the criterion above gives the required zero without rounding either coordinate.
-/

theorem fractional_intercept :
    det (-1, 4/3) (-(3/2), 2) = 0 := by
  rw [intercept]
  norm_num

/-!
Exercise 19.4. Moving the unit mark. Move the horizontal reference to u ≠ 0. Determine all y for which (−u,b) and (−a,y) have vanishing determinant.

Hint. Expand the determinant before using the assumption on u.

Solution. Expanding gives uy = ab. The nonzero reference permits division and yields precisely y = ab/u. If u were zero the equation could be either impossible or independent of y, so the hypothesis controls uniqueness.
-/

theorem change_unit (u a b y : ℝ) (hu : u ≠ 0) :
    det (-u,b) (-a,y) = 0 ↔ y = a*b/u := by
  rw [eq_div_iff hu]
  simp only [det]
  constructor <;> intro h <;> linarith

/-!
### §20 · Similarity and the power of a point

A dilation multiplies every squared length by the same factor. A secant of a circle supplies a different invariant, the product of two directed distances. To see the connection, first normalize the direction of the secant to unit length. The resulting quadratic has leading coefficient one. We will use the circle with center O and squared radius s, and write its power at P as \|P − O\|² − s.

Definition 20.1. Dilation about the origin. Multiply both coordinates of P by the real factor k.

Reading note. This is the coordinate form of central scaling. A negative factor sends a point to the opposite ray. At k = 0 all points collapse to the origin.
-/

def dil (k : ℝ) (P : Pt) : Pt := (k*P.1, k*P.2)

/-!
Theorem 20.2. One scale factor for all sides. For any real k and any points A and B the squared distance between their images is k² times the original squared distance.

Proof. In each coordinate subtract the two images and factor out k. Squaring both differences gives a common multiplier k². The same proof applies to each of the three sides of any triangle.
-/

theorem scale_side (k : ℝ) (A B : Pt) :
    d2 (dil k A) (dil k B) = k^2*d2 A B := by
  unfold d2 dil
  dsimp
  ring

/-!
Lemma 20.3. A secant polynomial. If v has squared norm one, the power of P + tv equals t² + 2t times the dot product of P − O with v, plus the power at P.

Proof. Expand the two coordinate squares, collecting the terms that contain t². Their coefficient is the sum of the squares of the components of v. Setting this coefficient to one leaves the linear and constant terms stated above.
-/

theorem along_line (P O v : Pt) (s t : ℝ) (h : dot v v = 1) :
    d2 (P + dil t v) O - s =
      t^2 + 2*t*dot (P-O) v + (d2 P O - s) := by
  simp only [d2, dil, dot, Prod.fst_add, Prod.snd_add,
    Prod.fst_sub, Prod.snd_sub] at *
  linear_combination t^2*h

/-!
Lemma 20.4. Recover the constant from two roots. A monic real quadratic t² + bt + c with distinct roots x and y has c = xy.

Proof. Multiply the equation at x by y and the equation at y by x, then subtract. The linear terms cancel. The result is (x − y)(xy − c) = 0, so distinctness gives the conclusion.
-/

theorem root_product (b c x y : ℝ) (hne : x ≠ y)
    (hx : x^2+b*x+c = 0) (hy : y^2+b*y+c = 0) : c = x*y := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination x*hy - y*hx

/-!
Theorem 20.5. Directed secant product. When a unit direction v gives two distinct circle parameters x and y on the line P + tv, their product equals the power of P.

Proof. Subtract the squared radius from the squared distances at the two intersections. Both differences vanish. The line expansion makes x and y roots of one monic quadratic, so its constant, the power, is their product.
-/

theorem secant (P O v : Pt) (s x y : ℝ) (hv : dot v v = 1)
    (hne : x ≠ y) (hx : d2 (P + dil x v) O = s)
    (hy : d2 (P + dil y v) O = s) : x*y = d2 P O - s := by
  apply Eq.symm
  apply root_product (2*dot (P-O) v) _ _ _ hne
  · rw [← sub_eq_zero] at hx
    rw [along_line _ _ _ _ _ hv] at hx
    linarith
  · rw [← sub_eq_zero] at hy
    rw [along_line _ _ _ _ _ hv] at hy
    linarith

/-!
Exercise 20.6. Two secants, one product. In the real plane, two unit directions through P each give two distinct intersection parameters on the same circle. Prove that the two products agree.

Hint. For each direction, identify the constant term of its monic quadratic.

Solution. Apply the preceding theorem in each direction. Both products equal the same expression d2 P O − s. This also handles an interior point with parameters of opposite sign. For an exterior point on either secant, the two intersections are on the same side and the product agrees with the unsigned one.
-/

theorem two_secants (P O v w : Pt) (s a b c d : ℝ)
    (hv : dot v v = 1) (hw : dot w w = 1) (hab : a ≠ b) (hcd : c ≠ d)
    (ha : d2 (P + dil a v) O = s) (hb : d2 (P + dil b v) O = s)
    (hc : d2 (P + dil c w) O = s) (hd : d2 (P + dil d w) O = s) :
    a*b = c*d := by
  rw [secant P O v s a b hv hab ha hb, secant P O w s c d hw hcd hc hd]

/-!
### §21 · Coordinates and the radical center

Consider the claim that there is a unique meeting point of three radical axes under pairwise two-point intersection. What if the centers are collinear? We use coordinates to test the literal hypothesis, exhibit a failure and prove a corrected statement. Squared radii enter the equations linearly. This makes the determinant of the centers, independent of all three radii, the decisive quantity.

Definition 21.1. A linear observation. For a normal vector u define the scalar observation at P by twice the dot product of u and P.

Reading note. Equal power for two circles will prescribe a single value of this scalar. The factor two keeps the constant terms free of fractions.
-/

def obs (u P : Pt) : ℝ := 2*dot u P

/-!
Lemma 21.2. The affine equation of a radical axis. The powers of P at centers A and B with squared radii r and s agree exactly when the observation with normal B − A equals \|B\|² − \|A\|² + r − s.

Proof. Expand both powers. The terms in the squared norm of P cancel, leaving twice the dot product with B − A on one side and a constant on the other. The equivalence remains true even for coincident centers, when the solution set may be empty or the whole plane.
-/

theorem axis (A B P : Pt) (r s : ℝ) :
    d2 P A - r = d2 P B - s ↔
      obs (B-A) P = dot B B - dot A A + r - s := by
  simp only [d2, obs, dot, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

/-!
Theorem 21.3. Reconstruction from two observations. For u and v with nonzero determinant and for any values a and b there is a unique point P with observations a and b.

Proof. Eliminate the second coordinate to obtain 2 det(u,v) times the first coordinate as a v₂ − b u₂. Eliminating the first gives b u₁ − a v₁ for the other numerator. Substitution checks existence. The same eliminations force both coordinates of any candidate.
-/

theorem recover (u v : Pt) (a b : ℝ) (h : det u v ≠ 0) :
    ∃! P : Pt, obs u P = a ∧ obs v P = b := by
  have hn : 2*det u v ≠ 0 := mul_ne_zero (by norm_num) h
  refine ⟨((a*v.2-b*u.2)/(2*det u v),
    (b*u.1-a*v.1)/(2*det u v)), ?_, ?_⟩
  · simp only [obs, dot]
    constructor <;> field_simp <;> unfold det <;> ring
  · rintro Q ⟨ha,hb⟩
    simp only [obs, dot] at ha hb
    apply Prod.ext
    · apply (eq_div_iff hn).2
      unfold det
      linear_combination v.2*ha - u.2*hb
    · apply (eq_div_iff hn).2
      unfold det
      linear_combination u.1*hb - v.1*ha

/-!
Theorem 21.4. The corrected radical center theorem. If A, B and C are noncollinear, there is exactly one point whose powers at all three centers agree, for arbitrary real squared-radius parameters r, s and t.

Proof. Use the axis equivalence on pairs AB and AC. The normals B − A and C − A have nonzero determinant by noncollinearity. The reconstruction theorem gives existence and uniqueness. Equality of the powers at B and C follows by transitivity.
-/

theorem radical_centre (A B C : Pt) (r s t : ℝ) (h : area2 A B C ≠ 0) :
    ∃! P : Pt, d2 P A - r = d2 P B - s ∧
      d2 P A - r = d2 P C - t := by
  simp only [axis]
  exact recover _ _ _ _ h

/-!
Definition 21.5. Two common points. Say two radius-two circles with centers (a,0) and (b,0) share two distinct points if there are distinct P and Q lying on both.

Reading note. Use squared radius four. The four equalities check incidence separately, so a tangent point counted twice cannot satisfy the predicate.
-/

def crossTwice (a b : ℝ) : Prop :=
  ∃ P Q : Pt, P ≠ Q ∧ d2 P (a,0) = 4 ∧ d2 P (b,0) = 4 ∧
    d2 Q (a,0) = 4 ∧ d2 Q (b,0) = 4

/-!
Lemma 21.6. Producing both intersections. If (a − b)² < 16 then the two circles share two distinct points, even when the centers coincide.

Proof. Take horizontal coordinate (a + b)/2 and heights ±√(4 − (a − b)²/4). The radicand is strictly positive, so the two heights differ. The squared horizontal displacement from either center is (a − b)²/4, which gives squared distance four.
-/

theorem two_points (a b : ℝ) (h : (a-b)^2 < 16) : crossTwice a b := by
  let y := Real.sqrt (4 - (a-b)^2/4)
  have hp : 0 < 4 - (a-b)^2/4 := by linarith
  have hy : 0 < y := Real.sqrt_pos.2 hp
  have he : y^2 = 4 - (a-b)^2/4 := Real.sq_sqrt hp.le
  refine ⟨((a+b)/2,y), ((a+b)/2,-y), ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    have e : y = -y := congrArg Prod.snd eq
    linarith
  all_goals simp only [d2]; linarith

/-!
Lemma 21.7. A bound on the number of crossings. For distinct a and b, every common point of the two radius-two circles has first coordinate (a + b)/2 and second coordinate equal to one of the two signed square roots of 4 − (a − b)²/4. Thus there are at most two such points.

Proof. Subtract the two circle equations. The difference factors as (b − a)(2x − a − b) = 0. Since the first factor is nonzero, x is the midpoint. Substitution fixes y². A square is nonnegative, so taking the nonnegative square root is legal. The two signs can coincide at tangency.
-/

theorem crossing_bound (a b : ℝ) (hne : a ≠ b) (P : Pt)
    (ha : d2 P (a,0) = 4) (hb : d2 P (b,0) = 4) :
    P.1 = (a+b)/2 ∧
    (P.2 = √(4-(a-b)^2/4) ∨ P.2 = -√(4-(a-b)^2/4)) := by
  simp only [d2, sub_zero] at ha hb
  have prod : (b-a)*(2*P.1-a-b) = 0 := by linear_combination ha - hb
  have hx : P.1 = (a+b)/2 := by
    linarith [(mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hne.symm)]
  rw [hx] at ha
  have hy : P.2^2 = 4-(a-b)^2/4 := by linarith
  refine ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  rw [Real.sq_sqrt (hy ▸ sq_nonneg P.2 : 0 ≤ 4-(a-b)^2/4), hy]

/-!
Exercise 21.8. Can all three axes be parallel? Verify that radius-two circles centerd at (−1,0), (0,0) and (1,0) meet pairwise in two distinct points yet have no common equal-power point.

Hint. Subtract the equal-power equations for consecutive centers and compare their forced abscissas.

Solution. The squared center gaps are 1, 1 and 4, all below 16. The preceding lemma gives the intersections. Equality of the first and middle powers forces x = −1/2. Equality of the middle and last forces x = 1/2. No point can satisfy both. For different centers a and b on this axis, subtracting the circle equations fixes x = (a + b)/2. The remaining equation fixes y², so there are at most two common points. Their vertical line is the equal-power locus.
-/

theorem parallel_axes :
    crossTwice (-1) 0 ∧ crossTwice 0 1 ∧ crossTwice (-1) 1 ∧
    ¬ ∃ P : Pt, d2 P (-1,0)-4 = d2 P (0,0)-4 ∧
      d2 P (0,0)-4 = d2 P (1,0)-4 := by
  refine ⟨two_points _ _ (by norm_num), two_points _ _ (by norm_num),
    two_points _ _ (by norm_num), ?_⟩
  rintro ⟨P,h,k⟩
  simp only [d2] at h k
  linarith

end Geo.C04

/-!
## 5. Area and dissection

[Read chapter 5](books/Geometry.pdf#page=37)

Prerequisites. Signed area, absolute values and induction.

Start by cutting a triangle into two smaller ones. Which quantities survive a cut, and which depend on orientation? An inductive record lets us repeat the argument for any finite number of cuts. The chapter ends with an arithmetic obstacle to carrying the same reasoning into space.

Workshop. Move a cut past the base endpoint. Track both signs before taking absolute values in Exercise 23.5.

Scope. Dissection trees use the stated cuts. The angle calculation in §27 does not establish invariance under arbitrary space dissections.
-/

namespace Geo.C05

/-!
### §22 · Cutting a triangle and sliding its vertex

If a vertex slides along a line parallel to the opposite side, the triangle can grow very thin or very wide. Which quantity stays fixed? A dissection compares figures by adding and removing pieces. Here we first test the geometric claims with a numerical invariant in the real plane. Write D(A,B,C) for area2 A B C. Its sign remembers the order of the vertices.

Lemma 22.1. A shear preserves signed area. For points A, B, C in the plane and real t, moving C by t times the vector B − A leaves D(A,B,C) unchanged.

Proof. Put u = B − A and v = C − A. The new determinant is det(u,v + tu). Expanding in the second column gives det(u,v) + t det(u,u). The repeated columns make the second determinant zero, even when A = B.
-/

theorem slide (A B C : Pt) (t : ℝ) :
    area2 A B (C + t • (B - A)) = area2 A B C := by
  simp only [area2, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-!
Theorem 22.2. A median divides area equally. For any A, B, C, let M be the midpoint of BC. Both D(A,B,M) and D(A,M,C) equal D(A,B,C)/2.

Proof. The vector from A to M is the average of B − A and C − A. Expand each determinant containing this average. One summand has repeated columns and vanishes. The other contributes half the original determinant with the original sign.
-/

theorem median (A B C : Pt) :
    area2 A B (mid B C) = area2 A B C / 2 ∧
    area2 A (mid B C) C = area2 A B C / 2 := by
  simp only [area2, det, mid, Prod.fst_sub, Prod.snd_sub]
  constructor <;> ring

/-!
Exercise 22.3. Recover the side of a square. Two squares have nonnegative real side lengths a and b. Prove that equal numerical areas force a = b.

Hint. If the sides differ, can their sum vanish?

Solution. Factor the difference of the areas as (a − b)(a + b). Either the first factor is zero, or a = −b. In the latter case nonnegativity forces both lengths to vanish. Dropping nonnegativity would allow 3 and −3.
-/

theorem squareSide (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · exact e
  · linarith

/-!
Exercise 22.4. Halves of equal totals. Suppose four real piece areas p, q, r, s satisfy p + q = r + s, p = q and r = s. Prove p = r.

Hint. Rewrite each total as twice its first part.

Solution. Replace q by p and s by r in the equation of totals. The resulting equation 2p = 2r can be divided by 2 in the reals. Applying this arithmetic to figures requires an additive area measure.
-/

theorem halves (p q r s : ℝ) (h : p + q = r + s)
    (hp : p = q) (hr : r = s) : p = r := by
  linarith

/-!
### §23 · Measuring triangles

To measure an unoriented triangle, take the absolute value of D and divide by two. This move creates a subtle problem. Determinants add with signs, whereas absolute values can destroy cancellation. We must check that a cut produces two contributions of the same sign. We also want a measurement that can be recovered from lengths alone, without knowing the position of the triangle.

Definition 23.1. Unsigned area. For points A, B, C in the real plane set T(A,B,C) = \|D(A,B,C)\|/2. Collinear vertices are allowed.

Reading note. A horizontal base of length b starting at the origin and a vertex (x,h) give D = bh. Taking the absolute value handles vertices on either side of the base.
-/

def tri (A B C : Pt) : ℝ := |area2 A B C| / 2

/-!
Lemma 23.2. A polynomial form of Heron’s identity. For a triangle ABC put x = AB², y = AC², z = BC². Then 4D² = 4xy − (x + y − z)².

Proof. Write u = B − A and v = C − A. Expanding the squared length of u − v gives x + y − z = 2 dot(u,v). The identity dot(u,v)² + det(u,v)² = xy follows by multiplying out both squares and cancelling their mixed terms. Multiply by four and rearrange.
-/

theorem heron (A B C : Pt) :
    4 * area2 A B C ^ 2 = 4 * d2 A B * d2 A C -
      (d2 A B + d2 A C - d2 B C) ^ 2 := by
  simp only [area2, det, d2, Prod.fst_sub, Prod.snd_sub]
  ring

/-!
Theorem 23.3. Three matching sides give equal areas. If the corresponding squared lengths of all three sides of two real triangles agree, then their unsigned areas agree.

Proof. Apply the preceding identity to each triangle. All three inputs on the right agree, so the two signed determinants have the same square. They agree up to sign. Their absolute values therefore agree, which also handles reflection and zero area.
-/

theorem sssArea (A B C U V W : Pt)
    (h₁ : d2 A B = d2 U V) (h₂ : d2 A C = d2 U W)
    (h₃ : d2 B C = d2 V W) : tri A B C = tri U V W := by
  have e := heron A B C
  rw [h₁, h₂, h₃, ← heron U V W] at e
  have hs : area2 A B C ^ 2 = area2 U V W ^ 2 := by linarith
  unfold tri
  rw [abs_eq_abs.mpr (sq_eq_sq_iff_eq_or_eq_neg.mp hs)]

/-!
Theorem 23.4. A cut from a vertex. Let P = B + t(C − B) with 0 ≤ t ≤ 1. Then T(A,B,P) + T(A,P,C) = T(A,B,C). This is the single cut case of Lemma 23.4.

Proof. Expand P − A as (1 − t)(B − A) + t(C − A). The two new determinants are tD and (1 − t)D. Both multipliers are nonnegative, so they pass unchanged through the absolute value. They add to one, including at the endpoints.
-/

theorem cut (A B C : Pt) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    tri A B (B + t • (C - B)) + tri A (B + t • (C - B)) C =
      tri A B C := by
  have h : area2 A B (B + t • (C - B)) = t * area2 A B C ∧
      area2 A (B + t • (C - B)) C = (1-t) * area2 A B C := by
    simp only [area2, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> ring
  unfold tri
  rw [h.1, h.2, abs_mul, abs_mul, abs_of_nonneg lo,
    abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

/-!
Exercise 23.5. An improper cut. Set A = (0,0), B = (2,0), C = (0,2). Extend BC to P = (−2,4). Compute the sum of the unsigned areas of ABP and APC and compare it with ABC.

Hint. Record the signs of both determinants before taking absolute values.

Solution. Here P = B + 2(C − B), so the coefficient 1 − t is negative. The two determinants are 8 and −4. The unsigned areas add to 4 + 2 = 6, while the original triangle has area 2. The two new triangles overlap.
-/

theorem overshoot :
    tri (0,0) (2,0) (-2,4) + tri (0,0) (-2,4) (0,2) = 6 ∧
    tri (0,0) (2,0) (0,2) = 2 := by
  norm_num [tri, area2, det]

/-!
### §24 · A finite calculus of dissection

Record a dissection as a sequence of instructions. We may stop, cycle the vertex names, or draw a segment from the first vertex to the opposite side and continue in both pieces. This restricted procedure models many cuts. It lets us prove an area test for every finite tree of these instructions. No claim is made here that all equal area figures admit matching cuts, the converse question.

Lemma 24.1. A change of first vertex. For every real triangle, cyclically relabeling A, B, C as B, C, A preserves unsigned area.

Proof. The new edge vectors are v − u and −u, with u = B − A and v = C − A. Their determinant is −det(v,u) + det(u,u) = det(u,v). Taking absolute values and dividing by two finishes the calculation.
-/

theorem cycleArea (A B C : Pt) : tri B C A = tri A B C := by
  have e : area2 B C A = area2 A B C := by
    simp only [area2, det, Prod.fst_sub, Prod.snd_sub]
    ring
  unfold tri
  rw [e]

/-!
Definition 24.2. Recording the terminal areas. Cuts A B C L means that a finite tree of allowed operations on ABC can produce the list L of final triangle areas, in traversal order.

Reading note. The stop rule records one area. Cycling lets a later cut start at any vertex. The split rule requires a parameter in \[0,1\] and joins the two lists with ++. Each application needs evidence for both smaller trees.
-/

inductive Cuts : Pt → Pt → Pt → List ℝ → Prop where
  | stop (A B C : Pt) : Cuts A B C [tri A B C]
  | cycle {A B C : Pt} {L : List ℝ} :
      Cuts B C A L → Cuts A B C L
  | split {A B C : Pt} {L R : List ℝ} (t : ℝ)
      (lo : 0 ≤ t) (hi : t ≤ 1) :
      Cuts A B (B + t • (C - B)) L →
      Cuts A (B + t • (C - B)) C R →
      Cuts A B C (L ++ R)

/-!
Theorem 24.3. Conservation through arbitrary finite depth. For every tree witnessing Cuts A B C L, the sum of L is exactly T(A,B,C).

Proof. Induct on the final rule. A single leaf gives its own area. A cyclic change uses the preceding lemma. At a split, the sum of the concatenation is the sum of the two totals. By induction these are the two child areas, so the cut theorem recovers the parent area.
-/

theorem conserved {A B C : Pt} {L : List ℝ} (h : Cuts A B C L) :
    L.sum = tri A B C := by
  induction h with
  | stop => simp
  | cycle _ ih => exact ih.trans (cycleArea _ _ _)
  | split t lo hi _ _ left right =>
    rw [List.sum_append, left, right]
    exact cut _ _ _ t lo hi

/-!
Exercise 24.4. A necessary test for rearrangement. Two triangles admit cut trees with lists L and R. If R is a permutation of L, prove that the original triangles have equal unsigned area.

Hint. Use the sum of the terminal pieces as the quantity preserved by permutation.

Solution. Use conservation twice to replace the two original areas by sums. A permutation preserves a finite sum because addition of real numbers is associative and commutative. Equal areas of matched pieces alone suffice here. Their shapes may differ.
-/

theorem matched {A B C U V W : Pt} {L R : List ℝ}
    (h : Cuts A B C L) (k : Cuts U V W R) (p : L.Perm R) :
    tri A B C = tri U V W := by
  rw [← conserved h, ← conserved k]
  exact p.sum_eq

/-!
Example 24.5. A certificate with two leaves. Exhibit a cut of the triangle with vertices (0,0), (6,0), (0,4) whose two areas in order are 4 and 8.

Solution. Travel one third of the way from (6,0) to (0,4), reaching (4,4/3). The first determinant is 6 times 4/3, and the second is 4 times 4. Halving gives the prescribed list. Each new triangle needs only the stop rule.
-/

theorem thirds : Cuts (0,0) (6,0) (0,4) [4,8] := by
  have h := Cuts.split (A := (0,0)) (B := (6,0)) (C := (0,4))
    (1/3) (by norm_num) (by norm_num)
    (Cuts.stop _ _ _) (Cuts.stop _ _ _)
  norm_num [tri, area2, det] at h
  exact h

/-!
### §25 · Polygon bounds for the circle

For a unit circle the inscribed regular 192-gon has 192 central triangles, each of area sin(π/96)/2. The circumscribed regular 96-gon has 96 triangles of height one and base 2 tan(π/96). We certify both numerical bounds in Exercise 25.3. The trigonometric area expressions are our starting point. Every terminating decimal below denotes an exact rational number.

Lemma 25.1. A safe half-angle step. Suppose a ≤ cos(2x) ≤ b and x lies between −π/2 and π/2. If l ≥ 0, l² ≤ (1 + a)/2 and (1 + b)/2 ≤ u² with u ≥ 0, then l ≤ cos x ≤ u.

Proof. The double-angle formula gives cos² x = (1 + cos(2x))/2. Our numerical tests sandwich this square between l² and u². Cosine is nonnegative on the given interval, so comparing squares preserves the order of the three numbers.
-/

theorem halfBound {x a b : ℝ} (l u : ℝ)
    (hx : -(Real.pi / 2) ≤ x ∧ x ≤ Real.pi / 2)
    (h : a ≤ Real.cos (2*x) ∧ Real.cos (2*x) ≤ b)
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (left : 2*l^2 ≤ 1+a) (right : 1+b ≤ 2*u^2) :
    l ≤ Real.cos x ∧ Real.cos x ≤ u := by
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hx.1 hx.2
  rw [Real.cos_two_mul] at h
  constructor
  · exact (sq_le_sq₀ hl hc).mp (by linarith [h.1])
  · exact (sq_le_sq₀ hc hu).mp (by linarith [h.2])

/-!
Example 25.2. Four successive bisections. The cosine of π/48 lies in the closed interval \[0.99785892, 0.99785893\].

Solution. Start from cos(π/3) = 1/2. Bisect the angle four times. For each new interval the previous lemma requires just two rational square comparisons. The endpoints at the third step differ by two units in the last decimal place to allow for rounding in the preceding step.
-/

theorem smallCos :
    0.99785892 ≤ Real.cos (Real.pi/48) ∧
    Real.cos (Real.pi/48) ≤ 0.99785893 := by
  have hp := Real.pi_pos
  have h₁ := halfBound (x := Real.pi/6) (a := 1/2) (b := 1/2)
    0.86602540 0.86602541 (by constructor <;> linarith)
    (by rw [show 2*(Real.pi/6) = Real.pi/3 by ring,
            Real.cos_pi_div_three]; exact ⟨le_rfl, le_rfl⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := halfBound (x := Real.pi/12) (a := 0.86602540)
    (b := 0.86602541) 0.96592582 0.96592583 (by constructor <;> linarith)
    (by rw [show 2*(Real.pi/12) = Real.pi/6 by ring]; exact h₁)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := halfBound (x := Real.pi/24) (a := 0.96592582)
    (b := 0.96592583) 0.99144485 0.99144487 (by constructor <;> linarith)
    (by rw [show 2*(Real.pi/24) = Real.pi/12 by ring]; exact h₂)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact halfBound (x := Real.pi/48) (a := 0.99144485) (b := 0.99144487)
    0.99785892 0.99785893 (by constructor <;> linarith)
    (by rw [show 2*(Real.pi/48) = Real.pi/24 by ring]; exact h₃)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-!
Exercise 25.3. Two polygon comparisons. Show that 96 sin(π/96) exceeds 223/71 and that 96 tan(π/96) is less than 22/7.

Hint. Keep the direction of each bound when replacing a sine or a positive denominator.

Solution. Let x = π/96 and c = cos(2x). Both sin x and cos x are positive. Their squares are (1 − c)/2 and (1 + c)/2. For the lower bound compare 96²(1 − c)/2 with (223/71)² using the upper bound on c. For the upper bound compare 96²(1 − c)/2 with (22/7)²(1 + c)/2 using the lower bound on c.
-/

theorem polygonBounds :
    223/71 < 96 * Real.sin (Real.pi/96) ∧
    96 * Real.tan (Real.pi/96) < 22/7 := by
  let x := Real.pi / 96
  have hp := Real.pi_pos
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi
    (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hd := Real.cos_two_mul x
  rw [show 2*x = Real.pi/48 by dsimp [x]; ring] at hd
  have ht := Real.sin_sq_add_cos_sq x
  constructor
  · change (223:ℝ)/71 < 96 * Real.sin x
    apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
    linarith only [smallCos.2, hd, ht]
  · change 96 * Real.tan x < 22/7
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_lt_iff₀ hc]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    linarith only [smallCos.1, hd, ht]

/-!
Theorem 25.4. The Archimedean bounds. The real number π satisfies 223/71 < π < 22/7.

Proof. At x = π/96, the standard inequalities sin x < x < tan x apply because x lies strictly between 0 and π/2. Multiply through by 96 and use the polygon comparisons. This last step uses Mathlib’s analytic inequalities for sine and tangent.
-/

theorem archimedes : 223/71 < Real.pi ∧ Real.pi < 22/7 := by
  have hp := Real.pi_pos
  have hx : 0 < Real.pi / 96 := by positivity
  have h := Real.lt_tan hx (by linarith)
  constructor
  · linarith [polygonBounds.1, Real.sin_lt hx]
  · linarith [polygonBounds.2]

/-!
### §26 · A pyramid and the method of exhaustion

Drop a perpendicular from a pyramid’s apex to the plane of its base. Does moving the foot change the volume? We can answer with a determinant. Euclid faced a different challenge, since he had to compare volumes before a formula was available. Our last argument isolates the limiting step and makes precise why indefinitely repeated cuts can establish exact equality.

Definition 26.1. Three edges from one vertex. Write points of space as ((x,y),z). For edge vectors u, v, w with a common tail, let box be the signed volume of their parallelepiped, defined by the three by three determinant.

Reading note. Expanding by the row of vertical coordinates leaves three planar determinants. The middle term has a minus sign. The absolute determinant divided by six gives the coordinate volume of the tetrahedron spanned by these edges.
-/

def box (u v w : Pt × ℝ) : ℝ :=
  u.2 * det v.1 w.1 - v.2 * det u.1 w.1 + w.2 * det u.1 v.1

/-!
Theorem 26.2. The pyramid formula. Let the base ABC be in the horizontal plane. An apex with horizontal position P and real height h gives tetrahedron volume T(A,B,C) times \|h\| divided by three.

Proof. Two of the three edge vectors from A have zero vertical coordinate. Only the last term of the determinant remains, namely h times D(A,B,C). Divide its absolute value by six. Half the absolute planar determinant is the base area. The remaining factor is \|h\|/3.
-/

theorem pyramid (A B C P : Pt) (h : ℝ) :
    |box (B-A,0) (C-A,0) (P-A,h)| / 6 = tri A B C * |h| / 3 := by
  simp only [box, zero_mul, sub_zero, zero_add, abs_mul, tri, area2]
  ring

/-!
Exercise 26.3. Moving the apex. Two horizontal base triangles have equal unsigned area. Their apices have arbitrary horizontal positions and heights h and −h. Prove that their absolute box determinants agree.

Hint. Separate the absolute value of the height from the base determinant.

Solution. The pyramid formula expresses each absolute determinant divided by six as a product of the base area and the absolute height divided by three. Use \|−h\| = \|h\| and cancel the denominator. The horizontal positions never enter the product.
-/

theorem sameVolume (A B C U V W P Q : Pt) (h : ℝ)
    (e : tri A B C = tri U V W) :
    |box (B-A,0) (C-A,0) (P-A,h)| =
      |box (V-U,0) (W-U,0) (Q-U,-h)| := by
  have ha := pyramid A B C P h
  have hb := pyramid U V W Q (-h)
  rw [e] at ha
  rw [abs_neg] at hb
  linarith

/-!
Theorem 26.4. Exhaustion determines a volume. Suppose two real volumes V and W have common approximations s(n) from below. At stage n, assume both remainders are at most M times (1/2)ⁿ for one positive M. Then V = W.

Proof. If the volumes differ, their absolute difference d is positive. By geometric decay choose n with (1/2)ⁿ less than d/M. Both volumes lie in the same interval from s(n) to s(n) + M(1/2)ⁿ. Its length is less than d, so it cannot contain two numbers at distance d.
-/

theorem exhaustion (V W M : ℝ) (s : ℕ → ℝ) (hp : 0 < M)
    (h : ∀ n : ℕ, s n ≤ V ∧ s n ≤ W ∧
      V - s n ≤ M * (1/2)^n ∧ W - s n ≤ M * (1/2)^n) :
    V = W := by
  by_contra e
  have hd := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hd hp) (show (1:ℝ)/2 < 1 by norm_num)
  have ht := (lt_div_iff₀ hp).mp hn
  obtain ⟨a, b, c, d⟩ := h n
  rcases le_total W V with h₁ | h₂
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at ht
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂)] at ht
    linarith

/-!
### §27 · An angle that obstructs dissection

The Dehn invariant records edge lengths together with dihedral angles modulo π. Splitting an edge adds lengths, while cutting through it adds angles. A cube has right angles. For a regular tetrahedron the interior dihedral angle α satisfies cos α = 1/3. We examine rational multiples of π using a cosine recurrence. This supplies the arithmetic obstruction. Establishing invariance under all polyhedral cuts is a separate geometric step.

Lemma 27.1. Clearing denominators. For real a with cos a = 1/3, put b(n) = 3ⁿ cos(na). Then b(n+2) = 2b(n+1) − 9b(n) for every natural n.

Proof. Add the cosines at angles (n+2)a and na. The sum to product identity gives twice cos((n+1)a) times cos a. Multiply by 3 to clear the denominator of cos a, then by 3 to the power n+1. The two lost powers of 3 on the last term produce the coefficient 9.
-/

theorem angleRec (a : ℝ) (ha : Real.cos a = 1/3) (n : ℕ) :
    3^(n+2) * Real.cos (↑(n+2 : ℕ) * a) =
      2 * (3^(n+1) * Real.cos (↑(n+1 : ℕ) * a)) -
      9 * (3^n * Real.cos (n * a)) := by
  push_cast
  have e := Real.cos_add_cos (((n:ℝ)+2)*a) (n*a)
  rw [show (((n:ℝ)+2)*a + n*a)/2 = (n+1)*a by ring,
      show (((n:ℝ)+2)*a - n*a)/2 = a by ring, ha] at e
  rw [pow_add (3:ℝ) n 2, pow_succ (3:ℝ) n]
  linarith only [congrArg (fun y : ℝ => 9 * 3^n * y) e]

/-!
Theorem 27.2. The residue never vanishes. If cos a = 1/3, then for every natural n there exists an integer z not divisible by three such that 3ⁿ cos(na) = z.

Proof. The first two terms both equal 1. Given two successive integer values p and q, the recurrence makes the next term 2q − 9p. Modulo three this is 2q. Multiplying by two interchanges the nonzero residues 1 and 2, so the sequence avoids zero modulo three.
-/

theorem scaledCos (a : ℝ) (ha : Real.cos a = 1/3) (n : ℕ) :
    ∃ z : ℤ, 3^n * Real.cos (n * a) = ↑z ∧ z % 3 ≠ 0 := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | one => exact ⟨1, by norm_num [ha], by norm_num⟩
  | more n h₁ h₂ =>
    obtain ⟨p, hp, _⟩ := h₁
    obtain ⟨q, hq, hmod⟩ := h₂
    refine ⟨2*q - 9*p, ?_, by omega⟩
    rw [angleRec a ha n, hp, hq]
    push_cast
    ring

/-!
Theorem 27.3. The tetrahedral angle is incommensurable with π. If cos a = 1/3, then (n+1)a differs from kπ for every natural n and integer k. Equivalently a is no rational multiple of π, since every positive denominator is n+1.

Proof. Suppose (n+1)a = kπ. Doubling yields a positive multiple m = 2n+2 with cos(ma) = 1. The preceding theorem makes 3 to the power m an integer not divisible by three, impossible because m is positive. Doubling avoids a sign distinction between odd and even k.
-/

theorem tetraAngle (a : ℝ) (ha : Real.cos a = 1/3)
    (n : ℕ) (k : ℤ) : ↑(n+1 : ℕ) * a ≠ k * Real.pi := by
  intro h
  obtain ⟨z, hz, hm⟩ := scaledCos a ha (2*n+1+1)
  have e : ↑(2*n+1+1 : ℕ) * a = k * (2 * Real.pi) := by
    push_cast at h ⊢
    linarith
  rw [e, Real.cos_int_mul_two_pi, mul_one] at hz
  have he : (3:ℤ)^(2*n+1+1) = z := by exact_mod_cast hz
  rw [← he, pow_succ] at hm
  exact hm (by omega)

/-!
Exercise 27.4. The right angle contributes zero. Let f be an additive real function with f(π) = 0. For every real edge length s prove that the sum of twelve equal contributions s f(π/2) is zero.

Hint. Write π as two identical angles and apply additivity before summing over edges.

Solution. Additivity gives twice f(π/2) equal to f(π), hence zero. Real numbers have no nonzero element whose double vanishes. Thus each edge of a cube contributes zero to this scalar test, regardless of its length.
-/

theorem cubeZero (f : ℝ → ℝ) (hf : ∀ x y, f (x+y) = f x + f y)
    (hπ : f Real.pi = 0) (s : ℝ) :
    12 * (s * f (Real.pi/2)) = 0 := by
  have e := hf (Real.pi/2) (Real.pi/2)
  rw [show Real.pi/2 + Real.pi/2 = Real.pi by ring, hπ] at e
  have h : f (Real.pi/2) = 0 := by linarith
  rw [h, mul_zero, mul_zero]

end Geo.C05

/-!
## 6. Constructions and fields

[Read chapter 6](books/Geometry.pdf#page=45)

Prerequisites. Field arithmetic, polynomial roots and dimensions of vector spaces.

The type of curve available to a geometer affects the equations that can be solved. We first rule out a cube root in any extension of degree a power of two. We then split a seventeenth root of unity into quadratic stages and see how a marked ruler can produce a cubic relation.

Workshop. Try the marked ruler with b = 4. In Exercise 30.4 identify why a scale factor of four appears.

Scope. The field obstruction assumes the degree of the ambient extension. Period identities describe algebraic stages of construction.
-/

namespace Geo.C06

/-!
### §28 · Why a cubic blocks a construction

Doubling a unit cube means finding a length x with x³ = 2. A classical argument uses the fact that straightedge and compass coordinates over the rationals lie in towers of quadratic extensions. We prove the field obstruction for every finite extension of rational degree 2ⁿ. We next explain the geometric step behind this obstruction. We then see what a supplied parabola changes.

Reading note. Start with coordinates in a field K. Intersecting two nonparallel lines solves a linear system over K. On a line, write a point as A + t u with nonzero direction u. Substitution into a circle equation gives a quadratic in t with leading coefficient dot(u,u) > 0. For two distinct circles, subtract the equations to obtain a line or an inconsistency. Only isolated intersections count. A quadratic root lies in K or in a field obtained by adjoining one square root.

The degree of a field extension is its dimension as a vector space. In a tower K inside L inside E, multiply every element of a K-basis of L by every element of an L-basis of E. Expanding coefficients twice proves spanning. In a zero linear combination, first collect by the L-basis of E and then by the K-basis of L. Independence at the two stages forces every coefficient to vanish. Degrees therefore multiply. A finite chain of the preceding drawing steps gives a degree that is a power of two. The formal theorem below starts from that degree hypothesis.

For an algebraic element x the minimal polynomial is the monic polynomial of least positive degree that vanishes at x. If its degree is d, division with remainder expresses every polynomial value using powers from 1 through x raised to d − 1. A dependence would give a smaller vanishing polynomial. These powers span a field because a polynomial nonzero at x is relatively prime to the minimal polynomial and Bézout’s identity supplies its inverse at x.

Lemma 28.1. No rational cube equals two. For every rational number q we have q³ ≠ 2.

Proof. A rational number whose cube is an integer must itself be an integer. In lowest terms its cubed denominator would otherwise survive. Lean uses this integer root criterion in contrapositive form. Every integer is at most one or at least two, so its cube is at most one or at least eight.
-/

theorem no_rat_cube (q : ℚ) : q^3 ≠ 2 := by
  intro h
  have he : (q : ℝ)^3 = ((2 : ℤ) : ℝ) := by exact_mod_cast h
  apply q.not_irrational
  apply irrational_nrt_of_notint_nrt 3 2 he _ (by decide)
  rintro ⟨z, hz⟩
  rw [hz] at he
  have h₀ : z^3 = 2 := by exact_mod_cast he
  rcases le_or_gt z 1 with h₁ | h₁
  · have hh := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h₁
    norm_num at hh
    omega
  · have h₂ : (2 : ℤ) ≤ z := by omega
    have hh := (Odd.strictMono_pow (show Odd 3 by decide)).monotone h₂
    norm_num at hh
    omega

/-!
Lemma 28.2. An irreducible cubic. The polynomial X³ − 2 is irreducible over the rational numbers.

Proof. A nontrivial factorization of a polynomial of degree three would contain a linear factor, hence would give a rational root. The preceding lemma excludes that possibility. The code applies Mathlib’s prime exponent criterion for binomials at the prime three.
-/

theorem cube_irred :
    Irreducible (Polynomial.X^3 - Polynomial.C (2:ℚ)) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three no_rat_cube

/-!
Theorem 28.3. The degree of any cube root of two. In every field E extending the rational numbers, if x³ = 2 then the minimal polynomial of x over the rationals has degree three.

Proof. Evaluate X³ − 2 at x to get zero. This polynomial is monic and irreducible over the rationals. By the characterization of the minimal polynomial it is the minimal polynomial itself. Its leading term is X³, so its degree is three.
-/

theorem degree_cube {E : Type*} [Field E] [Algebra ℚ E]
    (x : E) (hx : x^3 = 2) : (minpoly ℚ x).natDegree = 3 := by
  have hz : Polynomial.aeval x
      (Polynomial.X^3 - Polynomial.C (2:ℚ)) = 0 := by
    simp [hx]
  rw [← minpoly.eq_of_irreducible_of_monic cube_irred hz
    (Polynomial.monic_X_pow_sub_C _ (by decide))]
  exact Polynomial.natDegree_X_pow_sub_C (2:ℚ)

/-!
Lemma 28.4. Divisibility in a tower. In any finite field extension E of the rational numbers, the degree of the minimal polynomial of each x in E divides the vector space dimension of E over the rationals.

Proof. Form the intermediate field L = ℚ(x). Its degree equals the degree of the minimal polynomial because x is integral over the base field. The tower formula multiplies this degree by the dimension of E over L to give the total degree. This supplies a witness for divisibility.
-/

theorem degree_dvd {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (x : E) :
    (minpoly ℚ x).natDegree ∣ Module.finrank ℚ E := by
  let L := IntermediateField.adjoin ℚ ({x} : Set E)
  rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x)]
  exact ⟨Module.finrank L E,
    (Module.finrank_mul_finrank ℚ L E).symm⟩

/-!
Theorem 28.5. The algebraic obstruction to cube duplication. Let E be a finite extension of the rationals of dimension 2ⁿ for a natural number n. No element of E has cube two.

Proof. A proposed root would have degree three. Divisibility in a tower would make three a divisor of 2ⁿ. A prime dividing a power divides its base. This would give three dividing two, which is false. The argument includes n = 0, the base field case.
-/

theorem cube_impossible {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (n : ℕ) (h : Module.finrank ℚ E = 2^n)
    (x : E) : x^3 ≠ 2 := by
  intro hx
  have hd := degree_dvd x
  rw [degree_cube x hx, h] at hd
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)

/-!
Exercise 28.6. Drawing with an extra curve. Let t be any real number and take P = (2t,2t²). Verify that P lies on the parabola y = x²/2. For real a, show that P lies on the circle centered at (a,1) through the origin exactly when t = 0 or t³ = a.

Hint. Subtract the squared radius from the squared distance, keeping the factor t.

Solution. The parabola equation holds by substitution. Subtract the squared radius a² + 1 from the squared distance to (a,1). The terms in t² cancel, leaving 4t(t³ − a). The zero factor t accounts for the origin, while the other factor gives the desired cube root.
-/

theorem parabola (a t : ℝ) :
    2*t^2 = (2*t)^2/2 ∧
    (d2 (2*t,2*t^2) (a,1) = d2 (0,0) (a,1) ↔ t = 0 ∨ t^3 = a) := by
  refine ⟨by ring, ?_⟩
  have he : d2 (2*t,2*t^2) (a,1) - d2 (0,0) (a,1) = 4*t*(t^3-a) := by
    simp only [d2]
    ring
  rw [← sub_eq_zero, he]
  simp [mul_eq_zero, sub_eq_zero]

/-!
### §29 · Quadratic equations for seventeen vertices

Take a complex seventeenth root of unity z other than one. The point z is a vertex of a regular polygon on the unit circle. Group the powers of z so that multiplication reduces to quadratic equations. We give algebraic certificates for the period sums. They explain the successive square roots. The choice of a particular vertex and the physical drawing steps are separate issues.

Definition 29.1. The cyclotomic sum. For an element z of any field let S be the sum of its powers with exponents zero through sixteen.

Reading note. The relation S = 0 provides a single efficient test for polynomial identities at the chosen root. If the difference of two expressions is a multiple of S, then they agree at every such root.
-/

def sum17 {K : Type*} [Field K] (z : K) : K :=
  1+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10+
  z^11+z^12+z^13+z^14+z^15+z^16

/-!
Lemma 29.2. A vanishing sum. In any field, if z raised to the seventeenth power equals one and z ≠ 1, then S = 0.

Proof. Multiply the sum by z − 1. All intermediate powers cancel and the result is z raised to the seventeenth power minus one. The excluded value z = 1 is exactly where the cancellation of z − 1 would fail.
-/

theorem sum17_zero {K : Type*} [Field K] (z : K)
    (hz : z^17 = 1) (hne : z ≠ 1) : sum17 z = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_zero]
  unfold sum17
  linear_combination hz

/-!
Theorem 29.3. The first split. For a nontrivial seventeenth root z in any field, let g be the sum of powers indexed by ±1, ±2, ±4, ±8 modulo 17. Then g² + g = 4.

Proof. The complementary sum is −1 − g. Multiplying the two sums and reducing exponents modulo 17 produces each nonzero exponent four times, giving product −4. Hence g(−1 − g) = −4. The code checks the full expansion by factoring g² + g − 4 as an explicit multiple of S.
-/

theorem first_period {K : Type*} [Field K] (z : K)
    (hz : z^17 = 1) (hne : z ≠ 1) :
    let g := z+z^2+z^4+z^8+z^9+z^13+z^15+z^16
    g^2 + g = 4 := by
  have h := sum17_zero z hz hne
  unfold sum17 at h
  dsimp only
  linear_combination
    (z^16+z^15-z^14+z^13-2*z^11+z^10+z^9+2*z^8-2*z^7+
      z^2+5*z-4) * h

/-!
Theorem 29.4. The two middle periods. With z and g as above let b use exponents ±1, ±4 and d use ±3, ±5. Then b² − gb = 1 and d² + (1 + g)d = 1.

Proof. The other half of g is g − b. The other half of −1 − g is −1 − g − d. Multiplying each half by its partner produces every nonzero power once, hence −1. Rearranging gives the two monic quadratics. Each product identity is checked by explicit polynomial division against S.
-/

theorem middle_periods {K : Type*} [Field K] (z : K)
    (hz : z^17 = 1) (hne : z ≠ 1) :
    let g := z+z^2+z^4+z^8+z^9+z^13+z^15+z^16
    let b := z+z^4+z^13+z^16
    let d := z^3+z^5+z^12+z^14
    b^2 - g*b = 1 ∧ d^2 + (1+g)*d = 1 := by
  have h := sum17_zero z hz hne
  unfold sum17 at h
  dsimp only
  constructor
  · linear_combination
      (-z^15+z^14-z^12+z^11-z^9+z^7-z^6+z^4-z^3+z-1) * h
  · linear_combination (z^14+z^12-z^9+z^5+z^3+z-1) * h

/-!
Exercise 29.5. Recover the vertex. For the same z, b and d, set a = z + z¹⁶. Prove a² − ba + d = 0 and z² − az + 1 = 0.

Hint. Use the product and sum of the two periods. Reduce exponents modulo 17.

Solution. The partner of a in b is z⁴ + z¹³. Multiply them and reduce exponents modulo 17 to get d. This gives a(b − a) = d. For the last equation multiply a by z. The seventeenth power becomes one, so az = z² + 1.
-/

theorem final_period {K : Type*} [Field K] (z : K)
    (hz : z^17 = 1) (hne : z ≠ 1) :
    let b := z+z^4+z^13+z^16
    let d := z^3+z^5+z^12+z^14
    let a := z+z^16
    a^2 - b*a + d = 0 ∧ z^2 - a*z + 1 = 0 := by
  have h := sum17_zero z hz hne
  unfold sum17 at h
  dsimp only
  constructor
  · linear_combination (-z^13+z^12-z^4+z^3) * h
  · linear_combination -hz

/-!
### §30 · What a marked ruler measures

Imagine a ruler passing through the origin with one mark Q on the line of height b. Its other mark P must stay a prescribed distance d from Q. This moving point describes a conchoid. We derive the equation with its denominator restriction, then use a different placement to see how cubic equations arise. Both arguments track the constraints that survive elimination.

Theorem 30.1. The conchoid of Nicomedes. Take real x, y, b and d with y ≠ 0. Put P = (x,y) and Q = (bx/y,b), the intersection of OP with the horizontal line of height b. Then PQ² = d² if and only if (x² + y²)(y − b)² = d²y².

Proof. The horizontal displacement is x(y − b)/y, and the vertical one is y − b. Square both and add. Multiplying through by y² gives the claimed equation. As y is nonzero this operation is reversible. If d is nonnegative it represents the mark separation itself.
-/

theorem conchoid (x y b d : ℝ) (hy : y ≠ 0) :
    d2 (x,y) (b*x/y,b) = d^2 ↔ (x^2+y^2)*(y-b)^2 = d^2*y^2 := by
  have h : d2 (x,y) (b*x/y,b) * y^2 = (x^2+y^2)*(y-b)^2 := by
    simp only [d2]
    field_simp
  rw [← h, mul_left_inj' (pow_ne_zero 2 hy)]

/-!
Example 30.2. The danger of clearing a denominator. With b = 1 and d = 2, the origin satisfies the polynomial equation, yet the point assigned by the formula for Q at x = y = 0 fails the distance test.

Solution. Both polynomial sides vanish at the origin. If we mechanically extend the formula for Q using Lean’s division by zero, we get (0,1), whose squared distance is one. The line determined by the origin and P has ceased to be unique there, so the formula does not locate a mark. This is a failure of the formula. If the ruler can turn about the origin, the marks (√3,1) and (−√3,1) both give squared distance four.
-/

theorem conchoid_origin :
    ((0:ℝ)^2+0^2)*(0-1)^2 = 2^2*0^2 ∧
    d2 (0,0) (1*0/0,1) ≠ 2^2 := by
  norm_num [d2]

/-!
Lemma 30.3. Extracting a cubic relation. Suppose positive real lengths a and y and real x,b satisfy xy = 2ab and y(y + a) = x(x + 2b). Then y³ = 4ab².

Proof. Multiply the second equation by y² and replace xy by 2ab. The right side becomes 4a²b² + 4ab²y. Thus (a + y)y³ = (a + y)4ab². Positivity allows cancellation. This algebra starts after the geometric placement has supplied the two relations.
-/

theorem ruler_cube (a b x y : ℝ) (ha : 0 < a) (hy : 0 < y)
    (h₁ : x*y = 2*a*b) (h₂ : y*(y+a) = x*(x+2*b)) :
    y^3 = 4*a*b^2 := by
  apply mul_left_cancel₀ (ne_of_gt (add_pos ha hy))
  linear_combination y^2 * h₂ + (x*y+2*a*b+2*b*y) * h₁

/-!
Exercise 30.4. Two bisections. In the preceding configuration specialize b to 4. Show that the length y divided by four has cube a.

Hint. Evaluate the factor 4b² before taking the cube of the scaled length.

Solution. Substitution gives y³ = 4a times sixteen, or 64a. Since 64 = 4³, scaling y by one quarter removes the factor. Geometrically, this scaling takes two successive bisections of y.
-/

theorem quarter_cube (a x y : ℝ) (ha : 0 < a) (hy : 0 < y)
    (h₁ : x*y = 2*a*4) (h₂ : y*(y+a) = x*(x+2*4)) :
    (y/4)^3 = a := by
  linear_combination (1/64) * ruler_cube a 4 x y ha hy h₁ h₂

/-!
### §31 · Cubics and the quartic resolvent

A change of variable can remove one coefficient of a polynomial. A second substitution can expose a hidden quadratic. Cardano’s method does this for depressed cubics. Descartes’s approach to a quartic turns the search for two quadratic factors into a cubic problem. In each step we prove the identity that licenses the substitution, keeping track of which conditions are assumed.

Theorem 31.1. A cubic solved by trisection. Given real b and an angle θ in radians with cos θ = b/2, show that x = 2 cos(θ/3) solves x³ − 3x − b = 0. The usual formulation takes the absolute value of b to be less than two to ensure an angle exists. Once θ is supplied the endpoint cases work too.

Proof. Put t = θ/3. The triple angle formula gives cos θ = 4 cos³ t − 3 cos t. Multiply by two and use 2 cos θ = b. The result is exactly (2 cos t)³ − 3(2 cos t) = b.
-/

theorem trisect_cubic (b θ : ℝ) (h : Real.cos θ = b/2) :
    (2*Real.cos (θ/3))^3 - 3*(2*Real.cos (θ/3)) - b = 0 := by
  have ht := Real.cos_three_mul (θ/3)
  rw [show 3*(θ/3) = θ by ring, h] at ht
  linarith

/-!
Lemma 31.2. Remove the quadratic term. For real a, b and c, substituting x = y − a/3 into x³ + ax² + bx + c gives y³ + (b − a²/3)y + c − ab/3 + 2a³/27.

Proof. The coefficient of y² from cubing y − a/3 is −a. The term ax² contributes a, so the two cancel. The linear contributions are a²/3, −2a²/3 and b. Combining the constants yields the displayed result.
-/

theorem depress (a b c y : ℝ) :
    (y-a/3)^3 + a*(y-a/3)^2 + b*(y-a/3) + c =
      y^3 + (b-a^2/3)*y + c-a*b/3+2*a^3/27 := by
  ring

/-!
Theorem 31.3. Cardano’s substitution. Let p, q, u and v be real. If 3uv = −p and u³ + v³ = −q, then u + v is a root of x³ + px + q, and u³ solves Y² + qY − (p/3)³ = 0.

Proof. Expand (u + v)³. The mixed terms combine into 3uv(u + v), cancelling p(u + v). The remaining cubes cancel q. Also the product u³v³ equals −(p/3)³, while their sum is −q. These are exactly the product and sum for the two roots of the stated quadratic.
-/

theorem cardano (p q u v : ℝ) (hp : 3*u*v = -p)
    (hq : u^3+v^3 = -q) :
    (u+v)^3 + p*(u+v) + q = 0 ∧
    (u^3)^2 + q*u^3 - (p/3)^3 = 0 := by
  have h₁ : p = -(3*u*v) := by linarith
  have h₂ : q = -(u^3+v^3) := by linarith
  rw [h₁, h₂]
  constructor <;> ring

/-!
Theorem 31.4. Why a quartic has a cubic resolvent. Let a, b and c be real. Set p = b + c − a², q = a(c − b) and r = bc. The product (x² + ax + b)(x² − ax + c) equals x⁴ + px² + qx + r for every real x. Moreover Y = a² solves Y³ + 2pY² + (p² − 4r)Y − q² = 0.

Proof. Expansion cancels the cubic terms and gives the three specified coefficients. Then q² = a²(c − b)² = a²((b + c)² − 4bc). Replace b + c by p + a² and bc by r. Expanding yields the cubic resolvent.
-/

theorem quartic (a b c : ℝ) :
    let p := b+c-a^2
    let q := a*(c-b)
    let r := b*c
    (∀ x : ℝ, (x^2+a*x+b)*(x^2-a*x+c) =
      x^4+p*x^2+q*x+r) ∧
    (a^2)^3 + 2*p*(a^2)^2 + (p^2-4*r)*a^2 - q^2 = 0 := by
  dsimp only
  constructor
  · intro x
    ring
  · ring

/-!
Exercise 31.5. Factor and solve. Find every real root of x⁴ − 7x² + 6x = 0.

Hint. Extract x first, then test small integer roots of the remaining cubic.

Solution. Factor the expression into (x² + 3x)(x² − 3x + 2). The first quadratic is x(x + 3) and the second is (x − 1)(x − 2). A real product vanishes exactly when at least one factor vanishes. The roots are therefore 0, −3, 1 and 2.
-/

theorem four_roots (x : ℝ) :
    x^4-7*x^2+6*x = 0 ↔ x = 0 ∨ x = -3 ∨ x = 1 ∨ x = 2 := by
  have h : x^4-7*x^2+6*x = x*((x+3)*((x-1)*(x-2))) := by ring
  rw [h]
  simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-!
### §32 · Field degrees as a construction test

For nested fields F inside L inside E, the degree \[E : F\] counts the vectors in a basis of E over F. Lean uses Module.finrank for this integer. We return to the tower argument of §28, now allowing arbitrary base fields. Its power comes from converting the possible steps of a geometric construction into a constraint on prime factors.

Theorem 32.1. One quadratic step. In a tower of finite extensions F inside L inside E, if \[L : F\] = 2ⁿ and \[E : L\] = 2 then \[E : F\] = 2 raised to n + 1.

Proof. Multiply every basis vector of L over F by every basis vector of E over L. Expansion in the second basis and then the first proves spanning. Comparing coefficients in the same order proves independence. The product basis has 2ⁿ times two elements, as verified by the tower law.
-/

theorem quadratic_step {F L E : Type*} [Field F] [Field L] [Field E]
    [Algebra F L] [Algebra L E] [Algebra F E] [IsScalarTower F L E]
    [FiniteDimensional F L] [FiniteDimensional L E] (n : ℕ)
    (h : Module.finrank F L = 2^n) (k : Module.finrank L E = 2) :
    Module.finrank F E = 2^(n+1) := by
  rw [← Module.finrank_mul_finrank F L E, h, k, pow_succ]

/-!
Theorem 32.2. Intermediate degrees. If a finite extension E of F has degree 2ⁿ, then every intermediate field L has degree 2ᵏ over F for some k ≤ n.

Proof. The tower formula exhibits \[E : L\] as a cofactor of \[L : F\] in the total degree. Every positive divisor of a prime power is itself a power of that prime. Taking the prime two produces the required exponent and its upper bound.
-/

theorem intermediate_degree {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (L : IntermediateField F E)
    (n : ℕ) (h : Module.finrank F E = 2^n) :
    ∃ k ≤ n, Module.finrank F L = 2^k := by
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  exact ⟨Module.finrank L E, h.symm.trans
    (Module.finrank_mul_finrank F L E).symm⟩

/-!
Exercise 32.3. The fifth degree obstruction. Suppose E is a finite extension of the rationals of degree 2ʳ3ˢ with natural r and s. Prove that no element of E has minimal polynomial of degree five.

Hint. A prime divisor of a product must divide a factor. Apply this twice to the degree.

Solution. If five were the degree then it would divide the total degree by the tower argument. Since five is prime it would divide one of the two powers. It would then divide two or three, neither of which is possible.
-/

theorem no_five {E : Type*} [Field E] [Algebra ℚ E]
    [FiniteDimensional ℚ E] (r s : ℕ)
    (h : Module.finrank ℚ E = 2^r*3^s) (x : E) :
    (minpoly ℚ x).natDegree ≠ 5 := by
  intro hx
  have hd := degree_dvd x
  rw [hx, h] at hd
  have hp : Nat.Prime 5 := by decide
  rcases hp.dvd_mul.mp hd with h₂ | h₃
  · exact (by decide : ¬ (5:ℕ) ∣ 2) (hp.dvd_of_dvd_pow h₂)
  · exact (by decide : ¬ (5:ℕ) ∣ 3) (hp.dvd_of_dvd_pow h₃)

end Geo.C06

/-!
## 7. Non-Euclidean geometry

[Read chapter 7](books/Geometry.pdf#page=54)

Prerequisites. Equations of circles, inequalities and the determinant test of §21.

The parallel postulate changes what counts as a line through a point that never meets a given line. After examining the role of angle measurements and repeated subdivision, we use the open disk to build two such lines and study the arithmetic of multiplicative lengths.

Workshop. Draw the vertical diameter with its endpoints excluded. In Exercise 39.4 find a point separating the two arcs.

Scope. Disk arcs use strict interior points. The arithmetic tests in §42 assume the stated law and do not classify rational triples.
-/

namespace Geo.C07

/-!
### §33 · What a parallel postulate changes

In a Euclidean chart the line y = mx + b meets the horizontal axis unless m is zero or the chart excludes the intersection. This small calculation helps locate a hidden premise in arguments from a picture. Later we will restrict the plane to an open disk and also change what counts as a line. Each change needs its own justification.

Lemma 33.1. The intercept is forced. Given a nonzero slope m and real intercept b, there is exactly one x for which mx + b vanishes.

Proof. Solve the equation by moving b to the other side and dividing by m. Substitution verifies the proposed value. Reversing the calculation shows every solution must equal it.
-/

theorem crossing (m b : ℝ) (hm : m ≠ 0) : ∃! x : ℝ, m*x+b = 0 := by
  refine ⟨-b/m, ?_, ?_⟩
  · field_simp
    ring
  · intro x hx
    apply (eq_div_iff hm).2
    linarith

/-!
Theorem 33.2. A Euclidean parallel criterion. For b ≠ 0 the graph y = mx + b avoids the x-axis exactly when m = 0.

Proof. If m is nonzero, the unique intercept lemma supplies a point on both lines. Conversely, when m vanishes the height is the nonzero constant b everywhere. The restriction on b excludes the x-axis itself.
-/

theorem avoids (m b : ℝ) (hb : b ≠ 0) :
    (∀ x : ℝ, m*x+b ≠ 0) ↔ m = 0 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨x,hx,_⟩ := crossing m b hm
    exact h x hx
  · intro h x
    simpa [h] using hb

/-!
Exercise 33.3. Two lines in a restricted chart. Show that the graphs y = x + 2 and y = 2 − x meet at x = 0, yet both stay strictly above the axis for every −1 < x < 1.

Hint. Use the lower and upper bounds on x separately to control the two slopes.

Solution. At zero both heights are two. On the given interval, adding two to either x or its negative yields a value greater than one. This is a calculation about a restricted chart. It does not by itself verify the axioms of a new geometry.
-/

theorem strip :
    (0:ℝ)+2 = 2-0 ∧ ∀ x : ℝ, -1 < x → x < 1 → 0 < x+2 ∧ 0 < 2-x := by
  constructor
  · norm_num
  · intro x h k
    constructor <;> linarith

/-!
### §34 · Equal legs and equal summits

Start with two base points A and B. Reflecting across their perpendicular bisector exchanges them. If this reflection also exchanges the summit points D and C, the two legs and the two diagonals come in equal pairs. To separate the symmetry argument from its construction we first ask only for a map that preserves a distance function. Then we build an explicit real-plane example.

Lemma 34.1. A symmetry determines two pairs. Let f preserve a real measurement d on pairs of elements of a type X. If f sends A to B and exchanges D with C, then d(A,D) = d(B,C) and d(A,C) = d(B,D).

Proof. Apply preservation to the pairs (A,D) and (A,C). Substituting their images gives the two equalities in reverse order. No triangle inequality or coordinate representation enters the proof.
-/

theorem equal_pairs {X : Type*} (d : X → X → ℝ) (f : X → X)
    (iso : ∀ P Q, d (f P) (f Q) = d P Q) (A B C D : X)
    (ha : f A = B) (hd : f D = C) (hc : f C = D) :
    d A D = d B C ∧ d A C = d B D := by
  constructor
  · simpa only [ha,hd] using (iso A D).symm
  · simpa only [ha,hc] using (iso A C).symm

/-!
Theorem 34.2. A vertical mirror. Reflection in x = t, with coordinate rule (x,y) ↦ (2t − x,y), preserves squared distance for every real t.

Proof. In the first coordinate, subtracting the two reflected values cancels both copies of 2t and negates the original difference. The second difference stays the same. Their squared sum is unchanged.
-/

theorem mirror (t : ℝ) (P Q : Pt) :
    d2 (2*t-P.1,P.2) (2*t-Q.1,Q.2) = d2 P Q := by
  simp only [d2]
  ring

/-!
Exercise 34.3. Two pairs in a trapezoid. Take A = (−a,0), B = (a,0), C = (c,h), D = (−c,h). Prove equality of the two squared legs and of the two squared diagonals using one symmetry.

Hint. Reflect the whole configuration in the vertical axis.

Solution. Choose the vertical mirror with t = 0. It sends A to B and exchanges D with C. Using d2 as the measurement gives both claims at once. The identities even survive a zero height or a collapsed base.
-/

theorem trapezoid (a c h : ℝ) :
    d2 (-a,0) (-c,h) = d2 (a,0) (c,h) ∧
    d2 (-a,0) (c,h) = d2 (a,0) (-c,h) := by
  refine equal_pairs d2 (fun P : Pt => (2*0-P.1,P.2)) (mirror 0)
    (-a,0) (a,0) (c,h) (-c,h) ?_ ?_ ?_
  all_goals simp

/-!
### §35 · Repeated subdivision

The Archimedean step in many angle arguments is easy to miss. If the same positive amount can be laid off arbitrarily many times without exceeding a fixed real bound, there is a contradiction. This section isolates that step for real measurements. The proof in an abstract plane also has to justify that the sequence of geometric measurements exists.

Lemma 35.1. Walking past a bound. Given a positive real step a and a nonnegative real bound b, find a positive natural number n with na > b.

Proof. Apply the Archimedean property of the reals to b/a. Multiply by a, which preserves the strict inequality. The resulting product exceeds a nonnegative number, ruling out n = 0.
-/

theorem walk (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ n : ℕ, 0 < n ∧ b < n*a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  have he := (div_lt_iff₀ ha).mp hn
  refine ⟨n, Nat.pos_of_ne_zero ?_, he⟩
  intro h
  subst n
  norm_num at he
  linarith

/-!
Theorem 35.2. A bound on every multiple. If every natural multiple of a real number e is at most the nonnegative number B, then e ≤ 0.

Proof. Suppose e were positive. Apply the previous lemma with step e and bound B. Its witness exceeds B and contradicts the assumed estimate at precisely that index. A bound on only finitely many indices would be insufficient.
-/

theorem no_excess (e B : ℝ) (hb : 0 ≤ B)
    (h : ∀ n : ℕ, n*e ≤ B) : e ≤ 0 := by
  by_contra! he
  obtain ⟨n,_,hn⟩ := walk e B he hb
  exact (h n).not_gt hn

/-!
Exercise 35.3. How small can a part be? For L ≥ 0 and ε > 0 choose a positive integer n so that the equal part L/n is below ε.

Hint. Choose a natural number strictly above the ratio L/ε.

Solution. Walk in steps of ε until the distance covered is greater than L. The number of steps is positive. Division of the resulting strict inequality by that number gives the desired bound.
-/

theorem fine_parts (L ε : ℝ) (hL : 0 ≤ L) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ L/n < ε := by
  obtain ⟨n,hn,h⟩ := walk ε L he hL
  refine ⟨n,hn,(div_lt_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).2 ?_⟩
  rwa [mul_comm]

/-!
### §36 · Defect as an area quantity

Measure angles in turns of 180 degrees, so that a straight angle is one. When a triangle is split from a vertex to the opposite side, the two new angles on that side add to one. The following accounting shows exactly what is needed for additivity. It leaves positivity of defect in a geometric model as a separate question.

Definition 36.1. Angular defect. For three real angle measures a, b and c the normalized defect is one minus their sum.

Reading note. A Euclidean triangle has zero defect in these units. The normalization makes the supplementary-angle relation visible as an ordinary sum equal to one.
-/

def defect (a b c : ℝ) := 1 - (a+b+c)

/-!
Theorem 36.2. The cut identity. The defect of angles a + b, c, d equals the sum of the defects of a, c, x and b, d, y exactly when x + y = 1.

Proof. Expanding both smaller defects produces two copies of one. Subtract the defect of the whole to leave 1 − x − y. Equality therefore holds exactly for supplementary new angles.
-/

theorem cut (a b c d x y : ℝ) :
    defect (a+b) c d = defect a c x + defect b d y ↔ x+y = 1 := by
  unfold defect
  constructor <;> intro h <;> linarith

/-!
Example 36.3. A triangle with three equal angles. If the three angle measures are all 1/4, the normalized defect is 1/4.

Solution. These are angles of 45 degrees. Their sum is 135 degrees, leaving 45 degrees to reach a straight angle. Dividing by 180 converts the result back to a quarter.
-/

theorem equal_angles : defect (1/4) (1/4) (1/4) = 1/4 := by
  norm_num [defect]

/-!
Exercise 36.4. Diagonal independence. A quadrilateral has corner measures a, b, c, d. Split the angles a and c as x + (a − x) and y + (c − y). Show the two resulting triangle defects sum to 2 − (a + b + c + d).

Hint. Track how many times each of x and y enters the two defects.

Solution. Write each defect in full. The two diagonal contributions x and y each appear with opposite signs in the sum. The answer depends only on the four boundary angles and so survives a change of splitting parameters.
-/

theorem diagonal (a b c d x y : ℝ) :
    defect x b y + defect (a-x) d (c-y) = 2-(a+b+c+d) := by
  unfold defect
  ring

/-!
### §37 · Inversion in the unit circle

For a nonzero vector P, divide each coordinate by the squared norm. Along each ray this replaces the radius r by its reciprocal. The formula is a total function in Lean because division by zero has a value there. Every geometric claim about inversion below either excludes the origin explicitly or forces its exclusion through a positive norm.

Definition 37.1. The inverse point. Given a plane point P define invPt P by division by P · P in both coordinates.

Reading note. This makes the inverse a positive multiple of P whenever P is nonzero. We use the squared norm directly so that the proof does not need to extract a square root.
-/

def invPt (P : Pt) : Pt := (P.1/dot P P,P.2/dot P P)

/-!
Lemma 37.2. Reciprocal squared norms. If P · P is nonzero, the squared norm of the inverse point is 1/(P · P).

Proof. Both squared coordinates have denominator (P · P)². Adding the numerators yields P · P, and the hypothesis allows us to cancel exactly one copy of this factor.
-/

theorem inv_norm (P : Pt) (h : dot P P ≠ 0) :
    dot (invPt P) (invPt P) = 1/dot P P := by
  change P.1 / dot P P * (P.1 / dot P P) +
    P.2 / dot P P * (P.2 / dot P P) = _
  field_simp
  unfold dot
  ring

/-!
Theorem 37.3. Inverting twice. At every point of nonzero squared norm the second inversion recovers the original point.

Proof. For the second inversion use the reciprocal norm just computed. Each coordinate has first been divided by the original squared norm and is now divided by its reciprocal. The two operations cancel because the norm is nonzero.
-/

theorem inv_twice (P : Pt) (h : dot P P ≠ 0) :
    invPt (invPt P) = P := by
  change ((invPt P).1 / dot (invPt P) (invPt P),
          (invPt P).2 / dot (invPt P) (invPt P)) = P
  rw [inv_norm P h]
  apply Prod.ext <;> simp only [invPt] <;> field_simp

/-!
Exercise 37.4. The interior goes outside. Prove that 0 < P · P < 1 implies that the squared norm of invPt P is strictly larger than one.

Hint. Replace the new squared norm by the reciprocal of the old one.

Solution. Replace the new norm by its reciprocal formula. Since the old squared norm is positive, multiplying through preserves the inequality and reduces it to the given upper bound.
-/

theorem inside_out (P : Pt) (hp : 0 < dot P P) (hq : dot P P < 1) :
    1 < dot (invPt P) (invPt P) := by
  rw [inv_norm P hp.ne', lt_div_iff₀ hp, one_mul]
  exact hq

/-!
### §38 · Three points determine a circle

A circle through three prescribed points is one of the three-condition problems. Instead of treating its radius as a third unknown, compare the squared distances to a prospective center. The two resulting linear equations are precisely the radical-axis equations from §21 with all three parameters set to zero.

Theorem 38.1. A circumcenter by equal powers. For noncollinear A, B and C there exists exactly one point O with equal squared distances to A, B and C.

Proof. Give all three vertices squared-radius parameter zero in the corrected radical center theorem. Their powers are now the squared distances themselves. Noncollinearity supplies exactly the determinant condition required by that theorem.
-/

theorem circumcentre (A B C : Pt) (h : area2 A B C ≠ 0) :
    ∃! O : Pt, d2 O A = d2 O B ∧ d2 O A = d2 O C := by
  simpa only [sub_zero] using C04.radical_centre A B C 0 0 0 h

/-!
Example 38.2. The center of a 6 by 8 right triangle. Verify that the circle of squared radius 25 about (3,4) passes through (0,0), (6,0) and (0,8).

Solution. At each vertex the horizontal displacement has magnitude three and the vertical displacement has magnitude four. Adding their squares gives 9 + 16 = 25. The center is the midpoint of the hypotenuse.
-/

theorem six_eight : d2 (3,4) (0,0) = 25 ∧
    d2 (3,4) (6,0) = 25 ∧ d2 (3,4) (0,8) = 25 := by
  norm_num [d2]

/-!
Exercise 38.3. The obstruction on a line. Show that no center gives equal squared distances to (0,0), (1,0) and (3,0).

Hint. Find the abscissas imposed by pairing the origin with each other point.

Solution. Write the center as (x,y). Comparing the first two distances gives 2x = 1, while comparing the first and third gives 6x = 9. These two equations are incompatible independently of y.
-/

theorem collinear :
    ¬ ∃ O : Pt, d2 O (0,0) = d2 O (1,0) ∧
      d2 O (0,0) = d2 O (3,0) := by
  rintro ⟨O,h,k⟩
  simp only [d2] at h k
  linarith

/-!
### §39 · Parallel arcs in the Poincaré disk

Work in the open unit disk with the vertical diameter as reference line. A circle orthogonal to the boundary has squared radius equal to its center’s squared norm minus one. At each boundary intersection, the sum of the two squared radii equals the squared distance between the centers. By §1 the radii there are perpendicular. Fix the center’s first coordinate at 5/4 and vary the second coordinate t. The circle equation then has a useful linear dependence on t. We will exhibit distinct arcs through the same interior point that avoid the diameter.

Definition 39.1. A family of supporting circles. The point P belongs to arc t if it lies strictly inside the disk and on the circle centerd at (5/4,t) with squared radius (5/4)² + t² − 1.

Reading note. Keeping the disk constraint in the predicate excludes ideal boundary points. The constant term of the squared radius is 9/16, so these are genuine circles for all real t.
-/

def arc (t : ℝ) (P : Pt) : Prop :=
  dot P P < 1 ∧ d2 P (5/4,t) = (5/4:ℝ)^2+t^2-1

/-!
Lemma 39.2. A common point off the diameter. Every arc in the family contains (1/2,0).

Proof. Its squared norm is 1/4. The horizontal displacement from the center is −3/4, so the squared distance to the center is 9/16 + t², exactly the prescribed squared radius.
-/

theorem common (t : ℝ) : arc t (1/2,0) := by
  constructor
  · norm_num [dot]
  · simp only [d2]
    ring

/-!
Theorem 39.3. No crossing for small center height. If t² ≤ 1 and P belongs to arc t, then the first coordinate of P is nonzero.

Proof. A point on the vertical diameter would have to satisfy y² − 2ty + 1 = 0. Completing the square gives (y − t)² + 1 − t² = 0. Both summands are nonnegative, so y = t and t² = 1. This puts the point on the excluded boundary.
-/

theorem misses (t : ℝ) (ht : t^2 ≤ 1) (P : Pt) (h : arc t P) :
    P.1 ≠ 0 := by
  intro hx
  obtain ⟨hd,hc⟩ := h
  simp only [dot, d2, hx] at hd hc
  have he : (P.2-t)^2 = 0 := by nlinarith [sq_nonneg (P.2-t)]
  have hy : P.2 = t := sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  rw [hy] at hd hc
  linarith

/-!
Exercise 39.4. Distinguishing two arcs. Prove that arc 0 and arc 1 are distinct predicates by testing the point (13/20,9/20).

Hint. Check the disk inequality first. The only change in the circle equation is linear in the ordinate.

Solution. Parametrize the circle of radius 3/4 about (5/4,0) with the unit vector (−4/5,3/5). This yields (13/20,9/20), strictly inside the disk. Its nonzero height changes the circle equation at t = 1.
-/

theorem different :
    arc 0 (13/20,9/20) ∧ ¬ arc 1 (13/20,9/20) := by
  norm_num [arc, dot, d2]

/-!
### §40 · Ideal endpoints and multiplicative length

On the oriented diameter −1 < x < 1, use the fractional coordinate (1 + x)/(1 − x). It approaches zero on the left and grows without bound on the right. Both endpoints are excluded. Along this diameter a directed multiplicative length from x to y is the ratio of the two positive coordinates. Reversing the direction takes the reciprocal.

Definition 40.1. Endpoint coordinate. Put M(x) = (1 + x)/(1 − x) for a real number x. Its geometric domain is the open interval (−1,1).

Reading note. The numerator measures distance from the left endpoint and the denominator measures distance to the right endpoint inside this interval. Their ratio equals one at the origin.
-/

def M (x : ℝ) : ℝ := (1+x)/(1-x)

/-!
Lemma 40.2. Interior coordinates are positive. For −1 < x < 1 the value M(x) is positive.

Proof. The lower bound makes 1 + x positive. The upper bound makes 1 − x positive. A quotient of these two positive quantities is positive.
-/

theorem coord_pos (x : ℝ) (l : -1 < x) (r : x < 1) : 0 < M x :=
  div_pos (by linarith) (by linarith)

/-!
Theorem 40.3. Multiplication along the diameter. Given real x, y and z with −1 < y < 1, the ratio M(y)/M(x) times M(z)/M(y) equals M(z)/M(x).

Proof. The intermediate coordinate M(y) appears once above and once below. Positivity at y permits its cancellation. The identity only needs the condition on y in Lean, though all three coordinates must be interior to interpret it as a length law.
-/

theorem concatenate (x y z : ℝ) (l : -1 < y) (r : y < 1) :
    M y / M x * (M z / M y) = M z / M x := by
  have h := (coord_pos y l r).ne'
  rw [div_mul_div_comm, mul_comm (M y), mul_div_mul_right _ _ h]

/-!
Exercise 40.4. Reversing the coordinate. Prove M(−x) = 1/M(x) for all real x under Lean’s division convention.

Hint. Write the reciprocal as a swapped quotient. Avoid cancelling a factor that might vanish.

Solution. Replacing x by its negative exchanges numerator and denominator. Inverting a quotient does the same. On the diameter this reflection interchanges the two ideal endpoints.
-/

theorem reversal (x : ℝ) : M (-x) = 1 / M x := by
  simp [M, sub_eq_add_neg, inv_div]

/-!
### §41 · Arithmetic on a boundary line

In a real upper half-plane chart, finite boundary points can be labelled by real numbers. Fix the missing point at infinity. Affine maps of the finite labels give an elementary model of how to compose translations and dilations. This section takes the labels as given. Hilbert’s construction of a field from abstract ends requires additional geometric arguments.

Definition 41.1. Acting on a finite label. Define T(a,b)(x) = ax + b on ℝ. When a is nonzero this is an affine bijection.

Reading note. The parameter a controls scaling about the origin. The parameter b specifies where the origin goes. Allowing a = 0 in the formula helps isolate where invertibility enters.
-/

def T (a b x : ℝ) : ℝ := a*x + b

/-!
Theorem 41.2. The affine composition law. Applying T(c,d) first and then T(a,b) gives T(ac,ad + b).

Proof. The first map produces cx + d. The second multiplies that entire expression by a before adding b. Distributing gives acx + ad + b. In particular, swapping the maps generally changes the translation.
-/

theorem compose (a b c d x : ℝ) : T a b (T c d x) = T (a*c) (a*d+b) x := by
  unfold T
  ring

/-!
Exercise 41.3. A translation by conjugation. For a ≠ 0 compute the effect of scaling by 1/a, translating by b and scaling back by a.

Hint. Follow the contribution of the translation through the last scaling.

Solution. The initial scaling sends x to x/a. Translation gives x/a + b. The final multiplication by a restores x and changes the translation parameter to ab. This explains how the product of two labels appears in the action.
-/

theorem conjugate (a b x : ℝ) (ha : a ≠ 0) :
    T a 0 (T 1 b (T (1/a) 0 x)) = T 1 (a*b) x := by
  unfold T
  field_simp
  ring

/-!
Example 41.4. The order of operations. Verify that scaling by two and translating by three fail to commute at the boundary point one.

Solution. Translating first gives four, then doubling gives eight. Doubling first gives two, then translating gives five. A difference at one argument already separates the two transformations.
-/

theorem order_matters : T 2 0 (T 1 3 1) ≠ T 1 3 (T 2 0 1) := by
  norm_num [T]

/-!
### §42 · Hyperbolic Pythagorean triples

A numerical model encodes the right-triangle law with multiplicative lengths a, b and c greater than one. Its arithmetic test is F(a)F(b) = F(c) where F(x) = 2x/(1 + x²). Here we test five explicit rational triples. We take the displayed equation as the starting point, without deriving it from the hyperbolic metric.

Definition 42.1. The rational side function. Define F(x) = 2x/(1 + x²) for rational x.

Reading note. The denominator is positive over the rationals. Exact division keeps a right-triangle test from depending on an arbitrary tolerance.
-/

def F (x : ℚ) : ℚ := 2*x/(1+x^2)

/-!
Lemma 42.2. Clearing the three denominators. For rational a, b and c the right-triangle equation is equivalent to 2ab(1 + c²) = c(1 + a²)(1 + b²).

Proof. Each denominator is a sum of one and a nonnegative square. Multiply both sides by their product and cancel a factor of two. Because none of the factors is zero, every operation is reversible.
-/

theorem clear_eq (a b c : ℚ) :
    F a * F b = F c ↔ 2*a*b*(1+c^2) = c*(1+a^2)*(1+b^2) := by
  unfold F
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

/-!
Example 42.3. The reference triple. Verify F(a)F(b) = F(c) for (5/4, 7/6, 21/16).

Solution. The first two function values are 40/41 and 84/85. Their product is 3360/3485, or 672/697. Substituting 21/16 yields precisely 672/697. All three inputs exceed one.
-/

theorem reference_triple : F (5/4)*F (7/6) = F (21/16) := by
  norm_num [F]

/-!
Exercise 42.4. Four more exact solutions. Verify F(a)F(b) = F(c) for (4,11/3,33/4), (11/4,17/9,153/44), (11/5,19/9,171/55) and (13/3,17/11,187/39).

Hint. For a fraction m/n, evaluate F using the integer ratio 2mn/(m² + n²).

Solution. One way to find candidates is to set q = F(a)F(b) and solve qc² − 2c + q = 0. Keep pairs for which 1 − q² is a rational square and choose the root above one. The proof checks each resulting identity by exact rational arithmetic.
-/

theorem four_more :
    F 4 * F (11/3) = F (33/4) ∧
    F (11/4) * F (17/9) = F (153/44) ∧
    F (11/5) * F (19/9) = F (171/55) ∧
    F (13/3) * F (17/11) = F (187/39) := by
  norm_num [F]

/-!
Lemma 42.5. Integer inputs and rational division. For integers a, b and c the equation F(a)F(b) = F(c), evaluated in the rationals, holds exactly when 2ab(1 + c²) = c(1 + a²)(1 + b²) in the integers.

Proof. Embed the integers in the rationals before dividing. Each denominator is positive, so cross multiplication and cancellation of two are reversible. The remaining expressions are integer polynomials. Injectivity of the embedding transfers their equality back to the integers.
-/

theorem integer_test (a b c : ℤ) :
    (2*(a:ℚ)/(1+(a:ℚ)^2)) * (2*(b:ℚ)/(1+(b:ℚ)^2)) =
      2*(c:ℚ)/(1+(c:ℚ)^2) ↔
    2*a*b*(1+c^2) = c*(1+a^2)*(1+b^2) := by
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  have he : 2*(a:ℚ)*(b:ℚ)*(1+(c:ℚ)^2) =
      (c:ℚ)*(1+(a:ℚ)^2)*(1+(b:ℚ)^2) ↔
      2*a*b*(1+c^2) = c*(1+a^2)*(1+b^2) := by norm_cast
  rw [← he]
  constructor <;> intro h <;> linarith

/-!
Lemma 42.6. A strict product bound. For integers a and b greater than one, the product S = (1 + a²)(1 + b²) is strictly less than 2(ab)².

Proof. Both squares are at least four. Expanding (a² − 4)(b² − 4) ≥ 0 gives a²b² ≥ 4a² + 4b² − 16. The right side exceeds a² + b² + 1 because 3a² + 3b² ≥ 24. Adding a²b² yields the bound.
-/

theorem product_bound (a b : ℤ) (ha : 1 < a) (hb : 1 < b) :
    (1+a^2)*(1+b^2) < 2*(a*b)^2 := by
  have h : 4 ≤ a^2 := by nlinarith [show 2 ≤ a by omega]
  have j : 4 ≤ b^2 := by nlinarith [show 2 ≤ b by omega]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)]

/-!
Lemma 42.7. The quotient is forced. Suppose integers a, b and c exceed one. If an integer k satisfies k = S − 2abc and kc = 2ab, where S = (1 + a²)(1 + b²), then k = 3.

Proof. Positivity of kc gives k > 0. If k ≤ 2 then c ≥ ab, so S = k + 2abc exceeds 2(ab)², contradicting the bound. If k ≥ 4 then 2c ≤ ab. Hence k ≥ 1 + a² + b² > 2ab by (a − b)² ≥ 0. Yet kc = 2ab and c > 1, again impossible. Only three remains.
-/

theorem force_three (a b c k : ℤ) (ha : 1 < a) (hb : 1 < b)
    (hc : 1 < c) (hs : k = (1+a^2)*(1+b^2) - 2*a*b*c)
    (he : k*c = 2*a*b) : k = 3 := by
  have hp : 0 < a*b := mul_pos (by omega) (by omega)
  have hn : 0 ≤ c := by omega
  have hk : 0 < k := pos_of_mul_pos_left (by linarith : 0 < k*c) hn
  have lo : 2 < k := by
    by_contra! h
    have hbc : a*b ≤ c := by
      linarith [mul_le_mul_of_nonneg_right h hn]
    linarith [product_bound a b ha hb, mul_le_mul_of_nonneg_left hbc hp.le]
  have hi : k < 4 := by
    by_contra! h
    have hbc : 2*c ≤ a*b := by
      linarith [mul_le_mul_of_nonneg_right h hn]
    have hgap : 2*a*b < k := by
      linarith [mul_le_mul_of_nonneg_left hbc hp.le, sq_nonneg (a-b)]
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hk.le]
  omega

/-!
Lemma 42.8. A forbidden factorization. For integers a and b greater than one, (a² − 3)(b² − 3) cannot equal three.

Proof. Each input is two or at least three. In the first case its factor equals one, and in the second its factor is at least six. Consequently the product is one or at least six. Neither possibility gives three.
-/

theorem no_factors (a b : ℤ) (ha : 1 < a) (hb : 1 < b) :
    (a^2-3)*(b^2-3) ≠ 3 := by
  have options (x : ℤ) (hx : 1 < x) : x^2-3 = 1 ∨ 6 ≤ x^2-3 := by
    rcases (show x = 2 ∨ 3 ≤ x by omega) with h | h
    · left
      rw [h]
      norm_num
    · right
      nlinarith
  intro h
  rcases options a ha with x | x <;> rcases options b hb with y | y
  · rw [x, y] at h
    norm_num at h
  · rw [x, one_mul] at h
    omega
  · rw [y, mul_one] at h
    omega
  · have hh := mul_le_mul x y (by norm_num) (by omega)
    omega

/-!
Exercise 42.9. No integer hyperbolic triples. Show that if a, b and c are integers greater than one, then F(a)F(b) differs from F(c) in the rationals.

Hint. After clearing denominators, look for an integer k whose product with c is 2ab.

Solution. Assume equality and clear the denominators. Write S = (1 + a²)(1 + b²) and k = S − 2abc. The equation gives kc = 2ab. The quotient lemma forces k = 3, so 3c = 2ab. Multiplying S − 2abc = 3 by three and substituting 3c gives 3S − 4a²b² = 9. On expansion this becomes (a² − 3)(b² − 3) = 3, the forbidden factorization.
-/

theorem no_integer_triple (a b c : ℤ) (ha : 1 < a) (hb : 1 < b)
    (hc : 1 < c) :
    (2*(a:ℚ)/(1+(a:ℚ)^2)) * (2*(b:ℚ)/(1+(b:ℚ)^2)) ≠
      2*(c:ℚ)/(1+(c:ℚ)^2) := by
  intro h
  have ht := (integer_test a b c).mp h
  let k := (1+a^2)*(1+b^2) - 2*a*b*c
  have he : k*c = 2*a*b := by
    unfold k
    linarith
  have hk := force_three a b c k ha hb hc rfl he
  rw [hk] at he
  unfold k at hk
  apply no_factors a b ha hb
  linear_combination -3*hk - 2*a*b*he

/-!
### §43 · Changing the model on one geodesic

A change of coordinates can preserve order and lengths while altering the appearance of a drawing. We prove a one-dimensional correspondence between the open diameter and a positive ray. The inverse formula is obtained by solving M(x) = t for x. An isomorphism of entire Hilbert planes would also have to match incidence, betweenness and congruence away from this geodesic.

Definition 43.1. The return coordinate. Write R(t) = (t − 1)/(t + 1). We will use the formula at positive real labels.

Reading note. The equation t(1 − x) = 1 + x becomes (t + 1)x = t − 1. Positivity of t ensures t + 1 is nonzero.
-/

def R (t : ℝ) : ℝ := (t-1)/(t+1)

/-!
Lemma 43.2. Return to the diameter. If t is positive then −1 < R(t) < 1 and M(R(t)) = t.

Proof. Multiply the two interval inequalities by the positive denominator t + 1. They reduce to 0 < 2t and −1 < 1. For the inverse equation use 1 − R(t) = 2/(t + 1), which cannot vanish.
-/

theorem back (t : ℝ) (ht : 0 < t) :
    -1 < R t ∧ R t < 1 ∧ M (R t) = t := by
  have hp : 0 < t+1 := by linarith
  have lo : -1 < R t := (lt_div_iff₀ hp).2 (by linarith)
  have hi : R t < 1 := (div_lt_iff₀ hp).2 (by linarith)
  refine ⟨lo,hi,(div_eq_iff (sub_ne_zero.mpr hi.ne')).2 ?_⟩
  unfold R
  field_simp
  ring

/-!
Theorem 43.3. Preserving the order. If x < 1 and y < 1, then M(x) < M(y) exactly when x < y.

Proof. Both denominators are positive. After cross multiplication, subtract the left numerator product from the right to obtain 2(y − x). Its sign is the sign of the original coordinate difference.
-/

theorem preserve (x y : ℝ) (hx : x < 1) (hy : y < 1) :
    M x < M y ↔ x < y := by
  unfold M
  rw [div_lt_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith

/-!
Exercise 43.4. Uniqueness of the return trip. Show that each positive t has exactly one preimage in the open diameter under M.

Hint. Solve for x, then test both strict inequalities defining the open interval.

Solution. The return lemma supplies a point with the desired value. If another point were smaller or larger, strict order preservation would make its image smaller or larger as well, contradicting equality. Trichotomy leaves only equality.
-/

theorem unique_label (t : ℝ) (ht : 0 < t) :
    ∃! x : ℝ, -1 < x ∧ x < 1 ∧ M x = t := by
  obtain ⟨l,r,h⟩ := back t ht
  refine ⟨R t, ⟨l,r,h⟩, ?_⟩
  rintro y ⟨_,hy,he⟩
  rcases lt_trichotomy y (R t) with k|k|k
  · have := (preserve _ _ hy r).2 k
    linarith
  · exact k
  · have := (preserve _ _ r hy).2 k
    linarith

end Geo.C07

/-!
## 8. Polyhedra and symmetry

[Read chapter 8](books/Geometry.pdf#page=67)

Prerequisites. Counting, integer inequalities and induction.

Count corners twice, once from faces and once from vertices. The same small set of integers controls angle deficits, Euler’s equation and allowable rotation data. Keep track of which arguments only restrict possible counts and which give an actual construction.

Workshop. Count each edge of a cube once at each endpoint. Use the same three equations in Exercise 45.3 for each remaining pair.

Scope. The counts impose necessary conditions. Neither a polyhedron nor a group action is constructed from a list of integers.
-/

namespace Geo.C08

/-!
### §44 · Why five regular types survive

Write p for the number of edges of a face and q for the number of faces meeting at each vertex. A regular p-gon has interior angle (p − 2)π/p, by cutting it into p − 2 triangles from one vertex. At a strictly convex corner the q angles sum to less than 2π. We classify the integer pairs passing this local test. Existence and uniqueness of a solid with each pattern require further geometry.

Definition 44.1. Positive angular defect. A pair of integers p, q is admissible when p ≥ 3, q ≥ 3 and q(p − 2) < 2p.

Reading note. Multiply the angle test by p/π, a positive number. Working with integers preserves the sign of differences such as p − 4, even when p = 3. Equality in the angle test would produce a flat corner.
-/

def admissible (p q : ℤ) : Prop :=
  3 ≤ p ∧ 3 ≤ q ∧ q * (p - 2) < 2 * p

/-!
Lemma 44.2. The symmetric form. For integers p, q at least three, the corner test is equivalent to (p − 2)(q − 2) < 4.

Proof. Distribute both products. The angle inequality reads pq − 2q − 2p < 0. Adding four to each side completes the factorization. The new form treats the face size and the vertex degree symmetrically.
-/

theorem symmetricTest (p q : ℤ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    admissible p q ↔ (p - 2) * (q - 2) < 4 := by
  constructor
  · intro h
    linarith [h.2.2]
  · intro h
    exact ⟨hp, hq, by linarith⟩

/-!
Theorem 44.3. Five and only five corner patterns. The integer pairs passing the local test are exactly (3,3), (3,4), (3,5), (4,3) and (5,3).

Proof. If both entries are at least four, the two factors in the symmetric test are at least two, making their product at least four. Thus one entry is three. The other is between three and five since its value minus two must be strictly less than four. Substitute to check all five pairs.
-/

theorem fivePairs (p q : ℤ) :
    admissible p q ↔
      (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨
      (p = 4 ∧ q = 3) ∨ (p = 5 ∧ q = 3) := by
  constructor
  · intro h
    obtain ⟨hp, hq, ht⟩ := h
    by_cases ep : p = 3
    · subst p
      omega
    by_cases eq : q = 3
    · subst q
      omega
    have a : 0 ≤ p - 4 := by omega
    have b : 0 ≤ q - 4 := by omega
    exfalso
    nlinarith [mul_nonneg a b]
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> norm_num [admissible]

/-!
Exercise 44.4. A local test for duality. Prove that exchanging p and q preserves admissibility for every pair of integers.

Hint. Use the symmetric form of the angular inequality.

Solution. Start with the two lower bounds and the symmetric product inequality. Swap the lower bounds, then swap the two factors using commutativity. The argument works in either direction. It predicts the pairing of the cube with the octahedron.
-/

theorem duality (p q : ℤ) : admissible p q ↔ admissible q p := by
  unfold admissible
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b,a,by linarith⟩
  · rintro ⟨a,b,c⟩
    exact ⟨b,a,by linarith⟩

/-!
### §45 · Counting corners, edges and sign changes

The integer counts V, E and F denote vertices, edges and faces. A closed polyhedron counts every edge twice when walking around all faces, and twice more when counting all incident ends. Euler’s equation is a global constraint. We first prove it for counts generated by explicit moves, then use it as a stated premise for several consequences. No assumption about a drawing is implicit in these arithmetic proofs.

Definition 45.1. A history of subdivisions. A history starts from the counts of a tetrahedron. One may insert a vertex on an edge, draw a diagonal in a face, or join a new center to the k vertices of a face, for k ≥ 3.

Reading note. The final move replaces one face by k triangular faces and adds k edges. This definition records only changes in counts. A list of permitted changes does not guarantee that the required faces are present in any particular realization.
-/

inductive History : ℤ → ℤ → ℤ → Prop where
  | start : History 4 6 4
  | edge {V E F} : History V E F → History (V+1) (E+1) F
  | diagonal {V E F} : History V E F → History V (E+1) (F+1)
  | fan {V E F k} : History V E F → 3 ≤ k →
      History (V+1) (E+k) (F+k-1)

/-!
Theorem 45.2. Euler’s number survives every move. For any integers V, E, F with a subdivision history, V − E + F = 2.

Proof. The tetrahedron starts with 4 − 6 + 4 = 2. Inserting a vertex on an edge adds 1 − 1. Adding a diagonal adds −1 + 1. Inserting a center adds 1 − k + (k − 1). Each change is zero, so induction on the history suffices.
-/

theorem eulerHistory {V E F : ℤ} (h : History V E F) :
    V - E + F = 2 := by
  induction h <;> omega

/-!
Exercise 45.3. The five rows of the counting table. For admissible p, q, assume qV = 2E, pF = 2E and V − E + F = 2. Find every possible row (p,q,V,E,F).

Hint. Express V and F in terms of E separately for each admissible pair.

Solution. Take each pair from the previous section. Replace V and F in Euler’s equation by 2E/q and 2E/p. For example (4,3) gives 2E/3 − E + E/2 = 2, hence E = 12 and counts (8,12,6). In order (p,q,V,E,F), the five rows are tetrahedron (3,3,4,6,4), octahedron (3,4,6,12,8), icosahedron (3,5,12,30,20), cube (4,3,8,12,6) and dodecahedron (5,3,20,30,12).
-/

theorem regularCounts (p q V E F : ℤ) (h : admissible p q)
    (hv : q * V = 2 * E) (hf : p * F = 2 * E)
    (he : V - E + F = 2) :
    (p = 3 ∧ q = 3 ∧ V = 4 ∧ E = 6 ∧ F = 4) ∨
    (p = 3 ∧ q = 4 ∧ V = 6 ∧ E = 12 ∧ F = 8) ∨
    (p = 3 ∧ q = 5 ∧ V = 12 ∧ E = 30 ∧ F = 20) ∨
    (p = 4 ∧ q = 3 ∧ V = 8 ∧ E = 12 ∧ F = 6) ∨
    (p = 5 ∧ q = 3 ∧ V = 20 ∧ E = 30 ∧ F = 12) := by
  rcases (fivePairs p q).mp h with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

/-!
Theorem 45.4. Total defect in units of π. Suppose the sum S of all face sizes is 2E and Euler’s equation holds. Then 2V − (S − 2F) = 4.

Proof. Each vertex contributes a full turn before its incident angles are subtracted. Each face with p sides subtracts p − 2 half turns in total. Thus the defect in half turns is 2V − S + 2F. Substituting S = 2E gives twice Euler’s number.
-/

theorem defect (V E F S : ℤ) (hs : S = 2 * E)
    (he : V - E + F = 2) : 2 * V - (S - 2 * F) = 4 := by
  omega

/-!
Lemma 45.5. The counting contradiction in Cauchy’s proof. Assume Euler’s equation with t triangles and f other faces, whose side counts total s ≥ 4f. Suppose 3t + s = 2E. No integer c can satisfy 4V ≤ c ≤ 2t + s.

Proof. In a fully marked configuration, sign changes would contribute at least four per vertex and at most two per triangle or one per side elsewhere. Eliminate V and E to obtain 4V − (2t + s) = 8 + s − 4f ≥ 8. This counting argument uses the geometric sign estimates as hypotheses.
-/

theorem signGap (V E t f s : ℤ) (he : V - E + (t+f) = 2)
    (hi : 3*t + s = 2*E) (hs : 4*f ≤ s) :
    ¬ ∃ c : ℤ, 4*V ≤ c ∧ c ≤ 2*t + s := by
  rintro ⟨c, hc, hc'⟩
  omega

/-!
### §46 · How many faces can meet?

At a corner of a convex solid, a regular triangle contributes 60 degrees, a square 90 and a regular pentagon 108. A regular polygon with at least six sides contributes at least 120. Count these four categories separately. We can bound the number of incident faces without deciding how they fit together elsewhere. A successful angle test gives a candidate vertex figure, with global realization still to be checked.

Lemma 46.1. A lower bound on each large angle. For a real number n ≥ 6, the expression 180(n − 2)/n is at least 120. Equality holds precisely at n = 6.

Proof. Multiply both comparisons by the positive denominator n. The difference of the numerators is 180(n − 2) − 120n = 60(n − 6), nonnegative under the stated bound and zero exactly when n is six.
-/

theorem largeAngle (n : ℝ) (hn : 6 ≤ n) :
    120 ≤ 180*(n-2)/n ∧ (180*(n-2)/n = 120 ↔ n = 6) := by
  have hp : 0 < n := by linarith
  rw [le_div_iff₀ hp, div_eq_iff hp.ne']
  exact ⟨by linarith, by constructor <;> intro h <;> linarith⟩

/-!
Theorem 46.2. Five faces force four triangles. Let a, b, c, d count triangles, squares, pentagons and larger faces. If there are at least five faces and their lower angle sum is strictly below 360 degrees, the only multisets are five triangles or four triangles with one square or pentagon.

Proof. Six faces already require 360 degrees, so there are five. Begin with five triangles using 300 degrees. Replacing a triangle costs 30 degrees for a square, 48 for a pentagon and at least 60 for any larger face. With strictly less than 60 degrees available, only one of the first two replacements is possible.
-/

theorem fiveFaces (a b c d : ℕ) (hn : 5 ≤ a+b+c+d)
    (ht : 60*a + 90*b + 108*c + 120*d < 360) :
    (a = 5 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
    (a = 4 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (a = 4 ∧ b = 0 ∧ c = 1 ∧ d = 0) := by
  omega

/-!
Example 46.3. The snub cube counts. Suppose a closed polyhedron has only triangles and squares, with four triangles and one square at each vertex. Given the incidence equations and Euler’s relation, prove there are 24 vertices, 60 edges, 32 triangles and 6 squares.

Solution. Let T and S count the two kinds of faces. Count corners by face type to get 3T = 4V and 4S = V. Count edge ends to get 2E = 5V. Substitution in V − E + T + S = 2 gives V/12 = 2. Recover the remaining counts by multiplication.
-/

theorem snubCube (V E T S : ℤ)
    (ht : 3*T = 4*V) (hs : 4*S = V) (he : 2*E = 5*V)
    (h : V - E + T + S = 2) :
    V = 24 ∧ E = 60 ∧ T = 32 ∧ S = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-!
Exercise 46.4. The companion with pentagons. With four triangles and one pentagon at every vertex, replace the square count by a pentagon count P. Derive V, E, T and P from the corresponding equations.

Hint. Count triangle corners, pentagon corners and edge ends at one vertex.

Solution. The relation 5P = V changes the face contribution to 4V/3 + V/5. Euler’s equation now gives V/30 = 2. Thus V = 60, and counting edge ends and corners gives 150 edges, 80 triangles and 12 pentagons.
-/

theorem snubDodeca (V E T P : ℤ)
    (ht : 3*T = 4*V) (hp : 5*P = V) (he : 2*E = 5*V)
    (h : V - E + T + P = 2) :
    V = 60 ∧ E = 150 ∧ T = 80 ∧ P = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-!
### §47 · The poles of a finite rotation group

A nonidentity rotation of a sphere fixes two poles. Group all such poles into orbits. For a finite rotation group of order N, an orbit of size x has stabilizer order a with ax = N. It contributes x(a − 1) = N − x incidences between poles and nonidentity rotations. We solve the integer constraints for the orbit types, taking the action and incidence counts as inputs. For N > 1, each orbit contributes at least N/2 because each stabilizer has order at least two. Each contributes at most N − 1 because an orbit is nonempty. The total is 2(N − 1), since every nonidentity rotation fixes two poles. One orbit contributes too little and four contribute at least 2N. Only two and three remain.

Lemma 47.1. Two orbits force two fixed poles. Suppose two positive integer orbit sizes x, y give the full incidence count (N − x) + (N − y) = 2(N − 1). Then x = y = 1.

Proof. Subtract 2N from both sides to obtain x + y = 2. Positivity leaves only one solution. An orbit of size one consists of a point fixed by every element of the group.
-/

theorem twoPoles (N x y : ℤ) (hx : 0 < x) (hy : 0 < y)
    (e : N-x + (N-y) = 2*(N-1)) : x = 1 ∧ y = 1 := by
  omega

/-!
Lemma 47.2. The smallest stabilizer has order two. Suppose 2 ≤ a ≤ b ≤ c and x,y,z are positive orbit sizes with ax = by = cz = N. If x + y + z = N + 2, then a = 2.

Proof. If a were at least three, so would be b and c. Multiplying these lower bounds by x, y and z would bound three times the sum of the orbit sizes by 3N, contradicting the extra two poles in the sum.
-/

theorem smallest (N a b c x y z : ℤ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ex : a*x = N) (ey : b*y = N) (ez : c*z = N)
    (e : x+y+z = N+2) : a = 2 := by
  by_contra h
  have u := mul_le_mul_of_nonneg_right (show 3 ≤ a by omega) hx.le
  have v := mul_le_mul_of_nonneg_right (show 3 ≤ b by omega) hy.le
  have w := mul_le_mul_of_nonneg_right (show 3 ≤ c by omega) hz.le
  omega

/-!
Theorem 47.3. The four families of three-orbit data. Under the preceding hypotheses the stabilizer orders and group order are (2,2,c) with N = 2c, (2,3,3) with N = 12, (2,3,4) with N = 24, or (2,3,5) with N = 60.

Proof. We have x = N/2. If b ≥ 4, then y and z are at most N/4, too small. When b = 2, the sum forces z = 2. Otherwise b = 3 and c ≥ 6 would give x + y + z ≤ N/2 + N/3 + N/6 = N. Solve the three remaining equations for c equal to 3, 4 and 5.
-/

theorem poleTypes (N a b c x y z : ℤ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ex : a*x = N) (ey : b*y = N) (ez : c*z = N)
    (e : x+y+z = N+2) :
    a = 2 ∧ ((b = 2 ∧ N = 2*c) ∨
      (b = 3 ∧ c = 3 ∧ N = 12) ∨ (b = 3 ∧ c = 4 ∧ N = 24) ∨
      (b = 3 ∧ c = 5 ∧ N = 60)) := by
  have h := smallest N a b c x y z ha hab hbc hx hy hz ex ey ez e
  subst a
  refine ⟨rfl, ?_⟩
  have hb : b ≤ 3 := by
    by_contra h
    have u := mul_le_mul_of_nonneg_right (show 4 ≤ b by omega) hy.le
    have v := mul_le_mul_of_nonneg_right (show 4 ≤ c by omega) hz.le
    omega
  by_cases h : b = 2
  · subst b
    have hz' : z = 2 := by omega
    subst z
    left
    exact ⟨rfl, by rw [← ez, mul_comm]⟩
  have h₃ : b = 3 := by omega
  subst b
  have hc : c ≤ 5 := by
    by_contra h'
    have v := mul_le_mul_of_nonneg_right (show 6 ≤ c by omega) hz.le
    omega
  have : c = 3 ∨ c = 4 ∨ c = 5 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-!
Exercise 47.4. The three orbits of the icosahedral case. Show that the orbit sizes for group order 60 and stabilizer orders 2, 3 and 5 are 30, 20 and 12, and verify the full incidence count.

Hint. Divide the group order by each stabilizer order, then weight each orbit by the number of nonidentity elements in its stabilizer.

Solution. Divide 60 successively by 2, 3 and 5. The three orbits contribute 30, 40 and 48 incidences respectively. Their sum is 118, twice the number of nonidentity elements. The orbit sizes coincide with the edge, face and vertex counts of the icosahedron.
-/

theorem icosaPoles (x y z : ℤ)
    (hx : 2*x = 60) (hy : 3*y = 60) (hz : 5*z = 60) :
    x = 30 ∧ y = 20 ∧ z = 12 ∧
      (60-x) + (60-y) + (60-z) = 2*(60-1) := by
  omega

end Geo.C08
