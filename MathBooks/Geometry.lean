import Std

namespace MathBooks.Geometry

/-!
# Geometry in Lean 4

Each construction begins with an observation that can be tested exactly. The coordinate
proofs below use rational points. Incidence and counting arguments use finite labels or
natural numbers, so no numerical tolerance enters the tests.

Year 1 · Semester 2 · 117 pages · [Open book](books/Geometry.pdf#page=1)

 * [How to use this book · 2](books/Geometry.pdf#page=2)
 * [Reading a Lean proof · 3](books/Geometry.pdf#page=3)
 * [Coordinates and notation · 4](books/Geometry.pdf#page=4)
 * [Contents · 5](books/Geometry.pdf#page=5)
 * [Contents · 6](books/Geometry.pdf#page=6)
-/

/-!
## 1. Euclidean constructions

[Read pages 7–17](books/Geometry.pdf#page=7)

 * [§1 Reading a triangle through its squares · 8](books/Geometry.pdf#page=8)
 * [§2 The two intersections of a compass construction · 10](books/Geometry.pdf#page=10)
 * [§3 What the diagram leaves unsaid · 12](books/Geometry.pdf#page=12)
 * [§4 The golden cut and a five-step turn · 14](books/Geometry.pdf#page=14)
 * [§5 The centers of a triangle · 16](books/Geometry.pdf#page=16)

Theorem 1.2 tests a right angle without extracting square roots. Translate the vertex
to the origin and expand the square of the opposite side. The two mixed terms are
exactly twice the negative dot product. Example 1.3 then tests a slanted corner whose
two nonzero arms have squared lengths 25 and 100.
-/

abbrev Point := Rat × Rat

def displacement (a b : Point) : Point := (b.1 - a.1, b.2 - a.2)

def dot (u v : Point) : Rat := u.1 * v.1 + u.2 * v.2

def distanceSquared (a b : Point) : Rat := dot (displacement a b) (displacement a b)

theorem rightAngleTest (a b c : Point) :
    dot (displacement a b) (displacement a c) = 0 ↔
      distanceSquared b c = distanceSquared a b + distanceSquared a c := by
  dsimp [distanceSquared, dot, displacement]
  grind

theorem slantedCorner :
    distanceSquared (4,6) (-7,8) =
      distanceSquared (1,2) (4,6) + distanceSquared (1,2) (-7,8) := by
  apply (rightAngleTest _ _ _).mp
  dsimp [displacement, dot]
  grind

/-!
## 2. Incidence and congruence

[Read pages 18–32](books/Geometry.pdf#page=18)

 * [§6 How much does incidence force? · 19](books/Geometry.pdf#page=19)
 * [§7 Crossing a line · 21](books/Geometry.pdf#page=21)
 * [§8 Congruence and the transport of lengths · 23](books/Geometry.pdf#page=23)
 * [§9 How angles interact with lengths · 25](books/Geometry.pdf#page=25)
 * [§10 A triangle read in reverse · 27](books/Geometry.pdf#page=27)
 * [§11 Circles and a horizontal line · 29](books/Geometry.pdf#page=29)
 * [§12 Playfair’s axiom as a transitivity law · 31](books/Geometry.pdf#page=31)

In Example 6.3, the name of each line tells us which point it misses.
Given two different labels, their sum subtracted from three yields the third.
The second assertion completes Exercise 6.4 by checking that every line has two
distinct points and that the three specified points have no common line.
-/

def incident (p line : Fin 3) : Prop := p ≠ line

theorem uniqueJoin (p q : Fin 3) (distinct : p ≠ q) :
    ∃ l : Fin 3, incident p l ∧ incident q l ∧
      ∀ k : Fin 3, incident p k → incident q k → k = l := by
  refine ⟨⟨3 - (p.val + q.val), by omega⟩, ?_⟩
  unfold incident
  constructor
  · intro eq
    have barred : p.val = 3 - (p.val + q.val) := congrArg Fin.val eq
    omega
  constructor
  · intro eq
    have barred : q.val = 3 - (p.val + q.val) := congrArg Fin.val eq
    omega
  · intro k hp hq
    apply Fin.ext
    change k.val = 3 - (p.val + q.val)
    omega

theorem threePointModel :
    (∀ l : Fin 3, ∃ p q : Fin 3, p ≠ q ∧ incident p l ∧ incident q l) ∧
    ¬ (∃ l : Fin 3, incident 0 l ∧ incident 1 l ∧ incident 2 l) := by
  unfold incident
  decide

/-!
## 3. Planes over fields

[Read pages 33–45](books/Geometry.pdf#page=33)

 * [§13 Three altitudes, two equations · 34](books/Geometry.pdf#page=34)
 * [§14 Incidence over an arbitrary field · 36](books/Geometry.pdf#page=36)
 * [§15 Order and crossings · 38](books/Geometry.pdf#page=38)
 * [§16 Can a segment be laid on an axis? · 40](books/Geometry.pdf#page=40)
 * [§17 Rotations and the third side · 42](books/Geometry.pdf#page=42)
 * [§18 Beyond every finite scale · 44](books/Geometry.pdf#page=44)

Lemma 13.2 explains why solving just two altitude equations suffices.
Write the dot products cyclically, using a consistently oriented side in each one.
Their sum vanishes at every candidate point. Once two tests pass, the third follows
even before considering whether the intersection is unique.
-/

def altitudeTest (a b c h : Point) : Rat :=
  dot (displacement b c) (displacement a h)

theorem cyclicAltitudes (a b c h : Point) :
    altitudeTest a b c h + altitudeTest b c a h + altitudeTest c a b h = 0 := by
  dsimp [altitudeTest, dot, displacement]
  grind

theorem thirdAltitude (a b c h : Point)
    (first : altitudeTest a b c h = 0) (second : altitudeTest b c a h = 0) :
    altitudeTest c a b h = 0 := by
  have total := cyclicAltitudes a b c h
  rw [first, second] at total
  grind

/-!
## 4. Segment arithmetic

[Read pages 46–53](books/Geometry.pdf#page=46)

 * [§19 A unit segment and a product · 47](books/Geometry.pdf#page=47)
 * [§20 Similarity and the power of a point · 49](books/Geometry.pdf#page=49)
 * [§21 Coordinates and the radical centre · 51](books/Geometry.pdf#page=51)

Lemma 19.1 constructs a product as the height of a parallel line. A determinant
tests parallel directions without dividing by the horizontal input. The second
calculation is a different use of cancellation from Exercise 21.7. For three
equal-radius circles with collinear centers, two equal-power equations would
force the same point to have two different horizontal coordinates.
-/

def det (u v : Point) : Rat := u.1 * v.2 - u.2 * v.1

theorem parallelIntercept (a b y : Rat) :
    det (-1, b) (-a, y) = 0 ↔ y = a * b := by
  dsimp [det]
  grind

def circlePower (p : Point) (a : Rat) := distanceSquared p (a, 0) - 4

theorem incompatibleAxes (p : Point) :
    ¬ (circlePower p (-1) = circlePower p 0 ∧ circlePower p 0 = circlePower p 1) := by
  dsimp [circlePower, distanceSquared, dot, displacement]
  grind

/-!
## 5. Area and dissection

[Read pages 54–67](books/Geometry.pdf#page=54)

 * [§22 Cutting a triangle and sliding its vertex · 55](books/Geometry.pdf#page=55)
 * [§23 Measuring triangles · 57](books/Geometry.pdf#page=57)
 * [§24 A finite calculus of dissection · 59](books/Geometry.pdf#page=59)
 * [§25 Polygon bounds for the circle · 61](books/Geometry.pdf#page=61)
 * [§26 A pyramid and the method of exhaustion · 64](books/Geometry.pdf#page=64)
 * [§27 An angle that obstructs dissection · 66](books/Geometry.pdf#page=66)

Theorem 22.2 uses a midpoint to split a triangle into equal shares.
Let the cutting point travel a fraction $`t` of the way from $`B` to $`C`.
Each piece has the original signed area times its share of the base. The identities
continue to hold beyond the segment because signed areas retain orientation.
-/

def doubleArea (a b c : Point) : Rat := det (displacement a b) (displacement a c)

def along (b c : Point) (t : Rat) : Point :=
  ((1-t)*b.1 + t*c.1, (1-t)*b.2 + t*c.2)

theorem areaShares (a b c : Point) (t : Rat) :
    doubleArea a b (along b c t) = t * doubleArea a b c ∧
    doubleArea a (along b c t) c = (1-t) * doubleArea a b c := by
  dsimp [doubleArea, det, displacement, along]
  grind

theorem medianShares (a b c : Point) :
    doubleArea a b (along b c (1/2)) = doubleArea a (along b c (1/2)) c := by
  obtain ⟨left, right⟩ := areaShares a b c (1/2)
  rw [left, right]
  grind

/-!
## 6. Constructions and fields

[Read pages 68–81](books/Geometry.pdf#page=68)

 * [§28 Why a cubic blocks a construction · 69](books/Geometry.pdf#page=69)
 * [§29 Quadratic equations for seventeen vertices · 72](books/Geometry.pdf#page=72)
 * [§30 What a marked ruler measures · 75](books/Geometry.pdf#page=75)
 * [§31 Cubics and the quartic resolvent · 77](books/Geometry.pdf#page=77)
 * [§32 Field degrees as a construction test · 80](books/Geometry.pdf#page=80)

Theorem 28.5 uses two facts from field theory. Adjoining a cube root of two gives
degree three, and that degree must divide the dimension of any enclosing finite
extension. Here is the integer obstruction. Start at degree one and double at each
quadratic step. Modulo three the residues alternate between one and two, never zero.
-/

theorem towerResidue (n : Nat) : 2^n % 3 = 1 ∨ 2^n % 3 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

theorem cubicObstruction (n : Nat) : ¬ 3 ∣ 2^n := by
  have residues := towerResidue n
  omega

/-!
## 7. Non-Euclidean geometry

[Read pages 82–105](books/Geometry.pdf#page=82)

 * [§33 What a parallel postulate changes · 83](books/Geometry.pdf#page=83)
 * [§34 Equal legs and equal summits · 85](books/Geometry.pdf#page=85)
 * [§35 Repeated subdivision · 87](books/Geometry.pdf#page=87)
 * [§36 Defect as an area quantity · 89](books/Geometry.pdf#page=89)
 * [§37 Inversion in the unit circle · 91](books/Geometry.pdf#page=91)
 * [§38 Three points determine a circle · 93](books/Geometry.pdf#page=93)
 * [§39 Parallel arcs in the Poincaré disk · 94](books/Geometry.pdf#page=94)
 * [§40 Ideal endpoints and multiplicative length · 96](books/Geometry.pdf#page=96)
 * [§41 Arithmetic on a boundary line · 98](books/Geometry.pdf#page=98)
 * [§42 Hyperbolic Pythagorean triples · 100](books/Geometry.pdf#page=100)
 * [§43 Changing the model on one geodesic · 104](books/Geometry.pdf#page=104)

For the arcs in Section 39, expand the supporting circle equation and cancel the
squared coordinates of its center. The open disk condition is essential. On the
vertical diameter and at center height one the equation becomes $`(y-1)^2=0`,
whose only solution lies on the boundary. The last test uses the witness from
Exercise 39.4 to distinguish two arcs through the common point.
-/

def arc (t : Rat) (p : Point) : Prop :=
  p.1^2 + p.2^2 < 1 ∧ p.1^2 + p.2^2 - (5/2)*p.1 - 2*t*p.2 + 1 = 0

theorem commonPoint (t : Rat) : arc t (1/2, 0) := by
  dsimp [arc]
  grind

theorem avoidsDiameter (t : Rat) (ht : t^2 ≤ 1) (p : Point) (onArc : arc t p) :
    p.1 ≠ 0 := by
  intro hx
  obtain ⟨inside, circle⟩ := onArc
  rw [hx] at inside circle
  have sq : 0 ≤ (p.2 - t)^2 := by
    rcases (Rat.le_total : 0 ≤ p.2 - t ∨ p.2 - t ≤ 0) with h | h
    · have := Rat.mul_nonneg h h
      grind
    · have hn : 0 ≤ t - p.2 := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have identity : (p.2 - t)^2 + 1 = t^2 := by grind
  have zero : (p.2 - t)^2 = 0 := by grind
  have equal : p.2 = t := by grind
  grind

theorem distinctArcs : arc 0 (13/20, 9/20) ∧ ¬ arc 1 (13/20, 9/20) := by
  dsimp [arc]
  grind

/-!
## 8. Polyhedra and symmetry

[Read pages 106–114](books/Geometry.pdf#page=106)

 * [§44 Why five regular types survive · 107](books/Geometry.pdf#page=107)
 * [§45 Counting corners, edges and sign changes · 109](books/Geometry.pdf#page=109)
 * [§46 How many faces can meet? · 111](books/Geometry.pdf#page=111)
 * [§47 The poles of a finite rotation group · 113](books/Geometry.pdf#page=113)

Theorem 44.3 rewrites the convex corner test as $`(p-2)(q-2)<4`.
If neither entry is three, both factors are at least two. This leaves five
possible patterns. For the square faces and three edges per vertex of a cube,
Exercise 45.3 then combines two incidence counts with Euler's equation to force
the numbers of vertices, edges and faces.
-/

theorem fiveCorners (p q : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p - 2) * (q - 2) < 4 ↔
      (p = 3 ∧ q = 3) ∨ (p = 3 ∧ q = 4) ∨ (p = 3 ∧ q = 5) ∨
      (p = 4 ∧ q = 3) ∨ (p = 5 ∧ q = 3) := by
  by_cases a : p = 3
  · subst p
    simp
    omega
  by_cases b : q = 3
  · subst q
    simp
    omega
  have bound : 2 * 2 ≤ (p - 2) * (q - 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem cubeCounts (v e f : Nat) (vertices : 3 * v = 2 * e)
    (faces : 4 * f = 2 * e) (euler : v + f = e + 2) :
    v = 8 ∧ e = 12 ∧ f = 6 := by
  omega

/-!
## Further reading and reference

 * [Index of solved exercises · 115](books/Geometry.pdf#page=115)
 * [Index of solved exercises · 116](books/Geometry.pdf#page=116)
 * [Verification and scope · 117](books/Geometry.pdf#page=117)
-/

end MathBooks.Geometry
