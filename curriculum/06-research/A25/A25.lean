import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A25

/-!
# Hyperbolic and Cubulated Groups

Imagine walking along a railway whose stations are numbered by integers. The shortest route between two stations uses all the stations between them, in order. If three stations are chosen, the middle one cancels the need for a triangular detour. Now take two such lines and allow horizontal and vertical movement. A shortest route has many possible turns. This change, visible in a square grid, already separates two fundamental phenomena.

# 1. Thin triangles and a square

In an integer grid the distance between two vertices is the sum of the absolute changes in their two coordinates. A vertex belongs to the metric interval between x and z if the sum of its distance from x and its distance to z equals the distance from x to z. On the line we use the usual interval predicate, permitting either order of endpoints.

Say that three chosen sides form a zero-thin triangle if every vertex on any one side lies on one of the other two. The line has this behavior. The grid allows choices of sides that do not. We will treat vertex sets, with no claim here about points inside a geometric edge.
-/

def Between (x z p : Int) : Prop := (x ≤ p ∧ p ≤ z) ∨ (z ≤ p ∧ p ≤ x)

/-!
**Theorem 1.1 · Thinness on the line.** For any three integers x, y and z, every point of the interval from x to z lies in the interval from x to y or the interval from y to z.

**Proof.** First suppose x is at most the given point and the point is at most z. If the point is at most y, use the interval from x to y. Otherwise y lies below it and the interval from y to z works. In the reverse orientation the point lies between z and x. If y lies below it, use the interval from y to x, which is the same set as the one from x to y. Otherwise it lies between z and y. Since the three endpoints were arbitrary, the result works for every choice of a side.
-/

theorem lineThin (x y z p : Int) (h : Between x z p) :
    Between x y p ∨ Between y z p := by
  unfold Between at *
  omega

/-!
## The grid with unit squares

Take vertices with natural coordinates for the computations in this lesson. The distance in a coordinate is the sum of the two truncated differences in opposite directions. One of the two differences vanishes, so this is the absolute difference. A shortest path here is a list of adjacent vertices whose length in edges equals the distance between its endpoints. The witness below uses the metric interval condition and explicit unit length steps.
-/

abbrev Point := Nat × Nat

def dist (a b : Point) : Nat := a.1-b.1 + (b.1-a.1) + (a.2-b.2) + (b.2-a.2)

def OnInterval (a b p : Point) : Prop := dist a p + dist p b = dist a b

/-!
**Exercise 1.2 · Choose the far corner.** Put x at the origin, y one step above it and z one step to the right of y. Show that the two-step path from x to z through the remaining corner is shortest. Check that this corner is outside the metric intervals of the two other sides.

**Solution.** Let p be the corner immediately to the right of x. It is one step from x and one step from z, whose distance from each other is two. Therefore its route realizes the distance. The side from x to y has length one, whereas going through p to y requires one plus two steps. The side from y to z also has length one, whereas going through p requires two plus one. The corner is absent from both other sides. This example distinguishes a zero-thin line from the square even before we quantify how far a point can be from the other sides.
-/

theorem farCorner :
    let x : Point := (0,0)
    let y : Point := (0,1)
    let z : Point := (1,1)
    let p : Point := (1,0)
    dist x p = 1 ∧ dist p z = 1 ∧ dist x z = 2 ∧
      OnInterval x z p ∧ ¬ OnInterval x y p ∧ ¬ OnInterval y z p := by
  change 1 = 1 ∧ 1 = 1 ∧ 2 = 2 ∧ 2 = 2 ∧ ¬ 3 = 1 ∧ ¬ 3 = 1
  decide

/-!
# 2. Width grows with the square

The single square establishes a defect of one. Hyperbolicity concerns a uniform bound on defects, so a single counterexample to zero thinness does not settle it. We scale the construction instead.

For n a natural number, use the corners x at the origin, y at height n on the vertical axis and z at n in both coordinates. The third side can follow the bottom of the square and then the right edge, while the first two sides follow the left and top. Let p be the bottom right corner. To measure its distance from the other sides, we first describe the two sides by a coordinate that they cannot change.
-/

/-!
**Lemma 2.1 · A side stays on its line.** If q belongs to the metric interval from the origin to the point at height n on the vertical axis, its first coordinate is zero. If q belongs to the interval from that point to the top right corner of the square, its second coordinate is n.

**Proof.** For the vertical interval the first coordinate contributes twice its displacement from zero. The contributions from the second coordinate sum to at least n, since the signed changes sum to n and taking absolute values cannot make the sum smaller. A shortest route has total length n, forcing the horizontal contribution to vanish. For the horizontal interval the first coordinate contributes at least n. The second coordinate contributes twice its absolute displacement from n, which therefore vanishes. The code expands the truncated differences in each case.
-/

theorem sides (n : Nat) (q : Point) :
    (OnInterval (0,0) (0,n) q → q.1 = 0) ∧
    (OnInterval (0,n) (n,n) q → q.2 = n) := by
  rcases q with ⟨a,b⟩
  constructor <;> intro h <;> simp [OnInterval, dist] at h ⊢ <;> omega

/-!
**Exercise 2.2 · No uniform bound for these triangles.** Given any nonnegative integer radius R measured in edges, find a triangle and a point on one metric interval more than R away from every point of both of the other intervals.

**Solution.** Choose n equal to R plus one. The bottom right corner p is at distance n from the origin and n from z. Those distances sum to the origin-to-z distance, so p lies on that side. A point on the left side has first coordinate zero and hence is at horizontal distance n from p. A point on the top side has second coordinate n and hence is at vertical distance n. The other coordinate can only increase each estimate. This gives triangles in the grid with unbounded thickness, even if the other sides are allowed their entire metric intervals.
-/

theorem unbounded (radius : Nat) :
    ∃ x y z p : Point, OnInterval x z p ∧
      ∀ q, OnInterval x y q ∨ OnInterval y z q → radius < dist p q := by
  let n := radius+1
  refine ⟨(0,0), (0,n), (n,n), (n,0), ?_, ?_⟩
  · simp [OnInterval, dist]
  · rintro ⟨a,b⟩ (left | top)
    · have eq := (sides n (a,b)).1 left
      simp [dist, show a = 0 from eq, n]
      omega
    · have eq := (sides n (a,b)).2 top
      simp [dist, show b = n from eq, n]
      omega

/-!
# 3. A point shared by all three intervals

The grid did not have uniformly thin triangles. It does have another useful feature. For three points, there is one vertex in all three metric intervals. Those intervals permit every possible shortest route, so the shared point need not lie on a particular path chosen in a thinness test.

We use the median of three natural numbers. It is the middle value when the three numbers are arranged in order, retaining repetitions. The definition below first compares the first two inputs. It then uses the third to locate the middle. This construction is applied separately in the two coordinates.
-/

def NatBetween (a b p : Nat) : Prop := (a ≤ p ∧ p ≤ b) ∨ (b ≤ p ∧ p ≤ a)

def middle (a b c : Nat) : Nat :=
  if a ≤ b then
    if b ≤ c then b else if a ≤ c then c else a
  else
    if a ≤ c then a else if b ≤ c then c else b

/-!
**Lemma 3.1 · Three intervals on a line.** A natural number lies between each pair among a, b and c exactly when it is their median.

**Proof.** Compare a with b. In the first order, compare c with b, then with a if needed. In the other order, compare c with a, then with b if needed. In each resulting ordering the two intervals joining neighboring values meet at the middle value only. The interval joining the extremes contains it. This argument also applies with equalities, because the intervals include their endpoints.
-/

theorem medianLine (a b c p : Nat) :
    (NatBetween a b p ∧ NatBetween b c p ∧ NatBetween c a p) ↔
      p = middle a b c := by
  unfold NatBetween middle
  split <;> split <;> (try split) <;> omega

/-!
**Lemma 3.2 · Intervals in the grid.** A point belongs to the metric interval between two grid vertices exactly when each of its coordinates lies between the corresponding endpoint coordinates.

**Proof.** In one coordinate, if the intermediate coordinate is between the endpoints then the changes are in one direction, and their absolute lengths add to the direct length. Going outside instead creates a positive excursion that is counted twice, once outward and once on returning. Thus the sum of lengths in each coordinate is at least the direct length, with equality exactly between the endpoints. Since the grid distance is the sum of the two lengths, there can be no cancellation between excursions. Both coordinates must attain equality. The formal check expands the two truncated differences expressing each absolute difference.
-/

theorem intervalCoordinates (x y p : Point) :
    OnInterval x y p ↔ NatBetween x.1 y.1 p.1 ∧ NatBetween x.2 y.2 p.2 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  rcases p with ⟨i,j⟩
  simp only [OnInterval, NatBetween, dist]
  omega

/-!
**Exercise 3.3 · Coordinate-wise median.** For any three grid vertices show that their three metric intervals meet in exactly one point.

**Solution.** Apply the interval criterion to each pair of vertices. Any common point must have each coordinate in the three corresponding intervals of the line. Each coordinate is therefore forced to its separate median. Conversely, choose the pair of those medians. The line lemma puts each coordinate between each pair of endpoint coordinates, so the grid lemma places the constructed point in all three intervals. Equality of both coordinates gives uniqueness.
-/

theorem medianGrid (x y z : Point) :
    ∃ p, (OnInterval x y p ∧ OnInterval y z p ∧ OnInterval z x p) ∧
      ∀ q, OnInterval x y q → OnInterval y z q → OnInterval z x q → q = p := by
  let a := middle x.1 y.1 z.1
  let b := middle x.2 y.2 z.2
  have one := (medianLine x.1 y.1 z.1 a).mpr rfl
  have two := (medianLine x.2 y.2 z.2 b).mpr rfl
  refine ⟨(a,b), ⟨(intervalCoordinates _ _ _).mpr ⟨one.1,two.1⟩,
    (intervalCoordinates _ _ _).mpr ⟨one.2.1,two.2.1⟩,
    (intervalCoordinates _ _ _).mpr ⟨one.2.2,two.2.2⟩⟩, ?_⟩
  intro q xy yz zx
  have hxy := (intervalCoordinates _ _ _).mp xy
  have hyz := (intervalCoordinates _ _ _).mp yz
  have hzx := (intervalCoordinates _ _ _).mp zx
  exact Prod.ext ((medianLine _ _ _ _).mp ⟨hxy.1,hyz.1,hzx.1⟩)
    ((medianLine _ _ _ _).mp ⟨hxy.2,hyz.2,hzx.2⟩)

end A25
