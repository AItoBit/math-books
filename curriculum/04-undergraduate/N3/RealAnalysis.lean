import Std

namespace MathBooks.RealAnalysis

/-!
# Real Analysis — Functions of One Real Variable

Year 1 · Semester 1 · 273 pages · [Open book](books/RealAnalysis.pdf#page=1)

 * [Contents · 2](books/RealAnalysis.pdf#page=2)
 * [Study routes · 3](books/RealAnalysis.pdf#page=3)
 * [Notation · 4](books/RealAnalysis.pdf#page=4)
 * [Proof methods · 5](books/RealAnalysis.pdf#page=5)
 * [A first Lean proof · 6](books/RealAnalysis.pdf#page=6)
 * [Filters and total functions · 7](books/RealAnalysis.pdf#page=7)
 * [Integration conventions · 8](books/RealAnalysis.pdf#page=8)
-/

/-!
## 1. Proof and structure

[Read pages 9–24](books/RealAnalysis.pdf#page=9)

 * [01 Quantifiers and mathematical proof · 10](books/RealAnalysis.pdf#page=10)
 * [01 Examples and exercises · 11](books/RealAnalysis.pdf#page=11)
 * [01 Formal proofs · 12](books/RealAnalysis.pdf#page=12)
 * [02 Induction and finite sums · 13](books/RealAnalysis.pdf#page=13)
 * [02 Examples and exercises · 14](books/RealAnalysis.pdf#page=14)
 * [02 Formal proofs · 15](books/RealAnalysis.pdf#page=15)
 * [03 Sets and intervals · 16](books/RealAnalysis.pdf#page=16)
 * [03 Examples and exercises · 17](books/RealAnalysis.pdf#page=17)
 * [03 Formal proofs · 18](books/RealAnalysis.pdf#page=18)
 * [04 Functions, inverses and images · 19](books/RealAnalysis.pdf#page=19)
 * [04 Examples and exercises · 20](books/RealAnalysis.pdf#page=20)
 * [04 Formal proofs · 21](books/RealAnalysis.pdf#page=21)
 * [05 Countability and the diagonal argument · 22](books/RealAnalysis.pdf#page=22)
 * [05 Examples and exercises · 23](books/RealAnalysis.pdf#page=23)
 * [05 Formal proofs · 24](books/RealAnalysis.pdf#page=24)

Example 01.3 and Exercise 01.4 on page 11 differ only in the order of the
quantifiers. After seeing a natural number we can always choose its successor.
If a single bound must work in advance, feed that bound back as the input.
The two proofs show precisely when a witness may depend on the input.
-/

theorem orderOfChoices :
    (∀ n : Nat, ∃ m : Nat, n < m) ∧ ¬ (∃ m : Nat, ∀ n : Nat, n < m) := by
  constructor
  · intro n
    exact ⟨n+1, Nat.lt_succ_self n⟩
  · rintro ⟨m, hm⟩
    exact Nat.lt_irrefl m (hm m)

/-!
## 2. The real number line

[Read pages 25–40](books/RealAnalysis.pdf#page=25)

 * [06 Integers and rational numbers · 26](books/RealAnalysis.pdf#page=26)
 * [06 Examples and exercises · 27](books/RealAnalysis.pdf#page=27)
 * [06 Formal proofs · 28](books/RealAnalysis.pdf#page=28)
 * [07 The ordered field of real numbers · 29](books/RealAnalysis.pdf#page=29)
 * [07 Examples and exercises · 30](books/RealAnalysis.pdf#page=30)
 * [07 Formal proofs · 31](books/RealAnalysis.pdf#page=31)
 * [08 Absolute values and error bounds · 32](books/RealAnalysis.pdf#page=32)
 * [08 Examples and exercises · 33](books/RealAnalysis.pdf#page=33)
 * [08 Formal proofs · 34](books/RealAnalysis.pdf#page=34)
 * [09 The Archimedean property · 35](books/RealAnalysis.pdf#page=35)
 * [09 Examples and exercises · 36](books/RealAnalysis.pdf#page=36)
 * [09 Formal proofs · 37](books/RealAnalysis.pdf#page=37)
 * [10 Rational density and irrationality · 38](books/RealAnalysis.pdf#page=38)
 * [10 Examples and exercises · 39](books/RealAnalysis.pdf#page=39)
 * [10 Formal proofs · 40](books/RealAnalysis.pdf#page=40)

Exercise 06.5 on page 27 asks for a rational strictly between two distinct
ordered rationals. Average the endpoints. Multiplication by the positive
denominator two reduces each strict inequality to the original comparison.
We will use this construction again when testing proposed upper bounds.
-/

theorem midpoint (a b : Rat) (h : a < b) : a < (a+b)/2 ∧ (a+b)/2 < b := by
  grind

/-!
## 3. Completeness

[Read pages 41–56](books/RealAnalysis.pdf#page=41)

 * [11 Completeness and least upper bounds · 42](books/RealAnalysis.pdf#page=42)
 * [11 Examples and exercises · 43](books/RealAnalysis.pdf#page=43)
 * [11 Formal proofs · 44](books/RealAnalysis.pdf#page=44)
 * [12 Infima and approximation from within · 45](books/RealAnalysis.pdf#page=45)
 * [12 Examples and exercises · 46](books/RealAnalysis.pdf#page=46)
 * [12 Formal proofs · 47](books/RealAnalysis.pdf#page=47)
 * [13 Nested intervals · 48](books/RealAnalysis.pdf#page=48)
 * [13 Examples and exercises · 49](books/RealAnalysis.pdf#page=49)
 * [13 Formal proofs · 50](books/RealAnalysis.pdf#page=50)
 * [14 Square roots from completeness · 51](books/RealAnalysis.pdf#page=51)
 * [14 Examples and exercises · 52](books/RealAnalysis.pdf#page=52)
 * [14 Formal proofs · 53](books/RealAnalysis.pdf#page=53)
 * [15 Inequalities from nonnegative squares · 54](books/RealAnalysis.pdf#page=54)
 * [15 Examples and exercises · 55](books/RealAnalysis.pdf#page=55)
 * [15 Formal proofs · 56](books/RealAnalysis.pdf#page=56)

To test the proposed supremum in Example 11.3 on page 43, try a smaller
upper bound. If it is negative, start at zero. Otherwise start at that bound.
The midpoint to one violates the proposed bound in either case. This proves
leastness for the rational interval directly. It does not assume that every
bounded set of rationals has a rational supremum.
-/

theorem leastUpperBound (b : Rat) (bound : ∀ x : Rat, 0 < x → x < 1 → x ≤ b) :
    1 ≤ b := by
  by_cases h : b < 0
  · obtain ⟨lo, hi⟩ := midpoint 0 1 (by grind)
    have := bound _ lo hi
    grind
  · by_cases k : b < 1
    · obtain ⟨lo, hi⟩ := midpoint b 1 k
      have := bound _ (by grind) hi
      grind
    · grind

/-!
## 4. Convergent sequences

[Read pages 57–72](books/RealAnalysis.pdf#page=57)

 * [16 Convergence and choosing a threshold · 58](books/RealAnalysis.pdf#page=58)
 * [16 Examples and exercises · 59](books/RealAnalysis.pdf#page=59)
 * [16 Formal proofs · 60](books/RealAnalysis.pdf#page=60)
 * [17 Unique limits and order · 61](books/RealAnalysis.pdf#page=61)
 * [17 Examples and exercises · 62](books/RealAnalysis.pdf#page=62)
 * [17 Formal proofs · 63](books/RealAnalysis.pdf#page=63)
 * [18 Limit algebra and squeezing · 64](books/RealAnalysis.pdf#page=64)
 * [18 Examples and exercises · 65](books/RealAnalysis.pdf#page=65)
 * [18 Formal proofs · 66](books/RealAnalysis.pdf#page=66)
 * [19 Bounded sequences · 67](books/RealAnalysis.pdf#page=67)
 * [19 Examples and exercises · 68](books/RealAnalysis.pdf#page=68)
 * [19 Formal proofs · 69](books/RealAnalysis.pdf#page=69)
 * [20 Monotone convergence and recurrences · 70](books/RealAnalysis.pdf#page=70)
 * [20 Examples and exercises · 71](books/RealAnalysis.pdf#page=71)
 * [20 Formal proofs · 72](books/RealAnalysis.pdf#page=72)

Exercise 16.5 on page 59 allows two sequences to disagree on a finite
initial segment. Use a two-sided error bound for rational sequences.
Given a tolerance, wait until the first sequence is close to the limit
and the sequences agree. The larger of those two indices works.
-/

def converges (u : Nat → Rat) (L : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → -ε < u n - L ∧ u n - L < ε

theorem sameTail (u v : Nat → Rat) (L : Rat) (hu : converges u L)
    (k : Nat) (agree : ∀ n, k ≤ n → u n = v n) : converges v L := by
  intro ε hε
  obtain ⟨N, close⟩ := hu ε hε
  refine ⟨max k N, ?_⟩
  intro n hn
  rw [← agree n (by omega)]
  exact close n (by omega)

/-!
## 5. Subsequences and completeness

[Read pages 73–88](books/RealAnalysis.pdf#page=73)

 * [21 Subsequences and order · 74](books/RealAnalysis.pdf#page=74)
 * [21 Examples and exercises · 75](books/RealAnalysis.pdf#page=75)
 * [21 Formal proofs · 76](books/RealAnalysis.pdf#page=76)
 * [22 Bolzano–Weierstrass · 77](books/RealAnalysis.pdf#page=77)
 * [22 Examples and exercises · 78](books/RealAnalysis.pdf#page=78)
 * [22 Formal proofs · 79](books/RealAnalysis.pdf#page=79)
 * [23 The Cauchy criterion · 80](books/RealAnalysis.pdf#page=80)
 * [23 Examples and exercises · 81](books/RealAnalysis.pdf#page=81)
 * [23 Formal proofs · 82](books/RealAnalysis.pdf#page=82)
 * [24 Upper and lower limits · 83](books/RealAnalysis.pdf#page=83)
 * [24 Examples and exercises · 84](books/RealAnalysis.pdf#page=84)
 * [24 Formal proofs · 85](books/RealAnalysis.pdf#page=85)
 * [25 Escape to infinity · 86](books/RealAnalysis.pdf#page=86)
 * [25 Examples and exercises · 87](books/RealAnalysis.pdf#page=87)
 * [25 Formal proofs · 88](books/RealAnalysis.pdf#page=88)

Example 21.3 on page 75 keeps just the even terms. An index that is large
enough for the original sequence is also large enough after doubling.
This proof works for every limit, including five in the example, and can
use the same threshold for the sampled sequence.
-/

theorem sampleEven (u : Nat → Rat) (L : Rat) (hu : converges u L) :
    converges (fun n => u (2*n)) L := by
  intro ε hε
  obtain ⟨N, close⟩ := hu ε hε
  exact ⟨N, fun n hn => close (2*n) (by omega)⟩

/-!
## 6. Infinite series

[Read pages 89–104](books/RealAnalysis.pdf#page=89)

 * [26 Partial sums and telescoping · 90](books/RealAnalysis.pdf#page=90)
 * [26 Examples and exercises · 91](books/RealAnalysis.pdf#page=91)
 * [26 Formal proofs · 92](books/RealAnalysis.pdf#page=92)
 * [27 Geometric series · 93](books/RealAnalysis.pdf#page=93)
 * [27 Examples and exercises · 94](books/RealAnalysis.pdf#page=94)
 * [27 Formal proofs · 95](books/RealAnalysis.pdf#page=95)
 * [28 Comparison and the ratio test · 96](books/RealAnalysis.pdf#page=96)
 * [28 Examples and exercises · 97](books/RealAnalysis.pdf#page=97)
 * [28 Formal proofs · 98](books/RealAnalysis.pdf#page=98)
 * [29 The harmonic threshold · 99](books/RealAnalysis.pdf#page=99)
 * [29 Examples and exercises · 100](books/RealAnalysis.pdf#page=100)
 * [29 Formal proofs · 101](books/RealAnalysis.pdf#page=101)
 * [30 Alternating and conditional sums · 102](books/RealAnalysis.pdf#page=102)
 * [30 Examples and exercises · 103](books/RealAnalysis.pdf#page=103)
 * [30 Formal proofs · 104](books/RealAnalysis.pdf#page=104)

In Example 26.3 on page 91 each new summand cancels the last negative term.
Build the partial sums recursively, starting at zero. The induction hypothesis
accounts for all earlier cancellations. One last subtraction then leaves
only the first and the new final value.
-/

def partialSum (a : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => partialSum a n + a n

theorem telescoping (b : Nat → Rat) (n : Nat) :
    partialSum (fun k => b k - b (k+1)) n = b 0 - b n := by
  induction n with
  | zero => rw [partialSum]; grind
  | succ n ih =>
    rw [partialSum, ih]
    grind

/-!
## 7. Limits of functions

[Read pages 105–120](books/RealAnalysis.pdf#page=105)

 * [31 Punctured limits and ε–δ estimates · 106](books/RealAnalysis.pdf#page=106)
 * [31 Examples and exercises · 107](books/RealAnalysis.pdf#page=107)
 * [31 Formal proofs · 108](books/RealAnalysis.pdf#page=108)
 * [32 Limit laws and squeezing · 109](books/RealAnalysis.pdf#page=109)
 * [32 Examples and exercises · 110](books/RealAnalysis.pdf#page=110)
 * [32 Formal proofs · 111](books/RealAnalysis.pdf#page=111)
 * [33 Approaching from either side · 112](books/RealAnalysis.pdf#page=112)
 * [33 Examples and exercises · 113](books/RealAnalysis.pdf#page=113)
 * [33 Formal proofs · 114](books/RealAnalysis.pdf#page=114)
 * [34 Continuity at a point · 115](books/RealAnalysis.pdf#page=115)
 * [34 Examples and exercises · 116](books/RealAnalysis.pdf#page=116)
 * [34 Formal proofs · 117](books/RealAnalysis.pdf#page=117)
 * [35 Composition and the sequence test · 118](books/RealAnalysis.pdf#page=118)
 * [35 Examples and exercises · 119](books/RealAnalysis.pdf#page=119)
 * [35 Formal proofs · 120](books/RealAnalysis.pdf#page=120)

In Example 31.3 on page 107 the function $`3x+1` triples every input error.
An input radius equal to a third of the requested tolerance is therefore
enough. The estimate even holds at the centre, so it also covers the
punctured neighbourhood used in the example.
-/

theorem affineLimit (ε : Rat) (hε : 0 < ε) :
    ∃ δ : Rat, 0 < δ ∧ ∀ x : Rat, -δ < x - 2 → x - 2 < δ →
      -ε < (3*x + 1) - 7 ∧ (3*x + 1) - 7 < ε := by
  refine ⟨ε/3, by grind, ?_⟩
  intro x lo hi
  grind

/-!
## 8. Compactness and continuity

[Read pages 121–136](books/RealAnalysis.pdf#page=121)

 * [36 Compact sets on the real line · 122](books/RealAnalysis.pdf#page=122)
 * [36 Examples and exercises · 123](books/RealAnalysis.pdf#page=123)
 * [36 Formal proofs · 124](books/RealAnalysis.pdf#page=124)
 * [37 The intermediate value theorem · 125](books/RealAnalysis.pdf#page=125)
 * [37 Examples and exercises · 126](books/RealAnalysis.pdf#page=126)
 * [37 Formal proofs · 127](books/RealAnalysis.pdf#page=127)
 * [38 Extreme values and positive margins · 128](books/RealAnalysis.pdf#page=128)
 * [38 Examples and exercises · 129](books/RealAnalysis.pdf#page=129)
 * [38 Formal proofs · 130](books/RealAnalysis.pdf#page=130)
 * [39 Uniform continuity · 131](books/RealAnalysis.pdf#page=131)
 * [39 Examples and exercises · 132](books/RealAnalysis.pdf#page=132)
 * [39 Formal proofs · 133](books/RealAnalysis.pdf#page=133)
 * [40 Fixed points on an interval · 134](books/RealAnalysis.pdf#page=134)
 * [40 Examples and exercises · 135](books/RealAnalysis.pdf#page=135)
 * [40 Formal proofs · 136](books/RealAnalysis.pdf#page=136)

Follow the finite subcover argument in Example 36.3 on page 123. A cover
of the image pulls back along the function to a cover of the domain. The
continuity hypothesis ensures the pulled-back sets are open. Compactness
chooses finitely many indices and the very same list works on the image.
Here the types stand for the domain and its image, with surjectivity supplying
a preimage of every target point.
-/

def finiteSubcover {X : Type} (isOpen : (X → Prop) → Prop) : Prop :=
  ∀ (I : Type) (U : I → X → Prop), (∀ i, isOpen (U i)) → (∀ x, ∃ i, U i x) →
    ∃ ids : List I, ∀ x, ∃ i, i ∈ ids ∧ U i x

theorem compactImage {X Y : Type} (openX : (X → Prop) → Prop)
    (openY : (Y → Prop) → Prop) (f : X → Y) (onto : Function.Surjective f)
    (continuous : ∀ U, openY U → openX (fun x => U (f x)))
    (compact : finiteSubcover openX) : finiteSubcover openY := by
  intro I U sets cover
  obtain ⟨ids, sub⟩ := compact I (fun i x => U i (f x))
    (fun i => continuous _ (sets i)) (fun x => cover (f x))
  refine ⟨ids, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact sub x

/-!
## 9. The derivative

[Read pages 137–152](books/RealAnalysis.pdf#page=137)

 * [41 From secant slopes to tangents · 138](books/RealAnalysis.pdf#page=138)
 * [41 Examples and exercises · 139](books/RealAnalysis.pdf#page=139)
 * [41 Formal proofs · 140](books/RealAnalysis.pdf#page=140)
 * [42 What differentiability guarantees · 141](books/RealAnalysis.pdf#page=141)
 * [42 Examples and exercises · 142](books/RealAnalysis.pdf#page=142)
 * [42 Formal proofs · 143](books/RealAnalysis.pdf#page=143)
 * [43 Linearity of differentiation · 144](books/RealAnalysis.pdf#page=144)
 * [43 Examples and exercises · 145](books/RealAnalysis.pdf#page=145)
 * [43 Formal proofs · 146](books/RealAnalysis.pdf#page=146)
 * [44 The product rule · 147](books/RealAnalysis.pdf#page=147)
 * [44 Examples and exercises · 148](books/RealAnalysis.pdf#page=148)
 * [44 Formal proofs · 149](books/RealAnalysis.pdf#page=149)
 * [45 Natural powers and polynomials · 150](books/RealAnalysis.pdf#page=150)
 * [45 Examples and exercises · 151](books/RealAnalysis.pdf#page=151)
 * [45 Formal proofs · 152](books/RealAnalysis.pdf#page=152)

Example 41.3 on page 139 takes the limit of the secant slope for a square.
For nonzero rational increments we can divide the difference by the increment.
The resulting slope differs from $`2a` by the increment itself. Thus the
input radius can be exactly the requested error tolerance.
-/

def hasSlope (f : Rat → Rat) (a m : Rat) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ δ : Rat, 0 < δ ∧
    ∀ h : Rat, h ≠ 0 → -δ < h → h < δ →
      -ε < (f (a+h) - f a) / h - m ∧ (f (a+h) - f a) / h - m < ε

theorem squareSlope (a : Rat) : hasSlope (fun x => x^2) a (2*a) := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro h hn lo hi
  have split : (a+h)^2 - a^2 = (2*a+h)*h := by grind
  have delta : ((a+h)^2 - a^2) / h - 2*a = h := by
    rw [split, Rat.mul_div_cancel hn]
    grind
  dsimp only
  rw [delta]
  exact ⟨lo, hi⟩

/-!
## 10. Composition and elementary functions

[Read pages 153–168](books/RealAnalysis.pdf#page=153)

 * [46 Composition and the chain rule · 154](books/RealAnalysis.pdf#page=154)
 * [46 Examples and exercises · 155](books/RealAnalysis.pdf#page=155)
 * [46 Formal proofs · 156](books/RealAnalysis.pdf#page=156)
 * [47 Reciprocals and quotients · 157](books/RealAnalysis.pdf#page=157)
 * [47 Examples and exercises · 158](books/RealAnalysis.pdf#page=158)
 * [47 Formal proofs · 159](books/RealAnalysis.pdf#page=159)
 * [48 Exponentials and logarithms · 160](books/RealAnalysis.pdf#page=160)
 * [48 Examples and exercises · 161](books/RealAnalysis.pdf#page=161)
 * [48 Formal proofs · 162](books/RealAnalysis.pdf#page=162)
 * [49 Sine, cosine and tangent · 163](books/RealAnalysis.pdf#page=163)
 * [49 Examples and exercises · 164](books/RealAnalysis.pdf#page=164)
 * [49 Formal proofs · 165](books/RealAnalysis.pdf#page=165)
 * [50 Local inverses and roots · 166](books/RealAnalysis.pdf#page=166)
 * [50 Examples and exercises · 167](books/RealAnalysis.pdf#page=167)
 * [50 Formal proofs · 168](books/RealAnalysis.pdf#page=168)

Read the nested cube in Example 46.3 on page 155 from the inside out.
Write $`u=a^2+1` and $`v=2a+h`. The inner value changes by $`hv`.
Expand the cube and separate its linear term. The explicit remainder
contains two powers of the increment, while the linear coefficient is
the product of the two rates in the example.
-/

theorem nestedCubeExpansion (a h : Rat) :
    let u := a^2 + 1
    let v := 2*a + h
    ((a+h)^2 + 1)^3 - u^3 =
      h * (3*u^2 * (2*a)) + h^2 * (3*u^2 + 3*u*v^2 + h*v^3) := by
  dsimp only
  grind

/-!
## 11. Mean value principles

[Read pages 169–184](books/RealAnalysis.pdf#page=169)

 * [51 Fermat’s principle at an extremum · 170](books/RealAnalysis.pdf#page=170)
 * [51 Examples and exercises · 171](books/RealAnalysis.pdf#page=171)
 * [51 Formal proofs · 172](books/RealAnalysis.pdf#page=172)
 * [52 Rolle’s theorem and separated roots · 173](books/RealAnalysis.pdf#page=173)
 * [52 Examples and exercises · 174](books/RealAnalysis.pdf#page=174)
 * [52 Formal proofs · 175](books/RealAnalysis.pdf#page=175)
 * [53 Mean values and chord slopes · 176](books/RealAnalysis.pdf#page=176)
 * [53 Examples and exercises · 177](books/RealAnalysis.pdf#page=177)
 * [53 Formal proofs · 178](books/RealAnalysis.pdf#page=178)
 * [54 Monotonicity and sign tests · 179](books/RealAnalysis.pdf#page=179)
 * [54 Examples and exercises · 180](books/RealAnalysis.pdf#page=180)
 * [54 Formal proofs · 181](books/RealAnalysis.pdf#page=181)
 * [55 How derivative bounds control error · 182](books/RealAnalysis.pdf#page=182)
 * [55 Examples and exercises · 183](books/RealAnalysis.pdf#page=183)
 * [55 Formal proofs · 184](books/RealAnalysis.pdf#page=184)

Exercise 51.4 on page 171 asks for a direct minimum test for the square
function. If the argument is negative, negate both factors in the product.
In either case multiplication of nonnegative rationals gives a lower
bound of zero, valid on the entire rational line.
-/

theorem squareMinimum (x : Rat) : (0 : Rat)^2 ≤ x^2 := by
  by_cases h : 0 ≤ x
  · have := Rat.mul_nonneg h h
    grind
  · have k : 0 ≤ -x := by grind
    have := Rat.mul_nonneg k k
    grind

/-!
## 12. Curvature and approximation

[Read pages 185–200](books/RealAnalysis.pdf#page=185)

 * [56 Curvature at a stationary point · 186](books/RealAnalysis.pdf#page=186)
 * [56 Examples and exercises · 187](books/RealAnalysis.pdf#page=187)
 * [56 Formal proofs · 188](books/RealAnalysis.pdf#page=188)
 * [57 Convexity and supporting lines · 189](books/RealAnalysis.pdf#page=189)
 * [57 Examples and exercises · 190](books/RealAnalysis.pdf#page=190)
 * [57 Formal proofs · 191](books/RealAnalysis.pdf#page=191)
 * [58 L’Hôpital’s rule for two vanishing terms · 192](books/RealAnalysis.pdf#page=192)
 * [58 Examples and exercises · 193](books/RealAnalysis.pdf#page=193)
 * [58 Formal proofs · 194](books/RealAnalysis.pdf#page=194)
 * [59 Taylor polynomials and the remainder · 195](books/RealAnalysis.pdf#page=195)
 * [59 Examples and exercises · 196](books/RealAnalysis.pdf#page=196)
 * [59 Formal proofs · 197](books/RealAnalysis.pdf#page=197)
 * [60 Certifying approximation errors · 198](books/RealAnalysis.pdf#page=198)
 * [60 Examples and exercises · 199](books/RealAnalysis.pdf#page=199)
 * [60 Formal proofs · 200](books/RealAnalysis.pdf#page=200)

The cubic in Exercise 56.5 on page 187 has vanishing linear and quadratic
terms at zero. Inspect the signs on opposite sides of the origin. Every
positive radius contains a positive input at half the radius and its
negative reflection. Their cubes lie on opposite sides of zero, ruling
out a local extremum.
-/

theorem cubeCrosses (r : Rat) (hr : 0 < r) :
    ∃ t : Rat, 0 < t ∧ t < r ∧ (-t)^3 < 0 ∧ 0 < t^3 := by
  have step : 0 < r/2 := by grind
  have hp := Rat.mul_pos (Rat.mul_pos step step) step
  exact ⟨r/2, step, by grind, by grind, by grind⟩

/-!
## 13. From samples to integrals

[Read pages 201–216](books/RealAnalysis.pdf#page=201)

 * [61 Partitions and tagged sums · 202](books/RealAnalysis.pdf#page=202)
 * [61 Examples and exercises · 203](books/RealAnalysis.pdf#page=203)
 * [61 Formal proofs · 204](books/RealAnalysis.pdf#page=204)
 * [62 The Darboux gap · 205](books/RealAnalysis.pdf#page=205)
 * [62 Examples and exercises · 206](books/RealAnalysis.pdf#page=206)
 * [62 Formal proofs · 207](books/RealAnalysis.pdf#page=207)
 * [63 Riemann integrability of continuous functions · 208](books/RealAnalysis.pdf#page=208)
 * [63 Examples and exercises · 209](books/RealAnalysis.pdf#page=209)
 * [63 Formal proofs · 210](books/RealAnalysis.pdf#page=210)
 * [64 Orientation and additivity · 211](books/RealAnalysis.pdf#page=211)
 * [64 Examples and exercises · 212](books/RealAnalysis.pdf#page=212)
 * [64 Formal proofs · 213](books/RealAnalysis.pdf#page=213)
 * [65 Order and absolute error · 214](books/RealAnalysis.pdf#page=214)
 * [65 Examples and exercises · 215](books/RealAnalysis.pdf#page=215)
 * [65 Formal proofs · 216](books/RealAnalysis.pdf#page=216)

The two cells in Exercises 61.4 and 61.5 on page 203 each have width
one half. Keep the weights fixed and move the two tags from the left
endpoints to the midpoints, then to the right endpoints. For the square
function these three finite approximations are all different.
-/

def twoCell (x y : Rat) : Rat := (x^2 + y^2) / 2

theorem threeSamples :
    twoCell 0 (1/2) = 1/8 ∧ twoCell (1/4) (3/4) = 5/16 ∧ twoCell (1/2) 1 = 5/8 := by
  unfold twoCell
  constructor
  · grind
  · constructor <;> grind

/-!
## 14. The two directions of calculus

[Read pages 217–232](books/RealAnalysis.pdf#page=217)

 * [66 Differentiating accumulated area · 218](books/RealAnalysis.pdf#page=218)
 * [66 Examples and exercises · 219](books/RealAnalysis.pdf#page=219)
 * [66 Formal proofs · 220](books/RealAnalysis.pdf#page=220)
 * [67 The fundamental theorem of calculus · 221](books/RealAnalysis.pdf#page=221)
 * [67 Examples and exercises · 222](books/RealAnalysis.pdf#page=222)
 * [67 Formal proofs · 223](books/RealAnalysis.pdf#page=223)
 * [68 Integration by parts · 224](books/RealAnalysis.pdf#page=224)
 * [68 Examples and exercises · 225](books/RealAnalysis.pdf#page=225)
 * [68 Formal proofs · 226](books/RealAnalysis.pdf#page=226)
 * [69 Substitution and changing endpoints · 227](books/RealAnalysis.pdf#page=227)
 * [69 Examples and exercises · 228](books/RealAnalysis.pdf#page=228)
 * [69 Formal proofs · 229](books/RealAnalysis.pdf#page=229)
 * [70 The integral mean value theorem · 230](books/RealAnalysis.pdf#page=230)
 * [70 Examples and exercises · 231](books/RealAnalysis.pdf#page=231)
 * [70 Formal proofs · 232](books/RealAnalysis.pdf#page=232)

Example 66.3 on page 219 studies the rate at three of the accumulated area
under the square function. Take the known area formula $`t^3/3` and expand
the increase from three to $`3+h`. The term linear in the increment is nine
times that increment. Reversing the orientation negates the entire change,
as in Exercise 66.5.
-/

def squareArea (t : Rat) : Rat := t^3 / 3

theorem areaIncrement (h : Rat) :
    squareArea (3+h) - squareArea 3 = 9*h + h^2 * (3 + h/3) := by
  unfold squareArea
  grind

/-!
## 15. Tails and numerical integration

[Read pages 233–248](books/RealAnalysis.pdf#page=233)

 * [71 Logarithmic area and scaling · 234](books/RealAnalysis.pdf#page=234)
 * [71 Examples and exercises · 235](books/RealAnalysis.pdf#page=235)
 * [71 Formal proofs · 236](books/RealAnalysis.pdf#page=236)
 * [72 Trigonometric area and energy · 237](books/RealAnalysis.pdf#page=237)
 * [72 Examples and exercises · 238](books/RealAnalysis.pdf#page=238)
 * [72 Formal proofs · 239](books/RealAnalysis.pdf#page=239)
 * [73 Improper integrals at infinity · 240](books/RealAnalysis.pdf#page=240)
 * [73 Examples and exercises · 241](books/RealAnalysis.pdf#page=241)
 * [73 Formal proofs · 242](books/RealAnalysis.pdf#page=242)
 * [74 Power tails and the critical exponent · 243](books/RealAnalysis.pdf#page=243)
 * [74 Examples and exercises · 244](books/RealAnalysis.pdf#page=244)
 * [74 Formal proofs · 245](books/RealAnalysis.pdf#page=245)
 * [75 Trapezoidal quadrature · 246](books/RealAnalysis.pdf#page=246)
 * [75 Examples and exercises · 247](books/RealAnalysis.pdf#page=247)
 * [75 Formal proofs · 248](books/RealAnalysis.pdf#page=248)

Exercise 75.5 on page 247 asks why the trapezoid rule integrates the
identity function exactly. Multiply the width by the average of the
endpoint heights and factor the difference of two squares. For comparison,
the same panel on the unit interval overestimates the area under the square
function by one sixth, as in Exercise 75.4.
-/

def trapezoid (f : Rat → Rat) (a b : Rat) : Rat := (b-a) * (f a + f b) / 2

theorem exactForIdentity (a b : Rat) :
    trapezoid (fun x => x) a b = b^2/2 - a^2/2 := by
  unfold trapezoid
  grind

theorem squareError : trapezoid (fun x => x^2) 0 1 - 1/3 = 1/6 := by
  unfold trapezoid
  grind

/-!
## 16. Uniform limits and a final sum

[Read pages 249–264](books/RealAnalysis.pdf#page=249)

 * [76 Uniform convergence · 250](books/RealAnalysis.pdf#page=250)
 * [76 Examples and exercises · 251](books/RealAnalysis.pdf#page=251)
 * [76 Formal proofs · 252](books/RealAnalysis.pdf#page=252)
 * [77 The Weierstrass M-test · 253](books/RealAnalysis.pdf#page=253)
 * [77 Examples and exercises · 254](books/RealAnalysis.pdf#page=254)
 * [77 Formal proofs · 255](books/RealAnalysis.pdf#page=255)
 * [78 Integrating a uniform limit · 256](books/RealAnalysis.pdf#page=256)
 * [78 Examples and exercises · 257](books/RealAnalysis.pdf#page=257)
 * [78 Formal proofs · 258](books/RealAnalysis.pdf#page=258)
 * [79 A finite expansion of the reciprocal · 259](books/RealAnalysis.pdf#page=259)
 * [79 Examples and exercises · 260](books/RealAnalysis.pdf#page=260)
 * [79 Formal proofs · 261](books/RealAnalysis.pdf#page=261)
 * [80 The alternating harmonic sum · 262](books/RealAnalysis.pdf#page=262)
 * [80 Examples and exercises · 263](books/RealAnalysis.pdf#page=263)
 * [80 Formal proofs · 264](books/RealAnalysis.pdf#page=264)

Exercise 76.5 on page 251 considers the functions $`x/(n+1)`.
A uniform threshold for tolerance one must work for every input at once.
At the proposed threshold choose the input equal to the denominator.
The quotient equals one, so even the strict upper error bound fails.
This counterexample already works on the rational line.
-/

theorem noUniformThreshold :
    ¬ ∃ N : Nat, ∀ n : Nat, N ≤ n → ∀ x : Rat, x / ((n : Rat)+1) < 1 := by
  rintro ⟨N, close⟩
  have h := close N (Nat.le_refl N) (1 * ((N : Rat)+1))
  have pos : 0 ≤ (N : Rat) := Rat.natCast_nonneg
  have ne : (N : Rat) + 1 ≠ 0 := by grind
  rw [Rat.mul_div_cancel ne] at h
  grind

/-!
## Further reading and reference

 * [Revision paper 1 · 265](books/RealAnalysis.pdf#page=265)
 * [Revision paper 2 · 266](books/RealAnalysis.pdf#page=266)
 * [Revision paper 3 · 267](books/RealAnalysis.pdf#page=267)
 * [Revision paper 4 · 268](books/RealAnalysis.pdf#page=268)
 * [Subject index 1 · 269](books/RealAnalysis.pdf#page=269)
 * [Subject index 2 · 270](books/RealAnalysis.pdf#page=270)
 * [Subject index 3 · 271](books/RealAnalysis.pdf#page=271)
 * [Reading alongside Tao · 272](books/RealAnalysis.pdf#page=272)
 * [Verification record · 273](books/RealAnalysis.pdf#page=273)
-/

end MathBooks.RealAnalysis
