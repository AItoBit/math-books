import Std

namespace MathBooks.Discrete

/-!
# Discrete Mathematics with Lean 4

Year 1 · Semester 1 · 212 pages · [Open book](books/Discrete.pdf#page=1)

 * [Contents · 2](books/Discrete.pdf#page=2)
 * [A first proof in Lean · 3](books/Discrete.pdf#page=3)
 * [Reading the notation · 4](books/Discrete.pdf#page=4)
 * [Choosing a proof method · 5](books/Discrete.pdf#page=5)
 * [Using this book · 6](books/Discrete.pdf#page=6)
-/

/-!
## 1. Logic and proofs

[Read pages 7–25](books/Discrete.pdf#page=7)

 * [1.1 What makes a conditional true? · 8](books/Discrete.pdf#page=8)
 * [1.2 Turning a specification into rules · 10](books/Discrete.pdf#page=10)
 * [1.3 Equivalent formulas and valid rewrites · 12](books/Discrete.pdf#page=12)
 * [1.4 Predicates, domains and witnesses · 14](books/Discrete.pdf#page=14)
 * [1.5 Who gets to choose first? · 16](books/Discrete.pdf#page=16)
 * [1.6 Reasoning by cases and resolution · 18](books/Discrete.pdf#page=18)
 * [1.7 Direct proofs with parity witnesses · 20](books/Discrete.pdf#page=20)
 * [1.8 Choosing a proof strategy · 22](books/Discrete.pdf#page=22)
 * [1.R Matching a single report · 24](books/Discrete.pdf#page=24)

The telescope in section 1.2 exposes its sensor exactly when both checks pass.
To block exposure, use just the forward implication. The proof never needs to
decide whether the shutter is open.
-/
def policy (expose shutter stable : Prop) : Prop :=
  expose ↔ shutter ∧ stable

theorem blockExposure {e s m : Prop} (h : policy e s m) (fault : ¬s ∨ ¬m) : ¬e := by
  intro he
  obtain ⟨hs, hm⟩ := h.mp he
  exact fault.elim (fun f ↦ f hs) (fun f ↦ f hm)

/-!
## 2. Sets, functions and matrices

[Read pages 26–40](books/Discrete.pdf#page=26)

 * [2.1 Sets as membership tests · 27](books/Discrete.pdf#page=27)
 * [2.2 Combining sets through a map · 29](books/Discrete.pdf#page=29)
 * [2.3 Functions that can be undone · 31](books/Discrete.pdf#page=31)
 * [2.4 Sequences and finite sums · 33](books/Discrete.pdf#page=33)
 * [2.5 Cardinality and the diagonal argument · 35](books/Discrete.pdf#page=35)
 * [2.6 Matrices as transformations · 37](books/Discrete.pdf#page=37)
 * [2.R Interleaving two sequences · 39](books/Discrete.pdf#page=39)

In section 2.3 the undo operation comes after the forward map.
Apply it to two equal outputs. The recovery law then rewrites both sides,
even when some outputs of the target type are unreachable.
-/
theorem recoverInputs {A B : Type} (f : A → B) (g : B → A)
    (undo : ∀ a, g (f a) = a) {x y : A} (h : f x = f y) : x = y := by
  have eq := congrArg g h
  rwa [undo, undo] at eq

/-!
## 3. Algorithms and growth

[Read pages 41–49](books/Discrete.pdf#page=41)

 * [3.1 A search with a precise contract · 42](books/Discrete.pdf#page=42)
 * [3.2 Growth bounds with explicit witnesses · 44](books/Discrete.pdf#page=44)
 * [3.3 Counting comparisons exactly · 46](books/Discrete.pdf#page=46)
 * [3.R A binary search guarantee · 48](books/Discrete.pdf#page=48)

Section 3.1 gives a search routine two jobs. A successful answer must certify
membership, and every occurrence must lead to success. Induction on the input
handles both directions together.
-/
def search (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => k == x || search k xs

theorem searchSpec (k : Nat) (xs : List Nat) : search k xs = true ↔ k ∈ xs := by
  induction xs with
  | nil => simp [search]
  | cons x xs ih => simp [search, ih]

/-!
## 4. Number theory and cryptography

[Read pages 50–64](books/Discrete.pdf#page=50)

 * [4.1 Divisibility and remainders · 51](books/Discrete.pdf#page=51)
 * [4.2 Binary digits and a decoding algorithm · 53](books/Discrete.pdf#page=53)
 * [4.3 Primes and common divisors · 55](books/Discrete.pdf#page=55)
 * [4.4 Solving a linear congruence · 57](books/Discrete.pdf#page=57)
 * [4.5 Memory banks and periodic collisions · 59](books/Discrete.pdf#page=59)
 * [4.6 Correctness of reversible encoding · 61](books/Discrete.pdf#page=61)
 * [4.R Synchronizing two clocks · 63](books/Discrete.pdf#page=63)

The tray problem in section 4.1 asks for a packing witness. If two orders
already fit whole trays, combine the two tray counts. This argument also
covers a tray size of zero, where both orders must be empty.
-/
theorem combineOrders {d x y : Nat} (hx : d ∣ x) (hy : d ∣ y) : d ∣ x + y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (Nat.mul_add d a b).symm⟩

/-!
## 5. Induction and recursion

[Read pages 65–77](books/Discrete.pdf#page=65)

 * [5.1 Building squares one border at a time · 66](books/Discrete.pdf#page=66)
 * [5.2 Strong induction and the first gap · 68](books/Discrete.pdf#page=68)
 * [5.3 Proofs that follow a tree · 70](books/Discrete.pdf#page=70)
 * [5.4 Exponentiation by repeated squaring · 72](books/Discrete.pdf#page=72)
 * [5.5 Finding an invariant for an accumulator · 74](books/Discrete.pdf#page=74)
 * [5.R Compiling arithmetic expressions · 76](books/Discrete.pdf#page=76)

In section 5.1 a new square grows by two strips and one corner. Unfolding
the recurrence exposes the smaller square, precisely the term the induction
hypothesis can replace.
-/
def borderSum : Nat → Nat
  | 0 => 0
  | n + 1 => borderSum n + 2 * n + 1

theorem squareTiles (n : Nat) : borderSum n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [borderSum, ih]
    grind

/-!
## 6. Counting

[Read pages 78–92](books/Discrete.pdf#page=78)

 * [6.1 Counting choices by construction · 79](books/Discrete.pdf#page=79)
 * [6.2 When some box must overflow · 81](books/Discrete.pdf#page=81)
 * [6.3 Ordering a selection · 83](books/Discrete.pdf#page=83)
 * [6.4 Summing a row of Pascal’s triangle · 85](books/Discrete.pdf#page=85)
 * [6.5 Repetition and separators · 87](books/Discrete.pdf#page=87)
 * [6.6 Generating subsets without guessing · 89](books/Discrete.pdf#page=89)
 * [6.R Counting competing pairs · 91](books/Discrete.pdf#page=91)

Pair every fabric with every cut as in section 6.1. A repeated label
still occupies its own position in the list. The product counts choices
of positions, so no hypothesis about distinct labels is needed.
-/
def catalogue {A B : Type} (xs : List A) (ys : List B) :=
  xs.flatMap fun x ↦ ys.map fun y ↦ (x, y)

theorem catalogueSize {A B : Type} (xs : List A) (ys : List B) :
    (catalogue xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [catalogue]
  | cons x xs ih =>
    unfold catalogue at *
    simp [ih, Nat.add_mul, Nat.add_comm]

/-!
## 7. Discrete probability

[Read pages 93–103](books/Discrete.pdf#page=93)

 * [7.1 From counts to probability · 94](books/Discrete.pdf#page=94)
 * [7.2 Conditioning and independence · 96](books/Discrete.pdf#page=96)
 * [7.3 Bayes’ rule and base rates · 98](books/Discrete.pdf#page=98)
 * [7.4 Expectation and spread · 100](books/Discrete.pdf#page=100)
 * [7.R Dependence in a pair of trials · 102](books/Discrete.pdf#page=102)

For the sorter in section 7.3, picture 100 marked and 9900 unmarked objects.
The sorter flags 95 marked objects and 99 unmarked ones. Despite a 95 percent
detection rate, fewer than half of the flagged objects carry a mark.
-/
theorem markedAmongFlags : 2 * 95 < 95 + 99 := by decide

/-!
## 8. Advanced counting techniques

[Read pages 104–118](books/Discrete.pdf#page=104)

 * [8.1 A recurrence from the first tile · 105](books/Discrete.pdf#page=105)
 * [8.2 Finding and certifying a closed form · 107](books/Discrete.pdf#page=107)
 * [8.3 The cost of merging equal halves · 109](books/Discrete.pdf#page=109)
 * [8.4 Generating functions as coefficient rules · 111](books/Discrete.pdf#page=111)
 * [8.5 Correcting a double count · 113](books/Discrete.pdf#page=113)
 * [8.6 A sieve for periodic schedules · 115](books/Discrete.pdf#page=115)
 * [8.R A generating function for tilings · 117](books/Discrete.pdf#page=117)

Section 8.1 splits tilings by the first tile. Removing a square leaves one
fewer cell, while removing a domino leaves two fewer. Count the empty strip
once so that a single domino contributes a valid tiling.
-/
def strips : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => strips (n + 1) + strips n

theorem extendStrip (n : Nat) : strips n ≤ strips (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    change strips (n + 1) ≤ strips (n + 1) + strips n
    exact Nat.le_add_right _ _

/-!
## 9. Relations

[Read pages 119–133](books/Discrete.pdf#page=119)

 * [9.1 How far does symmetry take us? · 120](books/Discrete.pdf#page=120)
 * [9.2 Projecting and rejoining a table · 122](books/Discrete.pdf#page=122)
 * [9.3 Matrices of possible moves · 124](books/Discrete.pdf#page=124)
 * [9.4 Closing a relation under walks · 126](books/Discrete.pdf#page=126)
 * [9.5 Classifying by a shared label · 128](books/Discrete.pdf#page=128)
 * [9.6 Ordering resource requests · 130](books/Discrete.pdf#page=130)
 * [9.R From round trips to an order · 132](books/Discrete.pdf#page=132)

Section 9.5 defines a class by a common label. An element in the
intersection provides a bridge between the two labels. The entire
membership tests must agree.
-/
theorem sameClass {A B : Type} (label : A → B) (x y z : A)
    (hx : label x = label z) (hy : label y = label z) :
    ∀ w, label w = label x ↔ label w = label y := by
  intro w
  rw [hx, hy]

/-!
## 10. Graphs

[Read pages 134–152](books/Discrete.pdf#page=134)

 * [10.1 Turning reports into edges · 135](books/Discrete.pdf#page=135)
 * [10.2 Bipartite graphs and forbidden triangles · 137](books/Discrete.pdf#page=137)
 * [10.3 Relabeling an adjacency matrix · 139](books/Discrete.pdf#page=139)
 * [10.4 Cuts that rule out a route · 141](books/Discrete.pdf#page=141)
 * [10.5 Tracking edges and tracking vertices · 143](books/Discrete.pdf#page=143)
 * [10.6 Lower bounds for shortest paths · 145](books/Discrete.pdf#page=145)
 * [10.7 Euler counts and planar obstructions · 147](books/Discrete.pdf#page=147)
 * [10.8 Coloring a conflict graph · 149](books/Discrete.pdf#page=149)
 * [10.R Counting every handshake twice · 151](books/Discrete.pdf#page=151)

In section 10.2 every edge switches sides. If the first two edges of
a triangle switch sides, their outer endpoints have the same color.
A third edge between them would violate the coloring rule.
-/
theorem noTriangle {V : Type} (edge : V → V → Prop) (side : V → Bool)
    (cross : ∀ x y, edge x y → side x ≠ side y) (a b c : V)
    (ab : edge a b) (bc : edge b c) : ¬edge c a := by
  intro ca
  have h₁ := cross a b ab
  have h₂ := cross b c bc
  have h₃ := cross c a ca
  cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> grind

/-!
## 11. Trees

[Read pages 153–165](books/Discrete.pdf#page=153)

 * [11.1 How many leaves can a tree have? · 154](books/Discrete.pdf#page=154)
 * [11.2 What can binary questions distinguish? · 156](books/Discrete.pdf#page=156)
 * [11.3 Traversal and reflection · 158](books/Discrete.pdf#page=158)
 * [11.4 Certifying a spanning tree by ranks · 160](books/Discrete.pdf#page=160)
 * [11.5 Optimizing a three-station network · 162](books/Discrete.pdf#page=162)
 * [11.R A capacity law for binary codes · 164](books/Discrete.pdf#page=164)

Reflection in section 11.3 exchanges the two recursive calls at every
node. Reflect twice to restore the branch order. The induction hypotheses
then restore the subtrees, including every label.
-/
inductive Tree where
  | empty
  | node (left : Tree) (label : Nat) (right : Tree)

def mirror : Tree → Tree
  | .empty => .empty
  | .node l x r => .node (mirror r) x (mirror l)

theorem mirrorTwice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | empty => rfl
  | node l x r il ir => simp [mirror, il, ir]

/-!
## 12. Boolean algebra

[Read pages 166–176](books/Discrete.pdf#page=166)

 * [12.1 Functions on bits · 167](books/Discrete.pdf#page=167)
 * [12.2 From a table to a formula · 169](books/Discrete.pdf#page=169)
 * [12.3 A universal gate and a half adder · 171](books/Discrete.pdf#page=171)
 * [12.4 Removing redundant gates · 173](books/Discrete.pdf#page=173)
 * [12.R A verified ripple-carry adder · 175](books/Discrete.pdf#page=175)

The four gates of section 12.3 share the first NAND result.
Try equal inputs and then unequal inputs. Splitting both Boolean
variables checks every row of the exclusive-or truth table.
-/
def nand (x y : Bool) : Bool := !(x && y)

def fourGates (x y : Bool) : Bool :=
  let t := nand x y
  nand (nand x t) (nand y t)

theorem xorCircuit (x y : Bool) : fourGates x y = (x != y) := by
  cases x <;> cases y <;> rfl

/-!
## 13. Models of computation

[Read pages 177–189](books/Discrete.pdf#page=177)

 * [13.1 Words, grammars and derivations · 178](books/Discrete.pdf#page=178)
 * [13.2 A transducer that remembers one bit · 180](books/Discrete.pdf#page=180)
 * [13.3 Recognizers and concatenation · 182](books/Discrete.pdf#page=182)
 * [13.4 Combining language recognizers · 184](books/Discrete.pdf#page=184)
 * [13.5 A tape, a head and a transition · 186](books/Discrete.pdf#page=186)
 * [13.R Why a fixed memory cannot count unboundedly · 188](books/Discrete.pdf#page=188)

The edge detector of section 13.2 stores the previous bit. Each input
produces exactly one output, even when the signal stays constant. Keep
the previous bit general during induction because the recursive call
updates it.
-/
def changes (previous : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (previous != b) :: changes b bs

theorem oneOutputPerBit (previous : Bool) (bits : List Bool) :
    (changes previous bits).length = bits.length := by
  induction bits generalizing previous with
  | nil => rfl
  | cons b bs ih => simp [changes, ih]

/-!
## Further reading and reference

 * [Appendices / Mathematical toolkit · 190](books/Discrete.pdf#page=190)
 * [A Order, arithmetic and assumptions · 191](books/Discrete.pdf#page=191)
 * [B Powers and integer logarithms · 193](books/Discrete.pdf#page=193)
 * [C From pseudocode to recursion · 195](books/Discrete.pdf#page=195)
 * [Supplement / Further proofs · 197](books/Discrete.pdf#page=197)
 * [E.1 A prime beyond every bound · 198](books/Discrete.pdf#page=198)
 * [E.2 The binomial theorem in two variables · 200](books/Discrete.pdf#page=200)
 * [E.3 Fibonacci addition and square sums · 202](books/Discrete.pdf#page=202)
 * [E.4 Pigeonholes for finite state spaces · 204](books/Discrete.pdf#page=204)
 * [E.5 Three readings of one binary word · 206](books/Discrete.pdf#page=206)
 * [E.6 Every finite recognizer fails on some short input · 208](books/Discrete.pdf#page=208)
 * [Subject index · 210](books/Discrete.pdf#page=210)
 * [Sources and verification · 212](books/Discrete.pdf#page=212)
-/

end MathBooks.Discrete
