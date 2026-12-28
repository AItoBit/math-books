import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A12

/-!
# Geometric Representation Theory

Draw three points on a sheet of paper. Give an assistant permission to exchange the first two points or the last two. Suppose an observer scores each ordered pair of points, and the scores never change when the assistant moves both entries together. How many numbers should the observer write down?

Our route into geometric representation theory begins with relative position. A flag records nested subspaces. Two flags have a relative position that survives a simultaneous change of coordinates. We will first study this question in a finite configuration, where we can see every entry of the table. Later we will connect the table to lines in a plane and to operators that count paths.

We assume familiarity with functions and natural numbers, including zero. An ordered pair distinguishes the source from the target. A kernel here is just an assignment of a natural number to each ordered pair. Keeping counts nonnegative lets us study incidence before introducing scalar subtraction.

# 1. What survives relabeling?

Let X consist of points a, b and c. Let s exchange a and b and let t exchange b and c, leaving the remaining point in place each time. A kernel K is invariant when applying either move simultaneously to its two arguments preserves its value. A diagonal entry uses a point twice. Every other entry is called off the diagonal.
-/

inductive X where
  | a | b | c
  deriving DecidableEq

open X
abbrev Kernel := X → X → Nat

def s : X → X | a => b | b => a | c => c
def t : X → X | a => a | b => c | c => b

def Invariant (K : Kernel) : Prop :=
  (∀ i j, K (s i) (s j) = K i j) ∧ (∀ i j, K (t i) (t j) = K i j)

/-!
**Theorem 1.1 · Two readings suffice.** If K is invariant, every diagonal entry equals K at the pair a,a and every off-diagonal entry equals K at a,b.

**Proof.** The diagonal moves from a to b by s and on to c by t. For pairs of distinct points, start at a,b. The move s gives b,a. Applying t to these two pairs gives a,c and c,a. Applying s to the last two gives b,c and c,b. This lists all six oriented pairs. Every step preserves the reading, so each list has a common value.
-/

theorem positions (K : Kernel) (h : Invariant K) (i j : X) :
    K i j = if i = j then K a a else K a b := by
  have bb : K b b = K a a := h.1 a a
  have cc : K c c = K b b := h.2 b b
  have ba : K b a = K a b := h.1 a b
  have ac : K a c = K a b := h.2 a b
  have ca : K c a = K b a := h.2 b a
  have bc : K b c = K a c := h.1 a c
  have cb : K c b = K c a := h.1 c a
  cases i <;> cases j <;> simp [bb, cc, ba, ac, ca, bc, cb]

/-!
**Exercise 1.2 · Are the readings independent?** Given arbitrary natural numbers d and e, construct an invariant kernel whose readings at a,a and a,b are respectively d and e.

**Solution.** Assign d when the inputs coincide and e otherwise. For each exchange the three equal pairs remain equal and the six unequal pairs remain unequal. Evaluating the two requested entries gives d and e in that order. We check the exchanges directly, so the reasoning does not depend on an unproved classification of permutations.
-/

theorem realize (d e : Nat) :
    ∃ K, Invariant K ∧ K a a = d ∧ K a b = e := by
  refine ⟨fun i j => if i = j then d else e, ?_, rfl, rfl⟩
  constructor <;> intro i j <;> cases i <;> cases j <;> rfl


/-!
# 2. The three flags

Our plane has coordinates in the field with two elements. Write its elements as bits, with false for zero and true for one. Addition is exclusive or, which records whether the bits differ. Multiplication is the usual product of zero and one. A vector is an ordered pair of bits. A line here means all scalar multiples of a single nonzero vector, and a complete flag in this plane is the chain from the zero subspace through such a line to the whole plane.

Before turning points into lines, check that we lose no information by specifying just one nonzero vector on each line. Write O for the zero vector. The operation scale below implements the two possible scalar multiplications.
-/

abbrev Vec := Bool × Bool
def O : Vec := (false,false)
def scale (k : Bool) (v : Vec) : Vec := if k then v else O
def OnLine (v w : Vec) : Prop := ∃ k, scale k v = w

/-!
**Lemma 2.1 · A short line.** If v is nonzero, its line contains exactly O and v, and these points are distinct.

**Proof.** A scalar is either zero, giving O, or one, giving v. Conversely the same two choices realize the indicated points. The nonzero hypothesis distinguishes them. In particular a search for nonzero points of this line has just one possible outcome.
-/

theorem shortLine (v : Vec) (h : v ≠ O) :
    O ≠ v ∧ ∀ w, OnLine v w ↔ w = O ∨ w = v := by
  refine ⟨Ne.symm h, ?_⟩
  intro w
  constructor
  · rintro ⟨k, rfl⟩
    cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-!
Assign the two coordinate vectors to a and b, and their sum to c. The word projective refers here to replacing each nonzero vector by the line it spans.
-/

def rep : X → Vec
  | a => (true,false)
  | b => (false,true)
  | c => (true,true)

/-!
**Theorem 2.2 · Coordinates for flags.** Every representative is nonzero. Each nonzero vector occurs as the representative of exactly one of the three labels.

**Proof.** Each listed pair has at least one true bit. Of the four possible bit pairs, the all-false pair is excluded. For the other three take a, b or c according to the display. To check uniqueness compare a candidate label with the specified pair. The two wrong labels each disagree in at least one coordinate.
-/

theorem coordinates :
    (∀ i, rep i ≠ O) ∧ ∀ v, v ≠ O →
      ∃ i, rep i = v ∧ ∀ j, rep j = v → j = i := by
  constructor
  · intro i
    cases i <;> decide
  · rintro ⟨x,y⟩ h
    cases x <;> cases y
    · exact (h rfl).elim
    · exact ⟨b,rfl,by intro j; cases j <;> decide⟩
    · exact ⟨a,rfl,by intro j; cases j <;> decide⟩
    · exact ⟨c,rfl,by intro j; cases j <;> decide⟩

/-!
Consider the coordinate interchange and the operation that adds the second bit to the first. We use the following names for the two maps.
-/

def swap (v : Vec) : Vec := (v.2,v.1)
def shear (v : Vec) : Vec := (v.1 ^^ v.2,v.2)

/-!
**Exercise 2.3 · Find the two matrices.** Show that interchanging coordinates realizes s on representatives, and adding the second coordinate to the first while retaining the second realizes t. Check that both operations undo themselves on the entire plane.

**Solution.** Interchange exchanges the two coordinate vectors and fixes their sum. The addition leaves the first coordinate vector unchanged because its second bit is zero. It toggles the first bit on both other representatives, exchanging b and c. Interchanging twice restores the order. In the second operation the controlling bit never changes, so it triggers either zero toggles or two. This also covers the origin.
-/

theorem actions :
    (∀ i, swap (rep i) = rep (s i) ∧ shear (rep i) = rep (t i)) ∧
    (∀ v, swap (swap v) = v ∧ shear (shear v) = v) := by
  constructor
  · intro i
    cases i <;> decide
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> decide

/-!
# 3. Counting intermediate flags

A correspondence prescribes which outputs may follow a given input. Record a permitted transition with a one and a forbidden transition with a zero. More generally a natural number counts choices. To follow K by L, multiply the counts for the two legs through each possible middle flag and add over the middle flags. This operation on kernels is convolution.

The diagonal kernel I permits only staying in place. Its companion T permits every change of flag but forbids standing still. We will calculate two steps of T without making a nine-entry multiplication table by hand.
-/

def conv (K L : Kernel) (i j : X) : Nat :=
  K i a * L a j + K i b * L b j + K i c * L c j

def I (i j : X) : Nat := if i = j then 1 else 0
def T (i j : X) : Nat := if i = j then 0 else 1

/-!
**Theorem 3.1 · Closure.** The convolution of any two invariant kernels is invariant.

**Proof.** Move the two outside flags by s. In the summand for middle flag a, think of a as the image of b. Invariance removes s from both legs, leaving the old summand for b. Likewise b contributes the old term for a, while c keeps its old term. The total is unchanged. For t the same inspection retains the first summand and exchanges the last two. Commutativity and associativity of addition finish the argument.
-/

theorem closed (K L : Kernel) (h : Invariant K) (k : Invariant L) :
    Invariant (conv K L) := by
  constructor
  · intro i j
    change K (s i) (s b) * L (s b) (s j) +
      K (s i) (s a) * L (s a) (s j) +
      K (s i) (s c) * L (s c) (s j) = conv K L i j
    simp only [h.1, k.1, conv]
    ac_rfl
  · intro i j
    change K (t i) (t a) * L (t a) (t j) +
      K (t i) (t c) * L (t c) (t j) +
      K (t i) (t b) * L (t b) (t j) = conv K L i j
    simp only [h.2, k.2, conv]
    ac_rfl

/-!
**Exercise 3.2 · The rank-one Hecke relation.** Express the convolution of T with itself as a combination of I and T. Use the answer to count the two-step walks from a to c.

**Solution.** To return to the initial flag choose either of the two others in the middle. For distinct endpoints the intermediate flag must be different from both. Only the third flag works. Thus the coefficient of I is two and that of T is one. From a to c the unique intermediate flag is b. The computation below checks both the full relation and the requested entry.
-/

theorem quadratic :
    (∀ i j, conv T T i j = 2 * I i j + T i j) ∧ conv T T a c = 1 ∧
    (∀ j, T a j * T j c = 1 ↔ j = b) := by
  refine ⟨?_, rfl, ?_⟩
  · intro i j
    cases i <;> cases j <;> rfl
  · intro j
    cases j <;> decide


/-!
# 4. From a table to an operator

The two readings in Chapter 1 classify tables subject to two symmetries. Representation theory asks a related question about maps that respect symmetries. We can now move from one question to the other without losing the ability to compute.

Give each flag a weight in the natural numbers. Think of a weight function as a column of three numbers. A kernel K acts on a column by taking the weighted sum in each row. A relabeling r acts by reading the weight at the relabeled point. We call the operator equivariant for r if applying it after relabeling gives the same answer at every point as relabeling the result. Our arithmetic is the nonnegative counting model of this construction.
-/

abbrev Column := X → Nat

def act (K : Kernel) (w : Column) (i : X) : Nat :=
  K i a * w a + K i b * w b + K i c * w c

def Commutes (K : Kernel) (r : X → X) : Prop :=
  ∀ w i, act K (fun j => w (r j)) i = act K w (r i)

def spike (j : X) : Column := fun k => if k = j then 1 else 0

/-!
**Lemma 4.1 · Recovering a column.** Place weight one at j and zero elsewhere. The output at i of the operator associated to K is the entry in row i and column j.

**Proof.** Of the three terms in the defining sum, the one indexed by j is multiplied by one. The other two are multiplied by zero. Inspecting j in turn as a, b and c removes any ambiguity about the orientation of the kernel.
-/

theorem readEntry (K : Kernel) (i j : X) : act K (spike j) i = K i j := by
  cases j <;> simp [act, spike]

/-!
**Theorem 4.2 · The commuting operators.** A kernel is invariant exactly when its operator is equivariant for both s and t.

**Proof.** First suppose the table is invariant. In row s of i, rewrite the three column entries by applying s simultaneously to the row and column. They are the old entries in order b, a, c. Multiplying by the weights and exchanging the first two summands has precisely the effect of exchanging the first two weights. For t the order is a, c, b, so exchange the last two summands.

For the converse choose a spike at the image of j under s. Reading that spike after the exchange puts its sole unit back at j. This can be checked on the three inputs for each of the three choices of j. Commutation and the lemma equate the entry at i,j with the entry at the two moved points. The same test with t proves the second invariance condition. Thus testing all columns was more than necessary for this direction.
-/

theorem correspondence (K : Kernel) :
    Invariant K ↔ Commutes K s ∧ Commutes K t := by
  constructor
  · rintro ⟨hs,ht⟩
    constructor
    · intro w i
      change K i a * w b + K i b * w a + K i c * w c =
        K (s i) (s b) * w a + K (s i) (s a) * w b + K (s i) (s c) * w c
      rw [hs, hs, hs]
      ac_rfl
    · intro w i
      change K i a * w a + K i b * w c + K i c * w b =
        K (t i) (t a) * w a + K (t i) (t c) * w b + K (t i) (t b) * w c
      rw [ht, ht, ht]
      ac_rfl
  · rintro ⟨hs,ht⟩
    constructor
    · intro i j
      have pull : (fun k => spike (s j) (s k)) = spike j := by
        funext k
        cases j <;> cases k <;> rfl
      rw [← readEntry K (s i) (s j), ← hs, pull, readEntry]
    · intro i j
      have pull : (fun k => spike (t j) (t k)) = spike j := by
        funext k
        cases j <;> cases k <;> rfl
      rw [← readEntry K (t i) (t j), ← ht, pull, readEntry]

/-!
**Exercise 4.3 · Hearing the table.** Two operators commute with both exchanges. When applied to the spike at a, their outputs agree at a and b. Prove that the two underlying kernels are equal everywhere.

**Solution.** By the lemma, the measurements compare the entries at a,a and b,a. Both kernels are invariant by the theorem. Exchange a and b to convert equality at b,a into equality at a,b. We now have both readings from Theorem 1.1. Apply its formula separately to each kernel and substitute the two equalities. Equality at all pairs gives equality of the functions.
-/

theorem hearing (K L : Kernel) (hs : Commutes K s) (ht : Commutes K t)
    (ls : Commutes L s) (lt : Commutes L t)
    (d : act K (spike a) a = act L (spike a) a)
    (e : act K (spike a) b = act L (spike a) b) : K = L := by
  have hk := (correspondence K).mpr ⟨hs,ht⟩
  have hl := (correspondence L).mpr ⟨ls,lt⟩
  simp only [readEntry] at d e
  have off : K a b = L a b := (hk.1 a b).symm.trans (e.trans (hl.1 a b))
  funext i j
  rw [positions K hk i j, positions L hl i j, d, off]


/-!
# 5. Separating the constant direction

The counting model makes every contribution visible. It hides cancellation. To study a column with one positive entry and one negative entry we now allow integer weights. Integers are enough to see both the benefit of subtraction and a new difficulty, namely division by the number of flags.

Write mass for the sum of the three weights. Let N be the neighbor operator. At a given flag it returns the sum of the weights at the other two. This is the integer version of using the off-diagonal table T from Chapter 3. A constant column gives the same weight to each point.
-/

abbrev Weights := X → Int

def mass (w : Weights) := w a + w b + w c

def N (w : Weights) : Weights
  | a => w b + w c
  | b => w a + w c
  | c => w a + w b

/-!
**Theorem 5.1 · Two kinds of response.** The neighbor operator doubles a column exactly when it is constant. It negates a column exactly when its mass is zero.

**Proof.** At each point the neighbor sum plus the weight at that point is the total mass. This follows by rearranging the three terms. If all outputs are doubled inputs, the mass is three times each input. Equal triples of integers have equal entries, so the column is constant. Conversely two neighbors of the same weight contribute twice that weight. For the second assertion the displayed sum is zero at every point precisely when the neighbor sum is the negative of the weight. Reading it at a single point suffices to recover zero mass.
-/

theorem responses (w : Weights) :
    ((∀ i, N w i = 2 * w i) ↔ ∃ k, ∀ i, w i = k) ∧
    ((∀ i, N w i = -w i) ↔ mass w = 0) := by
  have balance (i : X) : N w i + w i = mass w := by
    cases i <;> simp only [N, mass] <;> omega
  constructor
  · constructor
    · intro h
      refine ⟨w a, ?_⟩
      intro i
      have atA := balance a
      have atI := balance i
      rw [h] at atA atI
      omega
    · rintro ⟨k,h⟩ i
      cases i <;> simp only [N, h] <;> omega
  · constructor
    · intro h
      have atA := balance a
      rw [h] at atA
      omega
    · intro h i
      have atI := balance i
      omega

/-!
## Which columns split?

A splitting means expressing w at every point as the same integer k plus a residual column of mass zero. The residual should capture the fluctuations. The requirement that k be an integer is deliberate.
-/

def Splits (w : Weights) : Prop :=
  ∃ (k : Int) (r : Weights), mass r = 0 ∧ ∀ i, w i = k + r i

/-!
**Theorem 5.2 · The divisibility criterion.** A splitting exists exactly when the mass is three times some integer.

**Proof.** Add the decomposition at a, b and c. The constant contributes three copies of k and the residual contributes zero. Conversely choose k with three times k equal to the mass. Subtract k from each weight to obtain the residual. Its mass is the old mass minus three copies of k, hence zero. Adding k back recovers w point by point.
-/

theorem criterion (w : Weights) : Splits w ↔ ∃ k : Int, mass w = 3 * k := by
  constructor
  · rintro ⟨k,r,zero,h⟩
    refine ⟨k, ?_⟩
    unfold mass at *
    rw [h,h,h]
    omega
  · rintro ⟨k,h⟩
    refine ⟨k,fun i => w i - k,?_,?_⟩
    · simp only [mass] at *
      omega
    · intro i
      change w i = k + (w i - k)
      omega

/-!
**Exercise 5.3 · A failed projection.** Give a column that does not split, then show that tripling any integer column always gives one that splits.

**Solution.** Concentrate one unit at a. Its mass is one, which lies strictly between the consecutive multiples zero and three. The criterion excludes a splitting. In contrast, adding three copies of any column triples its mass by distributivity. In the criterion take the original mass as the new constant weight. Thus the factor three has a concrete origin in the size of the flag space.
-/

theorem obstruction :
    (∃ w, ¬ Splits w) ∧ ∀ w : Weights, Splits (fun i => 3 * w i) := by
  constructor
  · refine ⟨fun i => if i = a then 1 else 0, ?_⟩
    rw [criterion]
    rintro ⟨k,h⟩
    simp [mass] at h
    omega
  · intro w
    rw [criterion]
    refine ⟨mass w, ?_⟩
    simp only [mass]
    omega

end A12
