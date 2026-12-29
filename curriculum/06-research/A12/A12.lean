import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A12

/-!
# Geometric Representation Theory

Draw three points on a sheet of paper. Give an assistant permission to exchange the first two points or the last two. Suppose an observer scores each ordered pair of points, and the scores never change when the assistant moves both entries together. How many numbers should the observer write down?

Our route into geometric representation theory begins with relative position. A flag records nested subspaces. Two flags have a relative position that survives a simultaneous change of coordinates. We will first study this question in a finite configuration, where we can see every entry of the table. Later we will connect the table to lines in a plane and to operators that count paths.

For the opening example we need only functions and natural numbers, including zero. An ordered pair distinguishes the source from the target. A kernel here is just an assignment of a natural number to each ordered pair. Keeping counts nonnegative lets us study incidence before introducing scalar subtraction.

## From a score to a representation

The small table in Chapter 1 will return in three forms. In a finite group it records how many flags can intervene between two given flags. On a singular complex variety it becomes a question about the cohomology of the space of possible intermediate flags. In a convolution of cycles, intersection multiplicities can even have negative signs. Each time we must justify the passage from a geometric correspondence to an operator. Counting points, taking a trace and intersecting cycles obey different rules.

One useful test case is a plane with a nilpotent endomorphism. A nonzero nilpotent on a plane fixes a unique line. The zero map fixes every line. A family with just one point above a general member has acquired an entire projective line at a special member. Its extra cohomology will supply a sign representation. The task is to explain where the action comes from and to specify the sign convention before naming that representation.

## Preparation and routes

This is volume A12. A11, Algebraic Groups, supplies linear algebraic group actions, orbits, stabilizers and the language of varieties. G14, Cohomology of Schemes, supplies exact sequences, sheaves and derived functors. Recall the difference between a variety and its set of rational points over a finite field. In the complex part we use constructible sheaves in the classical topology, usually with rational coefficients. The sheaves we use to follow changes of topology are different from the coherent sheaves used to record regular functions. Chapter 24 begins the transition.

**First route through flags.** Start with Chapters 1–5, then work through Chapters 6–23. Try to compute every orbit in dimension three twice, from a matrix and from a flag. Follow the argument from the quadratic relation to the braid relation. Chapters 38–42 return to the same calculations using sheaves.

**The geometric route.** Chapters 24–37 build the cohomological tools needed to distinguish the contribution of a singularity from that of its resolution. Read Chapters 43–60 for the Springer correspondence. Keep the rank two cone and the two curves of the three-dimensional example in view when reading about the general theorems.

**Two further constructions.** Chapters 61–70 use quiver representations to obtain an algebra from invariant subspaces. The final part studies changes of lattices in a two-dimensional space of Laurent series. The small convolution diagrams there explain how a tensor product of representations of a dual group can enter a problem about geometry.

## Conventions for the calculations

Over a finite field q denotes its cardinality. When a polynomial identity is proved in an indeterminate the symbol q may be specialized later. For a permutation use the position of each entry to index its input. An upper triangular subgroup preserves the ascending coordinate flag. In the conventions of this book a flag cell indexed by w has dimension the inversion length of w.

A shift by d places a class previously in degree j in degree j−d. Thus the constant sheaf shifted by the complex dimension of a smooth connected variety lies in the perverse heart. When point counts are compared with cohomology we will identify the relevant field and the required trace or paving argument. Topological stalks alone do not determine a trace of Frobenius.

The numbered statements are paired with English arguments and Lean declarations. A declaration may establish a general combinatorial identity, a computation in a small model, or the numerical implication of a geometric theorem. Read its parameters to see precisely which assumptions it uses. For instance a dimension inequality does not establish properness of a resolution. Each such geometric assertion requires its own mathematical justification. The final reading guide identifies the main external results.

To read the code, look first at the type after the outer colon. A universal quantifier demands all cases, and an existential conclusion requires a witness. The command rw uses an equality, simp simplifies an expression with known identities, and omega handles linear constraints on integers and natural numbers. The word decide requests a proof by evaluating a decidable proposition. A finite test is valuable precisely when we know why the specified finite data answer the question.

# 1. What survives relabeling?

Let X consist of points a, b and c. Let s exchange a and b and let t exchange b and c, leaving the remaining point in place each time. A kernel K is invariant when applying either move simultaneously to its two arguments preserves its value. A diagonal entry uses a point twice. Every other entry is called off the diagonal.

**Figure 1 · Two orbits.** An ordered pair lies in one of two classes. The diagonal entries have a common score d. All six other entries have a common score e.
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

**Figure 3 · The middle flag.** Each pair of steps from i to k is recorded by a triple. Forgetting the middle entry groups paths with the same endpoints.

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

theorem readEntry (K : Kernel) (i j : X) :
    act K (spike j) i = K i j := by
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
  have off : K a b = L a b :=
    (hk.1 a b).symm.trans (e.trans (hl.1 a b))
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

theorem criterion (w : Weights) :
    Splits w ↔ ∃ k : Int, mass w = 3 * k := by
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

/-!
# 6. What can a stabilizer see?

Imagine a pair of flags in a space of dimension fifty. Writing their coordinates requires thousands of entries. We will classify all such pairs up to simultaneous change of basis by giving fifty integers. First we need a way of working on just one copy of the flag space.

Let G act on a set Y on the left. Thus the identity fixes each point, and the product gh acts by h followed by g. The orbit of o consists of the points go. Its stabilizer H consists of the g with go = o. Closure under composition follows by applying the two maps successively. An inverse also fixes o since applying it to go = o gives o = g⁻¹o. Two elements g,h give the same point precisely when h⁻¹g lies in H. The orbit is therefore in bijection with the set of left cosets gH.

In our application G is an algebraic group, a variety with multiplication and inversion given by morphisms. For example GLₙ is the open set of matrices on which the determinant is nonzero. Entries of a product are polynomial. The adjugate formula for inversion only needs the reciprocal of that nonvanishing determinant. A morphic action is an action for which the map from G × Y to Y is a morphism. A stabilizer of a rational point is then closed since it is a fiber of the orbit map. A set bijection alone would tell us little about the geometry of that fiber or its quotient. We will use charts to address this distinction for flags.

## Moving the first entry home

Suppose G acts transitively. Choose g with go = x. Move a pair (x,y) to (o,g⁻¹y). Changing the choice of g changes the new second entry by H. Conversely if two pairs with first entry o belong to the same orbit, the element carrying one pair to the other must stabilize o. Thus diagonal G-orbits of ordered pairs are H-orbits of single points.

Write down just the hypotheses needed for this reduction. The record below gives a left action with two-sided inverses for the acting maps and a composition law. Its first field records the product. Whenever we need all the group laws in the geometric argument, G will be an actual group.
-/

structure FlMoves (G Y : Type) where
  mul : G → G → G
  inv : G → G
  act : G → Y → Y
  comp : ∀ g h y, act (mul g h) y = act g (act h y)
  back : ∀ g y, act (inv g) (act g y) = y
  forth : ∀ g y, act g (act (inv g) y) = y

def flHome {G Y : Type} (d : FlMoves G Y) (g : G) (y : Y) :=
  d.act (d.inv g) y

/-!

**Lemma 6.1 · A test for a coset.** Two movements g and h have the same effect on o precisely when the inverse of h times g fixes o.

**Proof.** Expand the product. If the images agree, substitute the image under h and undo h. In the reverse direction apply h to the fixed point equation and cancel its inverse.
-/

theorem flCoset {G Y : Type} (d : FlMoves G Y) (g h : G) (o : Y) :
    d.act g o = d.act h o ↔ d.act (d.mul (d.inv h) g) o = o := by
  rw [d.comp]
  constructor
  · intro e
    rw [e, d.back]
  · intro e
    exact (d.forth h (d.act g o)).symm.trans
      (congrArg (d.act h) e)

/-!

**Proposition 6.2 · The ambiguity is a stabilizer movement.** Suppose g and h send o to the same point. There exists one movement fixing o which takes the second entry transported home by g to the entry transported home by h, simultaneously for all second entries.

**Proof.** Use the inverse of h times g. The coset test shows that it fixes o. When it acts on the first transported entry, g cancels its own inverse and the inverse of h remains.
-/

theorem flAmbiguity {G Y : Type} (d : FlMoves G Y)
    (g h : G) (o : Y) (e : d.act g o = d.act h o) :
    ∃ k, d.act k o = o ∧
      ∀ y, d.act k (flHome d g y) = flHome d h y := by
  refine ⟨d.mul (d.inv h) g, (flCoset d g h o).mp e, ?_⟩
  intro y
  unfold flHome
  rw [d.comp, d.forth]

/-!
## From orbits to functions

An invariant kernel can take values in any set. Restrict it to the row at o to obtain a function constant along H-orbits. To go back, transport the first coordinate home and read that function on the new second coordinate. The ambiguity calculation makes the answer independent of choices. If both inputs move by k, choose kg as the new transporter. Its inverse on ky gives g⁻¹y again. This proves invariance. The two procedures are inverse by the unit action and the original invariance.

**Exercise 6.3 · Recover a missing row.** For an invariant kernel K and x equal to go, express K(x,y) by its row at o without making a global choice of transporters.

**Solution.** Apply simultaneous invariance with the inverse of g to the given pair. On the first coordinate the inverse cancels g. On the second it gives exactly the transport home.
-/

theorem flReadRow {G Y R : Type} (d : FlMoves G Y)
    (K : Y → Y → R) (h : ∀ g x y, K (d.act g x) (d.act g y) = K x y)
    (o y : Y) (g : G) : K (d.act g o) y = K o (flHome d g y) := by
  have p := h (d.inv g) (d.act g o) y
  rw [d.back] at p
  exact p.symm

/-!

**Exercise 6.4 · How much transitivity suffices?** Let two invariant kernels agree at row o. Prove that they agree on all rows indexed by the orbit of o, even if the second index is outside that orbit.

**Solution.** Write the row index as go. Transport both readings using this g. They now agree by the row hypothesis evaluated at the same transported second index.
-/

theorem flRows {G Y R : Type} (d : FlMoves G Y)
    (K L : Y → Y → R)
    (h : ∀ g x y, K (d.act g x) (d.act g y) = K x y)
    (k : ∀ g x y, L (d.act g x) (d.act g y) = L x y)
    (o : Y) (p : ∀ y, K o y = L o y)
    (x y : Y) (e : ∃ g, d.act g o = x) : K x y = L x y := by
  obtain ⟨g,rfl⟩ := e
  rw [flReadRow d K h, flReadRow d L k, p]

/-!
# 7. A flag remembers an ordered basis imperfectly

Let V = kⁿ with standard basis e₁ through eₙ. A complete flag F consists of nested subspaces F₀ through Fₙ with dimension of Fᵢ equal to i. The standard flag E takes the first i basis vectors at stage i. The first i columns of an invertible matrix span the ith member of another flag. Every flag arises in this way. At stage i choose a vector of Fᵢ outside F at stage i minus one. It extends the basis already chosen and the final list is a basis of V.

**Figure 7 · A complete flag in dimension three.** A line is nested in a plane, which is nested in the ambient space. Choosing the plane and then the line gives the same flag data.

Two bases give the same flag exactly when one is obtained from the other by right multiplication by an invertible upper triangular matrix. Indeed each new column j must be a combination of the first j columns with nonzero coefficient at j. Conversely these restrictions preserve all the initial spans by triangular elimination. Thus the flag space is the homogeneous space G/B for G = GLₙ and B the upper triangular group. This B is the standard Borel subgroup in the terminology of A11.

## Local coordinates near the standard flag

Give the flag space its variety structure as the closed incidence locus in the product of Grassmannians of subspaces of the required dimensions. In local matrix charts inclusion is a rank bound on the juxtaposed column matrices, hence is cut out by minors. The Grassmannians are projective by the Plücker embedding, so the flag variety is projective.

Require projection from each Fᵢ onto the first i coordinates to be invertible. These open conditions hold at E. For each j there is now a unique vector in Fⱼ projecting to eⱼ in the first j coordinates. Together these columns give a lower unitriangular matrix. Conversely every such matrix works since all the leading square blocks have determinant one. The inverse coordinates are regular by solving invertible linear systems in each Grassmannian chart. This exhibits an affine open space with n(n−1)/2 coordinates. By transitivity its translates cover, proving smoothness and giving the dimension. Irreducibility follows from the surjective orbit morphism out of GLₙ, an open subset of affine space.

In dimension three write a,b,c for the entries in positions (2,1), (3,2), (3,1). Multiplying two lower unitriangular matrices gives the following group law. To isolate the effect of the cross term we can work over the integers.
-/

abbrev FlLower := Int × Int × Int

def flProduct (x y : FlLower) : FlLower :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2+x.2.1*y.1)

def flOpposite (x : FlLower) : FlLower :=
  (-x.1,-x.2.1,-x.2.2+x.2.1*x.1)

/-!

**Proposition 7.1 · Associativity in a chart.** Multiplication of these triples is associative.

**Proof.** The first two entries only add. In the last entry a product of three matrices contributes the three last coordinates and one term for each ordered pair of matrix positions, using b from the earlier matrix and a from the later one. Distributivity gives this list from either bracketing.
-/

theorem flChartAssoc (x y z : FlLower) :
    flProduct (flProduct x y) z = flProduct x (flProduct y z) := by
  simp only [flProduct, Prod.mk.injEq, Int.add_mul, Int.mul_add]
  omega

/-!

**Exercise 7.2 · Undo a change of chart coordinates.** Find a two-sided inverse in this law. Why is coordinatewise negation inadequate?

**Solution.** The first two coordinates must be negated. The cross term in either order is then minus ba, so the last coordinate must be minus c plus ba. If a and b are both one the correction is nonzero.
-/

theorem flChartInverse (x : FlLower) :
    flProduct x (flOpposite x) = (0,0,0) ∧
    flProduct (flOpposite x) x = (0,0,0) := by
  simp only [flProduct, flOpposite, Prod.mk.injEq, Int.mul_neg,
    Int.neg_mul]
  omega

/-!

**Exercise 7.3 · Detect the order of two small moves.** Multiply the unit shear in position (3,2) by the unit shear in position (2,1), then reverse the order. Determine the discrepancy.

**Solution.** Only the first order lets the image along the first column feed into the new third coordinate. The cross term is one in the first product and zero in the second. Even an affine chart parametrized by three independent scalars can carry a noncommutative multiplication.
-/

theorem flShears :
    flProduct (0,1,0) (1,0,0) = (1,1,1) ∧
    flProduct (1,0,0) (0,1,0) = (1,1,0) := by
  decide

/-!
## Dropping stages

A partial flag keeps only specified dimensions. Its stabilizer is block upper triangular, with block sizes given by successive dimension gaps. For one retained subspace U of dimension r, the flags over U under the forgetful map are a flag in U and a flag in V/U. Take the stages below U unchanged and quotient the larger ones by U. Conversely take inverse images of quotient subspaces. These procedures are regular in Grassmannian charts. Locally on the base both the tautological bundle and its quotient are trivial, so this is also a local product description of the forgetful map. The base has a graph chart with r(n−r) parameters.

**Lemma 7.4 · Dimension accounting.** Write n as r plus m. The twice-dimension count for a complete flag splits into the contributions of the two smaller flags and twice the graph chart dimension rm.

**Proof.** Count ordered pairs of distinct basis indices. A pair is internal to one of the two blocks or crosses in one of two directions. Writing n squared as n plus the number of distinct pairs avoids subtraction in natural numbers.
-/

theorem flFlagCount (r m : Nat) :
    (r+m)*(r+m) = r*r + m*m + 2*(r*m) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m r]
  omega

/-!
# 8. Reading an intersection table

A single flag has no invariant beyond its prescribed dimensions under the full linear group. Two flags carry a table of invariants. For complete flags E and F set r(i,j) equal to the dimension of Eᵢ ∩ Fⱼ. Simultaneous change of basis takes intersections isomorphically to intersections. We may therefore make E standard. Thereafter the allowed changes of coordinates form B.

The table has rows and columns indexed from 0 to n. Its zeroth row and column vanish. In the last column the values are i, and in the last row they are j. Fix j positive. As F grows from stage j−1 to stage j, the increment

d(i,j) = r(i,j) − r(i,j−1)

is the dimension of the image of Eᵢ ∩ Fⱼ in the one-dimensional quotient of Fⱼ by its preceding stage. In fact the kernel is Eᵢ ∩ F at stage j−1. Consequently d(i,j) equals zero or one. More importantly these images are nested in i, so d(i,j) can only increase down the column. It starts at zero and ends at one. Its first one marks a unique row w(j).

## The new part in a square

For i,j positive the mixed difference m(i,j) equals d(i,j) minus d(i−1,j). This number counts what is left in the intersection after quotienting by the sum of its two adjacent smaller intersections. The intersection of those two smaller spaces is exactly the diagonally preceding space. The dimension formula for a sum therefore gives

m(i,j) = r(i,j) − r(i−1,j) − r(i,j−1) + r(i−1,j−1).

Use integer coordinates for the four ranks to avoid truncated subtraction. In a local square we read northwest, northeast, southwest and southeast in that order, with rows increasing downwards.
-/

def flMixed (nw ne sw se : Int) := se-ne-sw+nw

/-!

**Lemma 8.1 · Symmetry of the increment.** The mixed difference is both the change in the horizontal increment and the change in the vertical increment.

**Proof.** Compute the lower horizontal difference and subtract the upper. In the vertical reading subtract the left increment from the right. Both lists of signs give the southeast and northwest entries positively and the other two negatively.
-/

theorem flBothWays (nw ne sw se : Int) :
    flMixed nw ne sw se = (se-sw)-(ne-nw) ∧
    flMixed nw ne sw se = (se-ne)-(sw-nw) := by
  unfold flMixed
  omega

/-!

**Proposition 8.2 · A test for a mark.** Assume the two horizontal increments in a square are nondecreasing from top to bottom and both lie in the unit interval. The mixed difference is zero or one. It is one exactly at a rise from zero to one.

**Proof.** The increments are integers, so the only possible ordered pairs are (0,0), (0,1) and (1,1). Their differences are respectively zero, one and zero.
-/

theorem flMark (nw ne sw se : Int) (h : 0 ≤ ne-nw)
    (k : ne-nw ≤ se-sw) (j : se-sw ≤ 1) :
    (flMixed nw ne sw se = 0 ∨ flMixed nw ne sw se = 1) ∧
    (flMixed nw ne sw se = 1 ↔ ne-nw = 0 ∧ se-sw = 1) := by
  rw [(flBothWays nw ne sw se).1]
  omega

/-!

**Exercise 8.3 · A tempting invalid table.** A proposed square has entries 0,1 in the top row and 1,1 in the bottom row. All horizontal and vertical increments lie between zero and one. Could it occur?

**Solution.** The top horizontal increment is one but the bottom one is zero. This would shrink the image in a fixed one-dimensional quotient when the source increases. Equivalently the mixed difference is negative.
-/

theorem flFalseTable :
    flMixed 0 1 1 1 = -1 ∧ ¬ (1: Int)-0 ≤ 1-1 := by
  decide

/-!
## Reconstructing the table

Every column of m contains precisely one mark. Applying the very same argument to the exchanged pair of flags shows every row contains precisely one mark as well. Hence w is a permutation of 1 through n. The rank r(i,j) counts the marks in the rectangle of the first i rows and first j columns. To see this, add increments along row i. Each column k contributes one just when w(k) is at most i.

The mixed difference has a useful cancellation property on larger rectangles. Joining two adjacent rectangles cancels the data on their common edge. Repeated joining in the two directions shows that for arbitrary partial flags the sum of mixed differences still recovers the original table, using the vanishing boundary. For partial flags the marks may now be larger nonnegative integers because the quotients between successive stages may have higher dimension.

**Exercise 8.4 · Join two rectangles.** Two adjacent rectangles have upper row of corner values u,v,w and lower row x,y,z. Show that the sum of their mixed differences equals the mixed difference on the outer corners. Which entries of the shared edge were needed?

**Solution.** Both endpoints v and y enter once positively and once negatively. They cancel regardless of their values. The four outer entries remain with exactly their original signs.
-/

theorem flJoin (u v w x y z : Int) :
    flMixed u v x y + flMixed v w y z = flMixed u w x z := by
  unfold flMixed
  omega

/-!
# 9. A permutation classifies a pair

We can now read a permutation from a pair of complete flags. Why should the table remember the entire orbit? The key is a basis adapted to both filtrations at once.

For each j choose a vector fⱼ in E at row w(j) intersected with Fⱼ whose image modulo F at stage j−1 is nonzero. Such a vector exists by the rise in the jth column. It lies outside E at row w(j)−1 because the image there vanishes. These choices form a basis adapted to F by the extension argument of Chapter 7. Among them exactly i vectors satisfy w(j) at most i. They lie in Eᵢ and are independent, so they are a basis there. Rearranging fⱼ into the order of their row labels gives a basis adapted to E.

A change of basis sends the vector with row label i to the standard vector eᵢ. The first flag becomes standard and the second is spanned successively by e at indices w(1), w(2), and so on. Conversely this coordinate pair has exactly the prescribed table. It follows that the relative position w determines a unique orbit. This proof works over every field and does not require a choice of algebraic closure.

## Which way does the permutation point?

We regard w as sending the column index in the second flag to a row index in the first. The relative position of the reversed pair is the inverse permutation because the marks transpose. If the second flag is gE, changing its basis right multiplies g by B and changing ambient coordinates preserving E left multiplies it by B. We have proved the Bruhat decomposition of GLₙ into the disjoint double cosets BwB, using permutation matrices with column j equal to e at row w(j).

For explicit calculations define the rank of a prefix of a word by counting its letters at most i. A letter here is a natural number. The function also makes sense for a list with repetitions. When using it on a permutation, take the first j letters for the jth column.
-/

def flRank (i : Nat) : List Nat → Nat
  | [] => 0
  | u :: xs => (if u ≤ i then 1 else 0) + flRank i xs

/-!

**Lemma 9.1 · Cutting the list.** The rank count of a concatenation is the sum of the two separate counts.

**Proof.** Induct on the first list. The empty first piece contributes zero. Removing the first letter of a nonempty piece contributes its indicator in both counts. Apply induction to the remaining pieces and reassociate the sum.
-/

theorem flRankAdd (i : Nat) (xs ys : List Nat) :
    flRank i (xs ++ ys) = flRank i xs + flRank i ys := by
  induction xs with
  | nil => simp [flRank]
  | cons a xs ih => simp [flRank, ih, Nat.add_assoc]

/-!

**Theorem 9.2 · Locate a new mark.** Upon appending a single letter a, the count at i rises precisely when a is at most i.

**Proof.** Separate the old prefix from the singleton. The latter contributes exactly the indicator of the stated comparison. Thus the old count is strictly smaller exactly when that indicator is one.
-/

theorem flRankRise (i a : Nat) (xs : List Nat) :
    flRank i xs < flRank i (xs ++ [a]) ↔ a ≤ i := by
  rw [flRankAdd]
  by_cases h : a ≤ i
  · simp [flRank,h]
  · simp [flRank,h]

/-!

**Exercise 9.3 · Recover a letter from its observations.** Let two prefixes, possibly distinct, be extended by a and b respectively. Suppose the rises occur at the same set of row thresholds. Show that a and b agree.

**Solution.** At threshold a the first observation rises, so b is at most a. At threshold b the second rises, so a is at most b. These inequalities suffice. Equality of the old prefixes played no part.
-/

theorem flLetter (xs ys : List Nat) (a b : Nat)
    (e : ∀ i, flRank i xs < flRank i (xs ++ [a]) ↔
      flRank i ys < flRank i (ys ++ [b])) : a = b := by
  simp only [flRankRise] at e
  exact Nat.le_antisymm ((e b).mpr (Nat.le_refl b))
    ((e a).mp (Nat.le_refl a))

/-!

**Exercise 9.4 · A noninvolutive example.** Take the word 231 in one-line notation, so the moving flag begins with the second coordinate line and continues with the plane generated by the second and third basis vectors. Find the interior two by two table of ranks and compare it with that for 312.

**Solution.** The first line misses E₁ but lies in E₂. The first two moving vectors contribute none to E₁ and one to E₂. Thus the two rows read (0,0) and (1,1). Reversing the flags gives the transpose, obtained from 312. Checking the two different off-diagonal entries detects a possible reversal of the convention.
-/

theorem flRankExample :
    flRank 1 [2] = 0 ∧ flRank 1 [2,3] = 0 ∧
    flRank 2 [2] = 1 ∧ flRank 2 [2,3] = 1 ∧
    flRank 1 [3] = 0 ∧ flRank 1 [3,1] = 1 ∧
    flRank 2 [3] = 0 ∧ flRank 2 [3,1] = 1 := by
  decide

/-!
## An account of the choices

No canonical simultaneous basis was produced. At each mark we could multiply the chosen vector by a nonzero scalar or add vectors in the preceding intersection. The stabilizer of the pair records these choices. For the coordinate pair it is B ∩ wBw⁻¹. An off-diagonal matrix entry in position (i,j) is allowed precisely when i is less than j and the position of i in the word precedes that of j. There is one such entry for each increasing pair of letters. The missing entries, indexed by inversions, will become the coordinates of the orbit in the next chapter.
-/

/-!
# 10. The free entries of a Schubert cell

Keep E fixed. The locus of flags of relative position w is the Schubert cell of w. Denote it by C(w), also written as X with subscript w and a small circle above. Denote its Zariski closure by X(w), the Schubert variety. For geometry we may work over an algebraically closed field. The equations and charts below are defined over the ground field, which will matter when counting rational points.

Put the simultaneous basis of Chapter 9 into reduced form column by column. Scale column j so that its coefficient in row w(j) is one. All lower entries vanish. For each earlier pivot smaller than w(j), clear its row using that earlier column. Proceed from the largest such pivot downwards, so a column operation never reintroduces a cleared row. Earlier pivots larger than w(j) already have entry zero. The resulting column is unique. Indeed two choices differ by a combination of earlier columns, and a nonzero such combination has nonzero entry at the largest pivot used. Both reduced columns vanish there.

The free entries in column j are now the rows w(k) for k greater than j and w(k) smaller than w(j). Every assignment gives a valid basis, since after ordering by pivots the matrix is upper unitriangular. Its initial spans have the claimed ranks. In any linear combination the greatest pivot used cannot disappear, so an initial span meets Eᵢ in exactly the span of the columns with pivots at most i.

## Why this is an affine space

The pivot construction defines a morphism from affine space to the flag variety by taking column spans, using minors as the Plücker coordinates. Its inverse is regular on the cell. For each j project Fⱼ onto the rows w(1) through w(j). The square submatrix on these rows is invertible by triangularity after sorting. The reduced jth column is the unique vector of Fⱼ with projection the jth coordinate vector in that row order. Its entries are ratios of minors with nonvanishing denominator. Thus the cell is isomorphic to affine space of dimension ℓ(w), the inversion count.

For example the word 231 has columns e₂ + x e₁, e₃ + y e₁, e₁. The potential coefficient of e₂ in the second column has already been cleared. There are two parameters, matching the pairs (2,1) and (3,1). The word 321 allows three parameters and gives the open cell. The identity allows none. The affine chart at the standard flag in Chapter 7 had full dimension even though its center belongs to this zero-dimensional cell.

## Counting inversions locally

Let the contribution of one letter be the number of smaller letters following it. The recursive definition works also for repeated letters and counts only strict inversions.
-/

def flSmaller (a : Nat) : List Nat → Nat
  | [] => 0
  | u :: xs => (if u < a then 1 else 0) + flSmaller a xs

def flLength : List Nat → Nat
  | [] => 0
  | u :: xs => flSmaller u xs + flLength xs

/-!

**Lemma 10.1 · A swap in the first two positions.** Interchanging an increasing adjacent pair at the front increases the inversion count by one.

**Proof.** Every later entry contributes the same comparisons with these two letters as before. Inversions entirely within the tail are unchanged. Only the comparison of the two initial letters changes, from zero to one.
-/

theorem flSwapFront (a b : Nat) (xs : List Nat) (h : a < b) :
    flLength (b::a::xs) = flLength (a::b::xs) + 1 := by
  have k : ¬ b < a := by omega
  simp only [flLength, flSmaller, ite_eq_left h, ite_eq_right k]
  omega

/-!

**Exercise 10.2 · What an earlier column sees.** Prove that an arbitrary initial block followed by a swapped pair and a suffix has the same number of letters smaller than a fixed threshold as before the swap.

**Solution.** For an empty initial block, commute the two indicator summands. For a nonempty block the head contributes the same indicator to both sides. Remove it and apply induction.
-/

theorem flLookAhead (x a b : Nat) (p z : List Nat) :
    flSmaller x (p ++ a::b::z) =
      flSmaller x (p ++ b::a::z) := by
  induction p with
  | nil =>
    simp only [List.nil_append, flSmaller]
    omega
  | cons c p ih => simp only [List.cons_append, flSmaller, ih]

/-!

**Theorem 10.3 · Right multiplication by a simple reflection.** Let a be smaller than b. In any context swapping the consecutive letters a,b to b,a increases the inversion count by one.

**Proof.** Induct on the prefix. At its end apply the front swap calculation. In the induction step the first letter sees the same number of smaller letters by the exercise. Add that equal contribution to the equality for the remaining word.
-/

theorem flSwapLength (a b : Nat) (p z : List Nat) (h : a < b) :
    flLength (p ++ b::a::z) = flLength (p ++ a::b::z) + 1 := by
  induction p with
  | nil => exact flSwapFront a b z h
  | cons c p ih =>
    simp only [List.cons_append, flLength]
    rw [flLookAhead c b a p z, ih, Nat.add_assoc]

/-!
Right multiplication by the adjacent transposition sᵢ exchanges positions i and i+1. It decreases length at a descent, where the left entry is larger, and increases length at an ascent. Sorting at adjacent descents ends at the increasing permutation since the count decreases at each step and an unsorted word has an adjacent descent. Reading backwards gives an expression of w in ℓ(w) adjacent transpositions. No shorter one exists, since each move from the identity changes the count by just one. Such a minimal expression is called reduced.

**Exercise 10.4 · Two routes to the open cell.** Compute the inversion counts along 123, 213, 231, 321 and along 123, 132, 312, 321. Are both words of moves reduced?

**Solution.** The counts rise through zero, one, two and three on both routes. Each route therefore uses exactly the inversion count of the destination. These two routes will become a braid relation among operators.
-/

theorem flTwoRoutes :
    [flLength [1,2,3], flLength [2,1,3], flLength [2,3,1],
      flLength [3,2,1]] = [0,1,2,3] ∧
    [flLength [1,2,3], flLength [1,3,2], flLength [3,1,2],
      flLength [3,2,1]] = [0,1,2,3] := by
  decide

/-!
# 11. How cells meet their boundary

The open cell contains the most inversions and has the smallest ranks. On its boundary ranks can jump up. To see the direction of the inequality, realize r(i,j) as j minus the rank of the map from Fⱼ to V/Eᵢ. In local coordinates, an upper bound on the rank of this map asks for minors to vanish. Thus a lower bound on the intersection dimension is closed. Write u ≤ w if every rank of u is at least the corresponding rank of w. This is the rank description of Bruhat order for our choice of Borel. Antisymmetry follows because the full table determines its word. So far we have proved that a cell contained in X(w) must have index u ≤ w.

**Figure 11 · Bruhat order.** Read from left to right in increasing length. Each middle permutation of length one is covered by both permutations of length two.

## A curve for an inverted pair

Suppose w has letter b at position j and a smaller letter c at position k greater than j. In its coordinate flag replace e at index b in column j by e at index c plus z times e at index b. At position k use e at index b. All other columns are unchanged. This defines a flag for every scalar z, since the two changed columns are always independent. For z nonzero the first new column has pivot b, and the two columns together span the original plane. The new flag belongs to C(w). At zero we get the coordinate flag for the swapped word. As the nonzero scalars are dense in the affine line over an algebraically closed field, this point belongs to X(w). The whole new cell does too, by B-stability.

For each prefix ending at j through k−1 the swap adds one to precisely those ranks with row threshold from c through b−1. Other prefixes retain both or neither of the exchanged letters. This describes the full rectangle of change.
-/

def flHit (i x : Nat) : Nat := if x ≤ i then 1 else 0

/-!

**Lemma 11.1 · Width of the jump.** For c less than b, replacing b by c changes its indicator at threshold i by one on the half-open interval from c to b and by zero elsewhere.

**Proof.** Below c neither indicator contributes. In the middle only c contributes, and at or above b both do.
-/

theorem flThreshold (c b i : Nat) (h : c < b) :
    flHit i c = flHit i b + (if c ≤ i ∧ i < b then 1 else 0) := by
  unfold flHit
  split <;> split <;> split <;> omega

/-!

**Exercise 11.2 · Past the second position.** Show that the prefix rank count is unchanged when both exchanged letters occur, with arbitrary lists before, between and after them.

**Solution.** Separate the initial block and the middle block using additivity. Each comparison indicator occurs once on each side. Commute the summands.
-/

theorem flBothLetters (p m z : List Nat) (x y i : Nat) :
    flRank i (p ++ x::(m ++ y::z)) =
      flRank i (p ++ y::(m ++ x::z)) := by
  simp only [flRankAdd, flRank]
  omega

/-!
## Staying below the desired rank table

Assume u ≤ w with distinct words. At the first disagreement j write a = u(j) and b = w(j). We have a less than b. Otherwise the rank at row b for the prefix of length j would be smaller in u. Find the first position k after j in w whose letter c lies between a inclusive and b exclusive. Such a position exists because a is still unused. Interchange b and c. We claim the increased ranks still do not exceed those of u.

Indeed fix an affected prefix and threshold i between c and b−1. From j to the end of this prefix, w has no letters in the interval from a through i. The corresponding stretch of u has at least one, namely a. Before j the two words agree. The existing rank inequality at threshold a−1 compares the letters below a. Adding the interval contributions proves that u had at least one unit to spare at threshold i.

**Proposition 11.3 · The unit of slack.** Write x and y for the two prefix counts below a in w and u, with x at most y. Let d be the common earlier count in the interval and let z be the contribution there from the rest of u, with z positive. Then the raised count in w stays below or equal to the count in u.

**Proof.** Add d to the first inequality. The allowed increase by one is at most z. Add the two resulting bounds.
-/

theorem flSlack (x y d z : Nat) (h : x ≤ y) (k : 0 < z) :
    x+d+1 ≤ y+d+z := by
  omega

/-!
The new word is lexicographically smaller. Repeating must stop because there are finitely many words, and a distinct word still permits the construction. The successive degenerations prove that C(u) is contained in X(w). Together with necessity this proves the rank description of the closure as a set. A claim about the scheme structure defined by the minors would require a further argument.

**Exercise 11.4 · Incomparable cells of the same dimension.** Find rank witnesses proving that 231 and 312 are incomparable, even though both have length two.

**Solution.** At threshold two on the first letter, 231 contributes one and 312 contributes zero. At threshold one on the first two letters the inequalities reverse. The equal length follows by counting the inverted pairs.
-/

theorem flIncomparable :
    flRank 2 [2] > flRank 2 [3] ∧
    flRank 1 [2,3] < flRank 1 [3,1] ∧
    flLength [2,3,1] = flLength [3,1,2] := by
  decide

/-!
# 12. One subspace and two coordinate systems

A point of the Grassmannian Gr(r,n) remembers just one subspace U. Intersecting U with Eᵢ gives a sequence that rises by one at exactly r positions, say p₁ less than p₂ through pᵣ. Choose one column with each of these pivot indices in increasing order. Clear entries at previous pivots, normalize the pivot and set all entries below it to zero, as in Chapter 10. Each remaining column j contributes pⱼ − j free coordinates. The B-orbits are therefore affine cells indexed by r-element subsets. Their dimensions range from zero at the first r positions to r(n−r) at the last r positions.

In the language of partitions put the numbers pⱼ − j in reverse order. They weakly decrease and each lies between zero and n−r. We obtain a partition fitting in an r by n−r rectangle. Here the number of boxes equals dimension. The alternative indexing by codimension takes the complementary boxes rotated through a half turn. These two conventions can produce quite different numerical answers to a request for the size of a Schubert class.

## Partial and complete descriptions

A complete flag above U has a word whose first r values form the pivot subset of U. Among these words the shortest orders both the chosen subset and its complement increasingly. Inversions crossing the division are fixed by the subset. At letter pⱼ the number of smaller unchosen letters is pⱼ − j. All internal inversions disappear in the shortest representative, so its length is just the cell dimension. The corresponding projection of cells is an isomorphism. Its first r columns are exactly the reduced columns of U. The remaining columns have no later smaller pivots, so have no free entries.

For a two-element subset of 1 through n, work in the integers and use the count (p−1)+(q−2) for p less than q. Integer arithmetic makes the formulas meaningful even before one checks feasibility.
-/

def flPairDim (p q : Int) := p-1+(q-2)

/-!

**Proposition 12.1 · Two rows of boxes.** For valid p and q, the partition parts q−2 and p−1 are weakly decreasing, nonnegative and at most n−2. The dimension reaches twice n−2 precisely at the final pair.

**Proof.** The strict increase of the indices gives p−1 at most q−2. The endpoint bounds give the lower and upper bounds. The sum of two numbers at most n−2 can equal twice that bound only when both attain it. Those equalities determine p and q.
-/

theorem flTwoRows (p q n : Int) (h : 1 ≤ p) (k : p < q)
    (j : q ≤ n) :
    0 ≤ p-1 ∧ p-1 ≤ q-2 ∧ q-2 ≤ n-2 ∧
    (flPairDim p q = 2*(n-2) ↔ p = n-1 ∧ q = n) := by
  unfold flPairDim
  omega

/-!

**Exercise 12.2 · Switch conventions.** Reverse the two positions and reflect each through the midpoint of the ordered indices. Show that the new dimension is the old codimension.

**Solution.** The new positions are n+1−q and n+1−p. They remain increasing. Adding the two dimension expressions cancels p and q and leaves 2(n−2).
-/

theorem flComplement (p q n : Int) :
    flPairDim (n+1-q) (n+1-p) + flPairDim p q = 2*(n-2) := by
  unfold flPairDim
  omega

/-!
## Plücker coordinates as a second description

For a plane with ordered basis u,v, take the determinants p(i,j) = uᵢvⱼ − uⱼvᵢ. Changing the basis multiplies all coordinates by a common nonzero determinant. They give projective coordinates for the line spanned by u ∧ v. Conversely the plane is recovered as the set of vectors x with x ∧ u ∧ v = 0, by extending u,v to a basis. Regularity of the inverse on the chart p(1,2) nonzero can be seen by making the first two rows the identity. Rows three and four then have the form (a,b) and (c,d). Dividing all the minors by p(1,2) gives the six coordinates

1, b, d, −a, −c, ad−bc

in lexicographic order. Hence in dimension four they satisfy p(1,2)p(3,4) − p(1,3)p(2,4) + p(1,4)p(2,3) = 0. This relation is homogeneous and holds on the entire Grassmannian by density of the chart. Conversely any point of the quadric with first coordinate nonzero gives the indicated four coordinates and the relation forces the sixth. Permuting indices gives the same description at every nonzero minor.

**Lemma 12.3 · The chart relation.** The six displayed entries satisfy the quadratic equation for every integer choice of a,b,c,d.

**Proof.** Expand to get ad−bc+bc−da. The two occurrences of bc cancel and commutativity cancels the outer pair. This checks the sign of the third product in the equation.
-/

theorem flPlucker (a b c d : Int) :
    1*(a*d-b*c)-b*(-c)+d*(-a) = 0 := by
  rw [Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm d a]
  omega

/-!

**Exercise 12.4 · List the six cells.** Read the cell dimensions of Gr(2,4) in lexicographic order of pivot pairs and locate the two different cells of dimension two.

**Solution.** The pairs are 12, 13, 14, 23, 24 and 34. Subtract three from each sum of indices. The middle two pairs have the same sum five but different rank sequences. One contains E₁ and the other lies in E₃.
-/

theorem flSixCells :
    [flPairDim 1 2, flPairDim 1 3, flPairDim 1 4,
      flPairDim 2 3, flPairDim 2 4, flPairDim 3 4] =
      [0,1,2,2,3,4] := by
  decide

/-!
# 13. A singularity visible from a graph chart

In Gr(2,4) let D be the locus of planes U meeting E₂ in at least a line. It is closed, since projection from U to V/E₂ must have rank at most one. In Plücker coordinates this is the single equation p(3,4) = 0. The pivot condition says that the first pivot is at most two. Thus every cell except 34 belongs to D, with 24 the only cell of dimension three.

**Figure 13 · Remember the intersection line.** A pair remembers a plane U together with a line in its intersection with the reference plane. The choice of line varies over a projective line when the planes coincide.

There is a natural way to remember why the rank dropped. Introduce the space Y of pairs (L,U) where L is a line in E₂ and L lies in U. Projection to the line is a projective plane bundle over a projective line. After choosing L, the plane U is given by a line in V/L, a space of dimension three. Local triviality follows by choosing local bases of the quotient bundle. Consequently Y is smooth and irreducible of dimension three. Projection to U is proper since Y is a closed incidence locus in a product with a projective factor.

## The exceptional fiber

Above U different from E₂, the line must equal U ∩ E₂. This is a regular choice on the constant rank locus, as one can solve for the kernel by any nonzero pivot of the matrix of projection. Above E₂ every line works. Thus the image is D, an irreducible variety of dimension three with a dense cell of type 24, and Y resolves it. In particular D is the Schubert variety for that cell. The exceptional fiber has dimension one above a locus of codimension three. Twice one is less than three. This strict inequality is what will make the resolution small.

Work in the graph chart of maps E₂ → V/E₂. The four coordinates are exactly the a,b,c,d of Chapter 12. The equation of D here is ad−bc = 0. At the origin every first derivative vanishes. Its Zariski tangent space has all four dimensions, exceeding the local dimension three. At a nonzero matrix of rank one some derivative is nonzero. Outside the chart the resolution has already proved smoothness away from E₂. Thus there is exactly one singular point.

## A two-element test field

To inspect both projections by hand, return to the three lines a,b,c of Chapter 2. A two by two matrix over the two-element field is specified by the two vector images of the coordinate generators. Its value on the third nonzero vector is their sum.
-/

def flSum (u v : Vec) : Vec := (u.1 ^^ v.1, u.2 ^^ v.2)

def flImage (u v : Vec) : X → Vec
  | .a => u
  | .b => v
  | .c => flSum u v

def flFiber (u v : Vec) : Nat :=
  (if flImage u v a = O then 1 else 0) +
  (if flImage u v b = O then 1 else 0) +
  (if flImage u v c = O then 1 else 0)

def flMinor (u v : Vec) := (u.1 && v.2) ^^ (u.2 && v.1)

/-!

**Theorem 13.1 · Detect the singular matrices.** Over this field the determinant vanishes exactly when at least one of the three nonzero test vectors is killed.

**Proof.** If either column is zero, that column contributes a kernel vector and the determinant vanishes. Among nonzero columns, equal columns sum to zero and have zero determinant. Two different nonzero columns form a basis because their lines are different. Their sum is nonzero and their determinant is one. The formal check covers all sixteen ordered column pairs.
-/

theorem flDetect :
    ∀ u v : Vec, flMinor u v = false ↔ 0 < flFiber u v := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-!

**Exercise 13.2 · Locate the exceptional fiber.** Determine exactly when there are three choices of a kernel line. Can two choices occur?

**Solution.** Three choices require both generating columns to vanish, which also suffices. If two of the three nonzero vectors are killed, their sum is the remaining one and must be killed too. Thus the count never equals two.
-/

theorem flExceptional :
    ∀ u v : Vec, (flFiber u v = 3 ↔ u = O ∧ v = O) ∧
      flFiber u v ≠ 2 := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-!

**Proposition 13.3 · The regular part.** Every nonzero matrix on the determinant locus has a unique kernel line in this two-element model.

**Proof.** At least one line is killed by the determinant test. Two lines would force three by closure under addition. Three would make the matrix zero. Only a single line remains.
-/

theorem flUniqueLine :
    ∀ u v : Vec, flMinor u v = false → ¬ (u = O ∧ v = O) →
      flFiber u v = 1 := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide

/-!
## The correction term over a finite field

Now let k have q elements. By the five cells, D has 1 + q + 2q² + q³ rational points. By projection onto L, Y has (1 + q)(1 + q + q²) points. The difference should be the extra points of a projective line over the exceptional point, namely q. It is striking that the polynomial difference also records a single extra graded term. An explanation using cohomology must specify both the grading convention and the theorem relating a resolution to the relevant sheaf.

**Exercise 13.4 · Count the discrepancy.** Verify the polynomial identity for arbitrary natural q. At q equal to two, compare the totals with the three choices at the exceptional point.

**Solution.** Distribute both factors in the bundle count. The coefficients in increasing degree are 1, 2, 2, 1. The cell count has one fewer term in degree one. At two the totals are twenty-one and nineteen, with one point replaced by three.
-/

theorem flCorrection (q : Nat) :
    (1+q)*(1+q+q*q) = (1+q+2*(q*q)+q*q*q) + q ∧
    (1+2)*(1+2+2*2) = (19+2 : Nat) := by
  constructor
  · simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul,
      Nat.mul_assoc]
    omega
  · decide

/-!
# 14. The point count as a length polynomial

A cell isomorphic over the field of q elements to affine space of dimension d supplies q to the power d points. Summing over a decomposition defined over that field turns the dimensions of the pieces into a polynomial. It is important that the cells themselves be defined over the field. If a symmetry of the field permutes several geometric pieces, one cannot simply count each of them as a rational affine space.

For the complete flags of an n-dimensional vector space let Pₙ(q) count the rational flags. Take P₀ = 1. The line in a flag can be any of the (qⁿ−1)/(q−1) lines, since the nonzero vectors split into scalar orbits of size q−1. The quotient by any such line has dimension n−1. Its flags correspond bijectively to the remaining stages. Consequently Pₙ is the product, for j from one to n, of

1 + q + q² + ⋯ + q to the power j−1.

By the Schubert cells the same polynomial is the sum over permutations w of q to the power ℓ(w). The recurrence is also visible directly in the words. Insert the largest letter into a word of length n−1. Placing it with exactly k letters to its right creates k new inversions without disturbing any old comparison. Each k from zero to n−1 occurs exactly once.

## Computing without division

Define the geometric sum L at size zero by zero, and at the next size by one plus q times the preceding sum. The flag recursion then works as an integer-valued algorithm on all natural q, including values which have no field interpretation.
-/

def flLines (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 + q * flLines q n

def flFlags (q : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => flLines q (n+1) * flFlags q n

/-!

**Proposition 14.1 · Count the nonzero vectors again.** For natural q and n the product q times L at n, plus one, equals q to the power n plus L at n.

**Proof.** At n equal to zero both sides are one. Multiply the preceding identity by q and substitute the defining expression for the next sum. The additional one on each side comes from the constant term of that next sum. This is the geometric sum identity in a form requiring no subtraction.
-/

theorem flVectors (q n : Nat) :
    q * flLines q n + 1 = q^n + flLines q n := by
  induction n with
  | zero => simp [flLines]
  | succ n ih =>
    have h := congrArg (q * ·) ih
    simp only [Nat.mul_add, Nat.mul_one] at h
    rw [flLines, Nat.pow_succ, Nat.mul_comm (q^n), Nat.mul_add,
      Nat.mul_one]
    omega

/-!

**Exercise 14.2 · Specialize the parameter to one.** Compute L at one and hence determine the value of the flag polynomial there.

**Solution.** With q equal to one the recursion for L adds one at every step. Thus its value is n. The recursion for flags multiplies the previous count by the next integer, giving n factorial. This is the count of all words, since at one each weight becomes one.
-/

theorem flAtOne (n : Nat) : flLines 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [flLines, ih, Nat.add_comm]

/-!
For the product recursion we use a factorial defined by successive left multiplication. This second step identifies the formal specialization without invoking a field of size one.
-/

def flFactorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*flFactorial n

/-!

**Corollary 14.3 · The unweighted count.** The flag polynomial at one equals the factorial at every size.

**Proof.** The empty products agree. Use the preceding calculation in the first factor of the flag recursion and induction on the rest.
-/

theorem flAtOneProduct (n : Nat) :
    flFlags 1 n = flFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [flFlags, flAtOne, ih, flFactorial]

/-!
## Counting a partial flag in two ways

Over any r-plane the complete flags split into those in the plane and those in the quotient. The count of r-planes times Pᵣ times P at n−r is Pₙ. Although written as a quotient, the count is polynomial in q. The pivot subsets of Chapter 12 express it as a sum of nonnegative powers. This polynomial is the Gaussian binomial coefficient. Its recurrence follows by separating subsets containing n from the others. In the former case deleting the last pivot removes n−r free entries. Hence one adds the count at (r,n−1) to q raised to n−r times the count at (r−1,n−1).

**Exercise 14.4 · The smallest projective plane.** At q equal to two compute the number of full flags in dimension three and in dimension four. Check the second count by projecting onto the planes in dimension four. Use the six cells of Chapter 12.

**Solution.** There are seven lines in dimension three, with three ways of completing each. There are fifteen lines in dimension four, with twenty-one completions each. The six cells in the Grassmannian contribute 1, 2, 4, 4, 8 and 16 points. Each of the resulting thirty-five planes contributes two independent three-way choices, giving the same total.
-/

theorem flFiniteCounts :
    flFlags 2 3 = 21 ∧ flFlags 2 4 = 315 ∧
    flFlags 2 4 = (1+2+4+4+8+16) * flFlags 2 2 * flFlags 2 2 := by
  decide

/-!
# 15. Composition by counting a middle object

Let U,V,W be finite sets. A correspondence from V to U can be given by a set Z with maps to U and V. Its kernel K(x,y) counts the members of Z over (x,y). Pull a function on V back to Z and then sum along the fibers over U. This gives the operator with value at x equal to the sum over y of K(x,y)f(y). Source variables sit on the right. Using the opposite convention reverses the multiplication below.

Suppose a second correspondence from W to V has kernel L. To compose the correspondences take the fiber product over V. A point above (x,z) consists of a choice of middle object y and two independent lifts above (x,y) and (y,z). Therefore the new kernel is

(K ⋆ L)(x,z) = Σ over y of K(x,y)L(y,z).

The same formula allows arbitrary scalar weights in a commutative ring. Invariance under a simultaneous group action passes to the composite by reindexing y by that action. The identity correspondence on V is V with both maps the identity, giving the diagonal kernel.

## What associativity costs

Two orders of composition count triples of lifts having the same matching conditions. In terms of sums one needs distributivity, associativity of multiplication and interchange of the two finite sums. We will prove the calculation for natural weights with the indexing sets represented by lists. Repeated elements act as repeated summands. Distinctness and completeness of the lists are needed to interpret these operations as ordinary matrix multiplication indexed by the underlying sets.
-/

def flTotal {U : Type} (xs : List U) (f : U → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: ys => f x + flTotal ys f

def flConv {U V W : Type} (ys : List V)
    (K : U → V → Nat) (L : V → W → Nat) (x : U) (z : W) :=
  flTotal ys (fun y => K x y * L y z)

/-!

**Lemma 15.1 · Add two lists of weights.** Summing pointwise sums gives the sum of the separate totals on the same list.

**Proof.** The empty list contributes zero. At the first entry separate the two head contributions and use the result for the two tails. Reordering these four natural summands gives the assertion.
-/

theorem flTotalAdd {U : Type} (xs : List U) (f g : U → Nat) :
    flTotal xs (fun x => f x + g x) =
      flTotal xs f + flTotal xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flTotal, ih]
    omega

/-!

**Exercise 15.2 · Move a weight past a summation.** Pull out a constant on the left and on the right of every term.

**Solution.** For the two statements together induct on the list. Multiplication by a zero total gives zero. Otherwise apply distributivity to the total written as head plus tail and use the tail identities. The two directions use different distributive laws.
-/

theorem flTotalMul {U : Type} (xs : List U) (f : U → Nat) (k : Nat) :
    flTotal xs (fun x => k * f x) = k * flTotal xs f ∧
    flTotal xs (fun x => f x * k) = flTotal xs f * k := by
  induction xs with
  | nil => simp [flTotal]
  | cons x xs ih =>
    simp only [flTotal, Nat.mul_add, Nat.add_mul, ih.1, ih.2,
      and_self]

/-!

**Proposition 15.3 · Exchange two finite sums.** For lists of arbitrary types and a function on pairs with natural values, the row total of column totals equals the column total of row totals.

**Proof.** Induct on the outer list of rows. With no rows every column total is zero. With a first row, split the column totals into that row's contributions and the remaining totals. Additivity of summation and induction identify the two pieces on the other side.
-/

theorem flFubini {U V : Type} (xs : List U) (ys : List V)
    (f : U → V → Nat) :
    flTotal xs (fun x => flTotal ys (f x)) =
      flTotal ys (fun y => flTotal xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [flTotal] at ih ⊢; omega
  | cons x xs ih =>
    simp only [flTotal]
    rw [flTotalAdd, ih]

/-!

**Theorem 15.4 · Associative convolution.** For three compatible kernels and two lists of middle indices, the two ways of composing give the same kernel.

**Proof.** Fix the two outside entries. Expand the first composite, move the rightmost scalar inside the inner sum and interchange the order of summation. Reassociate the products in each term. The leftmost factor can now be moved outside the inner sum to recover the second composite.
-/

theorem flAssoc {U V W Z : Type} (ys : List V) (zs : List W)
    (K : U → V → Nat) (L : V → W → Nat) (M : W → Z → Nat) :
    flConv zs (flConv ys K L) M =
      flConv ys K (flConv zs L M) := by
  funext x t
  unfold flConv
  conv =>
    lhs
    arg 2
    ext z
    rw [← (flTotalMul ys (fun y => K x y * L y z) (M z t)).2]
  rw [flFubini]
  simp only [Nat.mul_assoc, (flTotalMul _ _ _).1]

/-!
## Endomorphisms and orbits

Let a finite group act on a finite set U. Give the scalar-valued functions on U the representation sending f at x to f at g⁻¹x for the operator of g. For an invariant kernel K, reindex by g in the sum defining its operator to see that it commutes with this representation. Conversely apply a commuting operator to the point mass at y. The action of g takes that mass to the mass at gy. Evaluating the commutation equation at gx equates the matrix entries at (gx,gy) and (x,y). This is the general form of Chapter 4.

Over a field the orbit indicators are a basis of invariant kernels. They span by constancy on each orbit and are independent by evaluation at any one representative per orbit. For complete flags the basis is therefore indexed by permutations. Over the complex numbers Maschke's theorem decomposes the representation into simple summands. Schur's lemma then identifies the commuting algebra with the direct sum of matrix algebras on the multiplicity spaces. In particular its dimension is the sum of the squares of those multiplicities. Counting the pair orbits already constrains the representation.

**Exercise 15.5 · Repeated middle indices.** A singleton middle list gives a product of entries. What happens if that one index occurs twice? Explain why this matters in counting representatives of a quotient.

**Solution.** Both occurrences contribute precisely the same product. The answer doubles. Similarly summing over all elements of a finite group instead of its cosets repeats each coset as many times as the stabilizer order. A compensating normalization may require division in the coefficient field.
-/

theorem flRepeated {U V W : Type} (K : U → V → Nat)
    (L : V → W → Nat) (x : U) (y : V) (z : W) :
    flConv [y,y] K L x z = 2 * flConv [y] K L x z := by
  simp only [flConv, flTotal, Nat.add_zero]
  omega

/-!
# 16. A panel of neighboring flags

Fix every stage of a complete flag except stage i, with i strictly between zero and n. Call the family of completions a panel of type i. Each intermediate stage corresponds to a line between its neighbors, that is, a line in the two-dimensional quotient F at stage i+1 modulo F at stage i−1. Over the field of q elements this gives q+1 choices. Two distinct completions have relative position sᵢ. To see this, choose a basis for the common smaller stage and lift generators of the two different lines in the quotient. They form a basis of that quotient, so reversing their order changes just the intermediate stage. Finish by the same basis extensions in the common later stages.

Conversely relative position sᵢ makes all other stages equal by the diagonal entries of the intersection table. Write Tᵢ for the indicator of this orbit. Its operator takes a function at a flag to the sum at the other q members of its panel. The simple crossing is a sum of possible neighbors, without a canonical choice of one of them.

## A quadratic relation

Two consecutive steps of type i cannot leave the original panel. If the end flag equals the starting one there are q choices of middle flag. For a different end flag both endpoints are excluded from the list of q+1, leaving q−1 choices. With 1 denoting the diagonal kernel, convolution therefore gives

Tᵢ² = q · 1 + (q−1)Tᵢ.

At q equal to two this recovers Chapter 3. It is useful to keep the full panel operator Jᵢ = 1 + Tᵢ. It sums all entries in the panel including the starting point, and its output is constant there. Applying Jᵢ twice thus multiplies its first output by q+1.

For calculations at one generator encode a scalar combination x · 1 + yT by the pair (x,y). The two characters on a panel are its values at T = q and T = −1. We work over the integers for these identities.
-/

abbrev FlPair := Int × Int

def flMul (q : Int) (p r : FlPair) : FlPair :=
  (p.1*r.1 + q*(p.2*r.2),
   p.1*r.2 + p.2*r.1 + (q-1)*(p.2*r.2))

def flValue (u : Int) (p : FlPair) := p.1 + u*p.2

/-!

**Proposition 16.1 · Reading powers in the panel algebra.** The generator square has coordinates (q,q−1). The square of the full panel sum has both coordinates q+1.

**Proof.** In the first multiplication only the product of the second coordinates contributes. In the second the first output gains one, while the second gains two mixed terms, each one.
-/

theorem flPanelSquares (q : Int) :
    flMul q (0,1) (0,1) = (q,q-1) ∧
    flMul q (1,1) (1,1) = (q+1,q+1) := by
  simp [flMul]
  omega

/-!

**Lemma 16.2 · A universal evaluation.** If an integer u satisfies the quadratic relation, evaluation at u is multiplicative on all coefficient pairs.

**Proof.** Distribute the scalar product of the two values. The term in the product of the two second coordinates has coefficient u squared. Replace it by q plus u times q−1. The q part belongs to the constant output and the rest to the output multiplied by u.
-/

theorem flEvaluate (q u : Int) (p r : FlPair)
    (h : u*u = q + u*(q-1)) :
    flValue u (flMul q p r) = flValue u p * flValue u r := by
  simp only [flValue, flMul, Int.add_mul, Int.mul_add]
  rw [show p.1 * (u*r.2) = u*(p.1*r.2) by ac_rfl,
    show u*p.2*r.1 = u*(p.2*r.1) by ac_rfl,
    show u*p.2*(u*r.2) = u*u*(p.2*r.2) by ac_rfl, h,
    Int.add_mul, Int.mul_assoc u (q-1)]
  ac_rfl

/-!

**Exercise 16.3 · Both eigenvalues.** Verify the quadratic relation for q and for minus one over the integers. Identify the two eigenspaces of the operator on a complex panel.

**Solution.** At q the expression q + q(q−1) simplifies to q squared. At minus one it simplifies to one. A constant function has neighbor sum q times its value. If the total is zero the neighbor sum is minus the missing value. Over the complex numbers the average splits off the constant part and leaves a zero-total function. Thus these two spaces exhaust the representation and the distinct roots separate them.
-/

theorem flTwoRoots (q : Int) :
    q*q = q + q*(q-1) ∧ (-1)*(-1) = q + (-1)*(q-1) := by
  simp only [Int.mul_sub, Int.mul_one, Int.neg_mul, Int.one_mul]
  omega

/-!

**Exercise 16.4 · An integral projection test.** Suppose a vector of total m on a panel of size q+1 is to be written as an integral constant k plus a vector of total zero. Find the exact divisibility condition on the total and explain why it suffices.

**Solution.** The sum of the constant entries is (q+1)k. Hence m must be divisible by q+1. If m has this form, subtracting the corresponding constant leaves total zero. The algebraic condition below tests exactly the residual total and generalizes Chapter 5.
-/

theorem flPanelSplit (m q : Int) :
    (∃ k, m - (q+1)*k = 0) ↔ (q+1) ∣ m := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k,h⟩
    exact ⟨k, by omega⟩

/-!
# 17. Galleries and a braid in a projective plane

A gallery is a sequence of flags with each pair of consecutive flags distinct members of a common panel. Its type records the successive panel indices. Products of the kernels Tᵢ count galleries of prescribed type between fixed endpoints. The first step in a product written from left to right acts on the first flag in this path interpretation. When the product is applied to a column of functions, its rightmost operator acts first on that column. The two descriptions are consistent because the row index of a matrix product is the starting flag.

**Figure 17 · Two reduced galleries.** Starting at the identity, the alternating products of length three reach the reverse permutation. Each step swaps adjacent positions.

Moves at indices separated by at least two commute. Indeed a change at i is constrained by the two immediate neighbors of stage i. Neither is the other moving stage. One can perform the same two replacements in either order, giving a bijection of galleries. For adjacent indices one must examine an actual incidence problem.

## A three-dimensional quotient

Fix all stages except i and i+1. Passing to the quotient of the common stage i+2 by the common stage i−1 leaves a three-dimensional space. A flag in it is a projective point p on a projective line L. The first move s changes the point on the same line, and the second move t changes the line through the same point. Write the target as (r,M).

For type sts the middle point must be the intersection x of L and M. The lines are distinct by the middle move. We need x different from p and r, which means p is outside M and r is outside L. Conversely these two nonincidences force the lines to be distinct, and their intersection supplies the unique gallery. For type tst the middle line must be the line through p and r. The points must differ and this line must differ from both endpoint lines. The same two nonincidences are necessary and sufficient. Thus the products TₛTₜTₛ and TₜTₛTₜ agree entry by entry, with common kernel the indicator of opposite flags in the quotient.

We isolate what was used about the plane. The record has incidence, a chosen intersection and a chosen join. Their values on coincident inputs will never be tested. The functions may be defined arbitrarily there.
-/

structure FlPlane (P L : Type) where
  lies : P → L → Prop
  meet : L → L → P
  join : P → P → L
  inter : ∀ u v, u ≠ v → ∀ x,
    (lies x u ∧ lies x v) ↔ x = meet u v
  span : ∀ x y, x ≠ y → ∀ u,
    (lies x u ∧ lies y u) ↔ u = join x y

def flSTS {P L : Type} (D : FlPlane P L) (p r : P) (u v : L)
    (x : P) := u ≠ v ∧ D.lies x u ∧ D.lies x v ∧ p ≠ x ∧ r ≠ x

def flTST {P L : Type} (D : FlPlane P L) (p r : P) (u v : L)
    (l : L) := p ≠ r ∧ D.lies p l ∧ D.lies r l ∧ u ≠ l ∧ v ≠ l

/-!

**Theorem 17.1 · The middle point.** For incident endpoint pairs, an sts gallery exists precisely when each endpoint point lies outside the other endpoint line.

**Proof.** A point shared by the two distinct lines is their unique intersection. If either endpoint also lay on the opposite line it would equal that intersection, contradicting the first or last move. Conversely the nonincidences give distinct lines. Their intersection lies on both and can equal neither endpoint.
-/

theorem flMeetTest {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ x, flSTS D p r u v x) ↔ ¬D.lies p v ∧ ¬D.lies r u := by
  constructor
  · rintro ⟨x,ne,f,g,sx,tx⟩
    have a1 := (D.inter u v ne x).mp ⟨f,g⟩
    exact ⟨fun e => sx (((D.inter u v ne p).mp ⟨h,e⟩).trans a1.symm),
      fun e => tx (((D.inter u v ne r).mp ⟨e,k⟩).trans a1.symm)⟩
  · rintro ⟨f,g⟩
    have ne : u ≠ v := fun e => f (e ▸ h)
    have a1 := (D.inter u v ne (D.meet u v)).mpr rfl
    exact ⟨_,ne,a1.1,a1.2,fun e => f (e.symm ▸ a1.2),
      fun e => g (e.symm ▸ a1.1)⟩

/-!

**Exercise 17.2 · The middle line.** Derive the corresponding existence criterion for tst using the join of the two points.

**Solution.** If an endpoint line contains the opposite point it contains both points and equals the joining line, which is forbidden. With both nonincidences the points must be distinct. Their joining line is available and cannot equal either original line.
-/

theorem flJoinTest {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ l, flTST D p r u v l) ↔ ¬D.lies p v ∧ ¬D.lies r u := by
  constructor
  · rintro ⟨l,ne,f,g,sl,tl⟩
    have a1 := (D.span p r ne l).mp ⟨f,g⟩
    exact ⟨fun e => tl (((D.span p r ne v).mp ⟨e,k⟩).trans a1.symm),
      fun e => sl (((D.span p r ne u).mp ⟨h,e⟩).trans a1.symm)⟩
  · rintro ⟨f,g⟩
    have ne : p ≠ r := fun e => f (e.symm ▸ k)
    have a1 := (D.span p r ne (D.join p r)).mpr rfl
    exact ⟨_,ne,a1.1,a1.2,fun e => g (e.symm ▸ a1.2),
      fun e => f (e.symm ▸ a1.1)⟩

/-!

**Lemma 17.3 · No hidden multiplicity.** Any two witnesses for the middle point agree, and likewise any two witnesses for the middle line agree.

**Proof.** Both point witnesses equal the chosen meet of the two lines by the intersection law. Both line witnesses equal the chosen join by the span law. Transitivity gives the two equalities.
-/

theorem flWitnesses {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) :
    (∀ x y, flSTS D p r u v x → flSTS D p r u v y → x = y) ∧
    (∀ l m, flTST D p r u v l → flTST D p r u v m → l = m) := by
  constructor
  · rintro x y ⟨e,i,j,_⟩ ⟨_,s1,t1,_⟩
    exact ((D.inter u v e x).mp ⟨i,j⟩).trans
      ((D.inter u v e y).mp ⟨s1,t1⟩).symm
  · rintro l m ⟨e,i,j,_⟩ ⟨_,s1,t1,_⟩
    exact ((D.span p r e l).mp ⟨i,j⟩).trans
      ((D.span p r e m).mp ⟨s1,t1⟩).symm

/-!

**Exercise 17.4 · Compare the supports.** Combine the two criteria to show that the existence of one gallery is equivalent to the existence of the other. Is this alone a proof of equality for the counting kernels?

**Solution.** Both conditions are equivalent to the same pair of nonincidences. For equality of counts we also use the uniqueness just established, since two sets can be nonempty and have very different sizes. A missing gallery gives a zero coefficient on both sides, while existence gives one on each side.
-/

theorem flBraidSupport {P L : Type} (D : FlPlane P L)
    (p r : P) (u v : L) (h : D.lies p u) (k : D.lies r v) :
    (∃ x, flSTS D p r u v x) ↔ ∃ l, flTST D p r u v l := by
  exact (flMeetTest D p r u v h k).trans
    (flJoinTest D p r u v h k).symm

/-!
# 18. Multiplying any orbit by a panel

Let T(w) denote the orbit indicator with value one at (E,F) exactly when the relative position is w. In particular T at the identity is the diagonal kernel. We know how to square Tᵢ and how to exchange short words of adjacent generators. We still need to see why every orbit is a product of such generators.

## The distinguished completion

Fix E and a panel of type i for F. Let U be the fixed smaller stage of dimension i−1 and W the fixed larger stage of dimension i+1. Filter the plane W/U by the images of Eⱼ ∩ W. The dimension of the jth image equals

dim(Eⱼ ∩ W) − dim(Eⱼ ∩ U).

It rises by at most one at a time, because E increases by one. There are two jumps, say at rows a less than b. Between the two jumps the image is a fixed line L. Completions are parametrized by lines M in W/U. The increase of rank from U to the stage represented by M is the dimension of M intersected with that filtered image. Indeed a vector from Eⱼ ∩ W with class in M already belongs to the inverse image of M. When M equals L the new pivot is a. Otherwise it is b because different lines meet only in zero. The next pivot uses the remaining jump.

Consequently the panel has one flag of position w with letters a,b in the two slots and q flags of position wsᵢ with letters b,a. All other letters are fixed. We can now read the product T(w) Tᵢ at the endpoint by summing over the other members of its panel. For an ascent at i in w, the sole flag of type w is available precisely when the endpoint has position wsᵢ, giving T at wsᵢ. For a descent there are q choices of type w if the endpoint has the shorter position wsᵢ, and q−1 choices if it already has position w. Thus in the descent case we get qT at wsᵢ plus (q−1)T(w). All other panels contain no contributing flags.

## A matrix on two readings

Store the values at the shorter and longer positions in that order. Right multiplication by Tᵢ takes a pair (x,y) to (qy,x+(q−1)y). There is one short neighbor of a long endpoint and none of a short endpoint.
-/

def flStep (q : Int) (p : FlPair) : FlPair :=
  (q*p.2, p.1+(q-1)*p.2)

/-!

**Proposition 18.1 · The two multiplication rules.** Acting on the indicator of the shorter position yields the longer indicator. Acting on the longer yields q times the shorter and q−1 times the longer.

**Proof.** At the shorter endpoint only the second coordinate is counted, with multiplicity q. At the longer endpoint the first contributes once and the second q−1 times. Taking the two coordinate vectors gives the two formulas.
-/

theorem flStepBasis (q : Int) :
    flStep q (1,0) = (0,1) ∧ flStep q (0,1) = (q,q-1) := by
  simp [flStep]

/-!

**Exercise 18.2 · Check the quadratic identity on all readings.** Apply the two-coordinate transformation twice. Compare it with q times the input plus q−1 times its first output.

**Solution.** The first coordinate after two steps is q times the previous second coordinate. Distributing gives qx plus q−1 times qy. The second coordinate is qy plus q−1 times the previous second coordinate. These are precisely the two desired components.
-/

theorem flStepTwice (q : Int) (p : FlPair) :
    flStep q (flStep q p) =
      (q*p.1+(q-1)*(flStep q p).1,
       q*p.2+(q-1)*(flStep q p).2) := by
  apply Prod.ext
  · change q*(p.1+(q-1)*p.2) = q*p.1+(q-1)*(q*p.2)
    rw [Int.mul_add]
    ac_rfl
  · rfl

/-!
## A basis with a geometric proof

Every prefix of a reduced word is reduced. Otherwise shortening it would shorten the whole expression. By Chapter 10 every multiplication in such a word increases length by one. Starting at the diagonal and using the ascent rule at each step proves that the product of the generators along any reduced expression for w equals T(w). It follows at once that these generators span under products and that reduced products are independent of the chosen expression. No presentation theorem for the symmetric group was needed.

In the original sets this has a useful consequence. For fixed endpoints of relative position w and a fixed reduced expression, there is exactly one gallery of that type. For endpoints in any other position there is none. The full word can have several reduced expressions. Each selects its own intermediate flags.

**Lemma 18.3 · A short segment loses no steps.** Suppose a route of length m+n has total distance m+n, with first and second segments contributing at most m and n respectively and their sum bounding total distance from above. Then both bounds are attained.

**Proof.** A strict loss in either segment makes the sum strictly smaller than the given total. Apply this separately to the two upper bounds. For reduced expressions the distances are inversion lengths and subadditivity follows from concatenation of expressions.
-/

theorem flNoLoss (m n x y : Nat) (u : x ≤ m) (v : y ≤ n)
    (w : m+n ≤ x+y) : x = m ∧ y = n := by
  omega

/-!

**Exercise 18.4 · Counting all galleries in a row.** Suppose the current orbit weights x and y are constant on a short and long panel class. Verify that the total after a step is q times the former total, using multiplicities one and q.

**Solution.** Sum the new short value and q copies of the new long value. Expand q−1, cancel the contribution qy with the subtracted qy and obtain q times x+qy. This agrees with the fact that each flag has q outgoing neighbors.
-/

theorem flPanelMass (q : Int) (p : FlPair) :
    (flStep q p).1 + q*(flStep q p).2 = q*(p.1 + q*p.2) := by
  simp only [flStep, Int.sub_mul, Int.one_mul, Int.mul_add,
    Int.mul_sub]
  omega

/-!
# 19. Forgetful maps become projections

Let π forget some stages of a full flag, leaving a partial flag of fixed type over a finite field. Work on complex functions. Pullback P makes functions constant on each fiber, and pushforward Q sums the values over a fiber. With counting inner products the two maps are adjoint. Expand the inner product on the full flag space and group its terms according to the value of π. The common value of the pulled back factor can be taken outside the inner sum.

Every fiber has the same size d. The group acts transitively downstairs and its action gives bijections between fibers. More concretely a completion chooses complete flags in all successive subquotients, giving a product of the counts of Chapter 14. The composite QP downstairs is multiplication by d. The opposite composite upstairs is the operator J of summation within a fiber. It satisfies J² = dJ and is self-adjoint. Dividing by d gives the orthogonal projection onto the image of pullback. Forgetting a single stage recovers the full panel operator of Chapter 16.

## A splitting criterion

Suppose maps u and v satisfy vu = id on their smaller space. In the example take u to be pullback and v to be normalized pushforward. Their opposite composite is idempotent, with fixed points the image of u. The next claims require only maps of sets.
-/

def flProject {U V : Type} (u : U → V) (v : V → U) (x : V) :=
  u (v x)

/-!

**Lemma 19.1 · The other composite.** Under the splitting hypothesis, applying the projection twice gives the same result as applying it once.

**Proof.** Expand both occurrences and apply the hypothesis to the middle pair of maps at v(x). This leaves u applied to v(x).
-/

theorem flIdempotent {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (x : V) :
    flProject u v (flProject u v x) = flProject u v x := by
  unfold flProject
  rw [e]

/-!

**Proposition 19.2 · Identifying the image.** A point is fixed exactly when it has the form u(y).

**Proof.** A fixed point x already equals u applied to v(x). Conversely an input of the form u(y) lets the maps v and u cancel immediately on y.
-/

theorem flFixed {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (x : V) :
    flProject u v x = x ↔ ∃ y, u y = x := by
  constructor
  · intro h
    exact ⟨v x,h⟩
  · rintro ⟨y,rfl⟩
    unfold flProject
    rw [e]

/-!

**Exercise 19.3 · Compress an operator.** For an endomorphism f downstairs consider the map ufv upstairs. Show that this construction preserves composition and sends the identity to the projection.

**Solution.** In the composite ufvugv cancel vu on the value of g. For the identity the two maps remaining are just u and v. This explains why the new operator algebra has the projection as its unit.
-/

theorem flCorner {U V : Type} (u : U → V) (v : V → U)
    (e : ∀ y, v (u y) = y) (f g : U → U) :
    (u ∘ f ∘ v) ∘ (u ∘ g ∘ v) = u ∘ (f ∘ g) ∘ v ∧
    u ∘ id ∘ v = flProject u v := by
  refine ⟨?_,rfl⟩
  funext x
  simp only [Function.comp_apply,e]

/-!
## Parabolic kernels

Let H denote the commuting algebra upstairs and e the normalized projection. The algebra of commuting operators on partial flags identifies with eHe. Indeed the two maps in the exercise intertwine the group action. Compression from upstairs to downstairs sends a to vau. This recovers f from ufv. Conversely sending vau back gives eae, hence recovers a if a belongs to eHe. These identities prove surjectivity and injectivity along with the product rule.

In the orbit basis J is the sum of T(w) over permutations preserving each block cut out by the retained dimensions. Equality of the two partial flags says that at each retained index i the diagonal rank is i. This is equivalent to preservation of the first i letters as a set, or equivalently preservation of each successive block. These permutations form the parabolic subgroup generated by swaps at forgotten indices.

**Exercise 19.4 · Two levels of averaging.** Suppose each coarse fiber is a union of m fine fibers of size d. A function constant on each fine fiber takes values y₁ through yₘ there. Check the counting identity for recovering its total from the sum of the fine values. Explain the implication for the two normalized projections.

**Solution.** Every fine value occurs d times, so the total is d times the sum of those values. Dividing by md gives their average. For an arbitrary function, averaging first on fine fibers preserves each fine total, hence every coarse total. Coarse averaging followed by fine averaging also agrees with coarse averaging alone, since a coarse constant is fine constant. The formal calculation checks the summation identity on natural weights.
-/

theorem flFineTotals {U : Type} (xs : List U) (f : U → Nat)
    (d : Nat) :
    flTotal xs (fun x => d*f x) = d * flTotal xs f := by
  exact (flTotalMul xs f d).1

/-!
# 20. Finding the Steinberg representation

Take all complex functions on the complete flags over the field with q elements. For each i the panel sum Jᵢ has as image the functions pulled back from flags missing stage i. Consider the orthogonal complement S of the sum of these images. Since each Jᵢ is self-adjoint, S is the intersection of their kernels. Equivalently every Tᵢ acts on S by minus the identity. These equations are stable under G, so S is a subrepresentation. We will prove it is irreducible and compute its dimension. This realizes the Steinberg representation of GLₙ over the finite field with complex coefficients.

## A line visible in one row

Fix the standard flag E with stabilizer B. A B-invariant function f is specified by values f(w) on the cells. At a panel connecting a shorter word w and a longer word wsᵢ the vanishing equation is

f(w) + q f(wsᵢ) = 0.

Thus f(w) is its value at the identity times (−1/q) raised to ℓ(w). This follows by moving along a reduced expression. Conversely those values satisfy every panel equation by Chapter 18. Hence the B-invariant part of S has dimension exactly one. S itself will usually be much larger.

To avoid dividing, one can choose the value at the longest word to be one and work toward the shorter words, multiplying by −q at each step. Write h for the number of downward steps from that word, namely the longest length minus the present length.
-/

def flSignRow (q : Int) (h : Nat) := (-q)^h

/-!

**Lemma 20.1 · Vanishing on panels.** A short value with parameter h+1 and a long value with parameter h in this row satisfy the zero sum equation.

**Proof.** Factor the extra power of minus q from the short value. The remaining power is the long value. Its two coefficients cancel.
-/

theorem flSignPanel (q : Int) (h : Nat) :
    flSignRow q (h+1) + q * flSignRow q h = 0 := by
  unfold flSignRow
  rw [Int.pow_succ, Int.mul_comm _ (-q), Int.neg_mul]
  omega

/-!

**Exercise 20.2 · Uniqueness along a chain.** If an integer sequence f satisfies this panel equation at every height, express f(h) using f(0).

**Solution.** The initial value is multiplied by one at height zero. Each equation determines the next value as minus q times the present one. Induction gives the stated power times the initial value.
-/

theorem flSignChain (q : Int) (f : Nat → Int)
    (e : ∀ h, f (h+1) + q*f h = 0) (h : Nat) :
    f h = flSignRow q h * f 0 := by
  induction h with
  | zero => simp [flSignRow]
  | succ n ih =>
    have k := e n
    rw [ih] at k
    unfold flSignRow at k ⊢
    rw [Int.pow_succ, Int.mul_comm _ (-q), Int.mul_assoc,
      Int.neg_mul]
    omega

/-!
## Why one line implies irreducibility here

Every nonzero G-stable subspace of this function representation contains a nonzero B-fixed vector. Indeed choose a function nonzero at some flag and translate it to make its value at E nonzero. Averaging over B preserves that value because each element fixes E. The average remains in the subspace. A proper nonzero G-stable subspace of S would have a nonzero orthogonal complement within S, also stable since the action permutes an orthonormal basis upstairs. Their two nonzero B-fixed parts would contradict the line calculation. This proves irreducibility.

## The trace of the projection

Let P be orthogonal projection onto S. Its kernel belongs to the commuting algebra since the action is unitary. Write c for its diagonal entry, independent of the flag by transitivity. The column at E is B-invariant and lies in S, so the column takes value c times (−1/q) to the power ℓ(w) on position w from E. This column is nonzero because the subspace has a function nonzero at E. Its squared norm equals c, since P is a self-adjoint idempotent and we projected a unit vector. Using the cell counts gives

c = c² Σ over w of q to the power −ℓ(w).

In particular c is positive real. Set N equal to n(n−1)/2. Replacing every letter j by n+1−j swaps inversions and increasing pairs. This bijection changes length ℓ to N−ℓ. Thus the sum in the formula is Pₙ(q) divided by q to the power N. Solve for c and multiply by the number Pₙ(q) of diagonal entries. Since the trace of an idempotent is its rank we obtain dim S = q to the power N.

**Exercise 20.3 · Clearing the denominators in dimension three.** In the normalization with value one on the longest cell, compute the squared norm from the six cells. Show it is q cubed times the flag count.

**Solution.** The lengths are zero, one twice, two twice and three. Each length j contributes q to the power j times q to the power 2(3−j). The terms sum to q⁶ + 2q⁵ + 2q⁴ + q³. Factoring q cubed leaves the weight polynomial of the six cells. The arithmetic check uses natural q.
-/

theorem flSignNorm (q : Nat) :
    q^6 + 2*q^5 + 2*q^4 + q^3 =
      q^3*(q^3 + 2*q^2 + 2*q + 1) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add,
    Nat.mul_one]
  rw [show q*q*q*(2*(q*q)) = 2*(q*q*q*q*q) by ac_rfl,
    show q*q*q*(2*q) = 2*(q*q*q*q) by ac_rfl]
  ac_rfl

/-!

**Exercise 20.4 · The rank two shadow.** In dimension two the only panel contains the entire projective line. Compare the predicted dimension with the kernel of summation and recover the case of Chapter 5.

**Solution.** There are q+1 flags and the sum map is onto because a point mass maps to one. Its kernel has dimension q, which is q to the first power. At q equal to two this is the plane of triples with zero total. Over the integers the direct sum splitting needed for an orthogonal projection can fail, as the mass test of Chapter 5 showed.
-/

theorem flRankTwo (q : Nat) :
    flFlags q 2 = q+1 ∧ flFlags 2 2 - 1 = 2 := by
  simp [flFlags, flLines, Nat.add_comm]

/-!
# 21. A product with a variable parameter

We began with a separate commuting algebra for each finite field. Their underlying functions live on sets of different sizes. The orbit bases, however, have exactly the same labels. We can exploit this coincidence to define an algebra over the polynomial ring in a single variable q. This is the Iwahori–Hecke algebra of the symmetric group in the unnormalized basis.

## Constructing the integral form

Take the free module over the integers in q with basis T(w) indexed by permutations. For each simple reflection s define the operator of right multiplication by T(s) using the ascent and descent formulas of Chapter 18. Its matrix entries lie in the polynomial ring. For any w choose a reduced expression. Define right multiplication by T(w) by applying the corresponding simple operators successively, in the order of the word. Extend linearly in w.

Why is this independent of the chosen expression? Evaluate at any prime power q. We recover the convolution operator for the actual finite flag space by the reduced gallery argument. The difference of any two proposed matrix entries is an integer polynomial vanishing at infinitely many distinct integers. A nonzero polynomial over the rationals has at most its degree many roots, by successively dividing out the linear factors. Thus each difference is identically zero. Applying the same reasoning to the structure constants of the associator proves associativity. The empty word gives the right identity. Acting by a reduced word on the identity follows only ascents, proving the left identity as well.

This procedure gives a free algebra as a module, without needing to show that a list of generators and relations is complete. It is legitimate to substitute even q equal to zero after construction. The quotient formulas for projections of Chapter 19 must still be checked before use at a new parameter.

## Six positions at once

For S₃ put the basis in order e, s, t, st, ts, sts. Right multiplication by s pairs the shorter and longer words (e,s), (t,ts), (st,sts). Right multiplication by t pairs (e,t), (s,st), (ts,sts). In each pair apply the same two-coordinate step. Here are explicit matrices in the form of functions on six integer coefficients.
-/

abbrev FlSix := Int × Int × Int × Int × Int × Int

def flS (q : Int) (p : FlSix) : FlSix :=
  let (u,v,w,x,y,z) := p
  (q*v,u+(q-1)*v,q*y,q*z,w+(q-1)*y,x+(q-1)*z)

def flT (q : Int) (p : FlSix) : FlSix :=
  let (u,v,w,x,y,z) := p
  (q*w,q*x,u+(q-1)*w,v+(q-1)*x,q*z,y+(q-1)*z)

/-!

**Proposition 21.1 · The braid for every integral specialization.** Applying the operators in order s,t,s gives the same six outputs as applying them in order t,s,t, for arbitrary integer q and arbitrary input.

**Proof.** Write d for q−1 and the input as (u,v,w,x,y,z). The first three outputs in either order are q³z, q²(y+dz), q²(x+dz). For the two length-two outputs one obtains q times w and q times v respectively, each with the added terms qd(x+y)+qd²z. In the last output the coefficients of u,v,w,x,y,z are 1,d,d,d²,d²,qd+d³ respectively. These follow by substituting the three changes of pairs and distributing. The code carries out the substitution while keeping d grouped.
-/

theorem flBraid (q : Int) (p : FlSix) :
    flS q (flT q (flS q p)) = flT q (flS q (flT q p)) := by
  rcases p with ⟨u,v,w,x,y,z⟩
  simp only [flS, flT, Prod.mk.injEq]
  generalize q - 1 = d
  simp only [Int.mul_add]
  repeat' first | constructor | ac_rfl

/-!

**Exercise 21.2 · At q equal to one.** Determine the two actions on the six entries. What algebra is obtained for general n?

**Solution.** With q equal to one each step interchanges its paired coordinates. The two operators are exactly right multiplication by the adjacent transpositions on the group basis. In general the descent and ascent formulas both send T(w) to T(ws). Multiplication by any word therefore realizes group multiplication and the specialization is the group algebra.
-/

theorem flSymmetric (u v w x y z : Int) :
    flS 1 (u,v,w,x,y,z) = (v,u,y,z,w,x) ∧
    flT 1 (u,v,w,x,y,z) = (w,x,u,v,z,y) := by
  simp [flS,flT]

/-!
## The other easy specialization

At q equal to zero the generator satisfies T(s)² = −T(s). Negating gives an idempotent. On the basis signed by parity of length, that idempotent takes a word with an ascent at the chosen positions to the longer word and leaves a word with a descent fixed. This is an elementary sorting operation. The braid still holds by the integral construction. In contrast the reflection at q equal to one undoes a previous exchange.

**Exercise 21.3 · A lost inverse.** At zero show that the s operator composed with itself is its negative. Exhibit a nonzero six-entry vector killed by it.

**Solution.** A pair (x,y) is sent to (0,x−y), which on the next step becomes (0,y−x). A pair with x equal to y is killed. Taking both entries one on the first pair and zero elsewhere gives the promised vector.
-/

theorem flZeroParameter (p : FlSix) :
    flS 0 (flS 0 p) =
      (let (u,v,w,x,y,z) := flS 0 p
       (-u,-v,-w,-x,-y,-z)) ∧
    flS 0 (1,1,0,0,0,0) = (0,0,0,0,0,0) ∧
    ((1,1,0,0,0,0) : FlSix) ≠ (0,0,0,0,0,0) := by
  rcases p with ⟨u,v,w,x,y,z⟩
  simp [flS]

/-!

**Lemma 21.4 · The determinant obstruction in a pair.** If the parameter is a nonzero integer, the only coefficient pair sent to zero by the step is zero.

**Proof.** The first output is q times the second input. Cancellation in the integers gives a zero second input. Substitution in the other output then gives a zero first input. This is injectivity over the integers. Surjectivity needs a stronger condition, since the first output must be divisible by q.
-/

theorem flKernelTest (q : Int) (h : q ≠ 0) (p : FlPair)
    (e : flStep q p = (0,0)) : p = (0,0) := by
  rcases p with ⟨x,y⟩
  simp only [flStep, Prod.mk.injEq] at e
  have z := (Int.mul_eq_zero.mp e.1).resolve_left h
  subst y
  simpa using e.2

/-!
# 22. Reversing the parameter

A reflection in a group algebra is its own inverse. In the Hecke algebra the quadratic equation gives T(s)(T(s)−(q−1)) = q. We therefore invert q. In fact adjoin a parameter v and its inverse with q = v² and use the Laurent polynomial ring with integer coefficients. Put H(w) = v raised to −ℓ(w) times T(w). Write d = v − v⁻¹. The multiplication rules become

H(w)H(s) = H(ws) at an ascent,

H(w)H(s) = H(ws) + dH(w) at a descent.

In particular H(s)² = 1 + dH(s), so its inverse is H(s)−d. Replacing v by its reciprocal changes the sign of d. The inverse generator is exactly the version that satisfies the quadratic relation with this new sign.

## Defining the bar without assuming a presentation

Define the bar of H(w) to be the multiplicative inverse of H(w⁻¹). Extend additively and replace v by v⁻¹ in each coefficient. The order in this definition matters. If w is expressed by a reduced word, the inverse permutation has the reversed reduced word. Taking the multiplicative inverse of the corresponding product reverses the order again. The bar of H(w) therefore multiplies the inverse generators in the original order.

To check multiplicativity against a simple generator, an ascent just appends one inverse generator to this expression. At a descent write w = us with ℓ(u) one less. Then the bar of H(w) times the inverse generator is the bar of H(u) times the square of that inverse. The inverse square equals one minus d times the inverse, so the result is the bar of H(u) minus d times the bar of H(w). That is precisely the bar applied to the descent formula. Since the simple generators generate, the bar is multiplicative on the whole algebra. Applying it twice fixes the coefficients and the generators. Thus it is a semilinear involution.

## Calculating with the signed coefficient

To verify the one-generator identities without fractions use an integer parameter d. In coordinates x+yH, multiplication with H² = 1+dH has the following form. The map from the law at d to the law at −d sends H to the inverse of the generator there, namely H plus d. This change of sign between source and target explains the plus in the coordinate formula.
-/

def flNormMul (d : Int) (p r : FlPair) : FlPair :=
  (p.1*r.1+p.2*r.2,
   p.1*r.2+p.2*r.1+d*(p.2*r.2))

def flChange (d : Int) (p : FlPair) : FlPair :=
  (p.1+d*p.2,p.2)

/-!

**Lemma 22.1 · A two-sided inverse.** In the law at d the element with coordinates (−d,1) is inverse on both sides to the generator (0,1).

**Proof.** The product of the second entries gives the constant one. In either order the coefficient of the generator contains minus d from the mixed terms and d from the square, so vanishes.
-/

theorem flInverse (d : Int) :
    flNormMul d (0,1) (-d,1) = (1,0) ∧
    flNormMul d (-d,1) (0,1) = (1,0) := by
  simp [flNormMul]
  omega

/-!

**Proposition 22.2 · A ring comparison.** The coordinate change from d to its negative preserves the product of any two integer pairs.

**Proof.** Write the inputs as (x,y) and (u,w). In the changed product the constant term expands to xu + yw + d(xw+yu) + d²yw. Multiplying the two changed inputs gives the same constant term. In the other coordinate the two extra copies of dyw from the mixed terms combine with the target contribution −dyw to leave one copy. This equals the source generator coefficient.
-/

theorem flCompareSigns (d : Int) (p r : FlPair) :
    flChange d (flNormMul d p r) =
      flNormMul (-d) (flChange d p) (flChange d r) := by
  rcases p with ⟨x,y⟩
  rcases r with ⟨u,w⟩
  simp only [flChange, flNormMul, Prod.mk.injEq, Int.mul_add,
    Int.add_mul, Int.neg_mul]
  constructor
  · ac_rfl
  · rw [show y*(d*w) = d*(y*w) by ac_rfl,
      show d*y*w = d*(y*w) by ac_rfl]
    omega

/-!

**Exercise 22.3 · Return to the original parameter.** Show that applying the comparison at d and then the comparison at −d gives the identity.

**Solution.** The second coordinate stays fixed. The first gains d times that coordinate and then loses the same amount. This provides the inverse without dividing by any coefficient.
-/

theorem flReturn (d : Int) (p : FlPair) :
    flChange (-d) (flChange d p) = p := by
  rcases p with ⟨x,y⟩
  apply Prod.ext
  · change x+d*y+(-d)*y = x
    rw [Int.neg_mul]
    omega
  · rfl

/-!
## Lower terms in a reduced word

Expand the bar of H(w) by replacing each H(s) with H(s)−d. The term using every generator is H(w). Any other term uses fewer than ℓ(w) generators and can contain only basis vectors of smaller length, by the one-step rules. More precisely the expansion is supported below w in Bruhat order. A product along a subword has terms obtained by taking or omitting yet more letters in the descent rule. Every such permutation is below w. One geometric proof uses the space of galleries in which each step may also stay still.

Fix the starting flag. The space of these galleries of a fixed reduced type is an iterated projective line bundle, since the next stage is chosen from all lines in a two-dimensional quotient varying in a vector bundle. It is projective and irreducible. Galleries moving at every step form a nonempty open dense set. By the distinguished completion rule their endpoints run over C(w). Indeed over any field a step from the shorter position must enter the longer, and at the end the short predecessors are uniquely recovered. The last projection therefore has image X(w) by properness and density. Choosing the coordinate flags obtained by successive swaps or omissions gives every subword endpoint inside this image. This proves the asserted support and suggests a geometric source for a triangular change of basis.

**Exercise 22.4 · An involution on a two-term word.** In the algebra generated by one H, classify the integer pairs that are unchanged by the comparison at a fixed nonzero d when compared as coordinate lists.

**Solution.** The first coordinate agrees just when d times the second vanishes. Since d is nonzero the second entry must be zero. The point is that fixed coordinates under this comparison differ from bar invariance over Laurent coefficients, where the coefficients also change.
-/

theorem flStatic (d : Int) (h : d ≠ 0) (x y : Int) :
    flChange d (x,y) = (x,y) ↔ y = 0 := by
  simp only [flChange, Prod.mk.injEq]
  constructor
  · intro e
    have k : d*y = 0 := by omega
    exact (Int.mul_eq_zero.mp k).resolve_left h
  · intro e
    rw [e]
    simp

/-!
# 23. A self-dual basis and a surplus term

A reduced expression computes H(w) by multiplying the H(s) in sequence. Each generator changes under the bar. There is a particularly simple correction. Put C′(s) = H(s) + v⁻¹. Its bar equals H(s) − (v−v⁻¹) + v, giving back the same element. In the counting basis this correction reads v⁻¹ times the full panel sum. Every ordered product of these corrections is again fixed. Do two reduced words for the same permutation give equal corrected products?

## The triangular requirement

Seek a bar-invariant element C′(w) with leading term H(w), supported at w and smaller elements in Bruhat order, and all lower coefficients polynomials in v⁻¹ without constant term. This last restriction prevents ambiguity. In the difference between two candidates take a nonzero coefficient of maximal length. By triangularity of the bar its Laurent polynomial equals its image under v going to v⁻¹. Since it has strictly negative powers and the reflected polynomial has strictly positive powers this is impossible.

To prove existence proceed by length. The bar of H(w) minus H(w) is a linear combination of the already constructed C′(x) for x strictly below w. Indeed the triangular changes of basis on this finite lower set can be inverted by successive subtraction of leading terms. Call the coefficients b(x). The bar takes the difference to its negative. Each b(x) therefore goes to its own negative and has constant term zero since we work over the integers. Let a(x) be its strictly negative part. Then b(x) equals a(x) minus the reflected a(x). Adding the sum of a(x)C′(x) to H(w) gives the desired fixed element. Lower terms still have strictly negative powers because multiplying such polynomials cannot introduce a nonnegative exponent.

The coefficients also have a parity restriction. Give v degree one modulo two and H(x) degree ℓ(x) modulo two. Both terms in the descent rule preserve the required degree since d has odd degree. The bar preserves this grading. Each step of the construction keeps the degree of H(w), including selection of the negative powers. Moreover in a product of k inverse generators every coefficient of H(x) has lowest exponent at least ℓ(x)−k. This follows by induction: a step raising length contributes no scalar, a lowering step improves the bound, and a step keeping length can lose at most one power. The triangular subtractions preserve this bound because the differences of lengths add along a chain. More explicitly, a coefficient bounded below by ℓ(y)−ℓ(w) multiplying a lower entry bounded by ℓ(x)−ℓ(y) cannot produce an exponent below ℓ(x)−ℓ(w).

Consequently after multiplying C′(w) by v to the power ℓ(w) and converting to the T basis, the coefficient of T(x) is a polynomial P(x,w) in q = v². The leading coefficient P(w,w) is one. For x strictly below w the degree of P(x,w) is at most the integer part of (ℓ(w)−ℓ(x)−1)/2. These are the Kazhdan–Lusztig polynomials in our normalization. Neither the definition nor this proof gives an obvious reason for the nonnegativity of every coefficient.

**Lemma 23.1 · The largest allowed degree.** Let the length gap be g positive. A term with q-degree j contributes a strictly negative power after normalization exactly when j is at most the integer part of (g−1)/2.

**Proof.** Its normalized exponent is 2j−g. Thus 2j must be strictly smaller than g, or equivalently at most g−1. Dividing by two with integer rounding gives the bound.
-/

theorem flKLdegree (g j : Nat) (h : 0 < g) :
    2*j < g ↔ j ≤ (g-1)/2 := by
  omega

/-!
## Testing two reduced words

Return to S₃. Put J(s) = 1 + T(s) and similarly for t. The product J(s)J(t) has one copy each of the identity, T(s), T(t), T(st). Normalization by v⁻² leaves all lower coefficients strictly negative in degree when expressed in the H basis, so this gives C′(st). The three steps sts are more interesting. Right multiplication of the four-term sum by the final panel gives coefficients

(1+q, 1+q, 1, 1, 1, 1).

The extra q at the first two entries comes from the subword ss and the two single appearances of s. Compared with the equally weighted sum of all six basis vectors, the excess is qJ(s). The reversed choice tst instead has excess qJ(t).
-/

def flPlus (p r : FlSix) : FlSix :=
  let (u,v,w,x,y,z) := p
  let (i,j,k,l,m,n) := r
  (u+i,v+j,w+k,x+l,y+m,z+n)

def flJS (q : Int) (p : FlSix) := flPlus p (flS q p)
def flJT (q : Int) (p : FlSix) := flPlus p (flT q p)
def flStart : FlSix := (1,0,0,0,0,0)

/-!

**Proposition 23.2 · The full panel products.** Starting at the identity, the orders sts and tst give the two coordinate lists just described for every integral q.

**Proof.** For sts the first two steps give (1,1,1,1,0,0). The final panel sums the pair of two ones and the two pairs of one and zero. The former gives q+1 twice and each latter gives one twice. For tst interchange s and t, which exchanges the second and third coordinates as well as the fourth and fifth.
-/

theorem flFullPanels (q : Int) :
    flJS q (flJT q (flJS q flStart)) = (1+q,1+q,1,1,1,1) ∧
    flJT q (flJS q (flJT q flStart)) = (1+q,1,1+q,1,1,1) := by
  simp [flJS, flJT, flStart, flPlus, flS, flT]
  omega

/-!

**Exercise 23.3 · A failed braid.** For which integral values of q are the two expanded full panel products equal?

**Solution.** Compare the second coordinates. Equality requires 1+q = 1, hence q is zero. At zero the remaining entries agree as well. This test is made before normalization, since the normalized generators require v invertible.
-/

theorem flPanelTest (q : Int) :
    flJS q (flJT q (flJS q flStart)) =
      flJT q (flJS q (flJT q flStart)) ↔ q = 0 := by
  rw [(flFullPanels q).1, (flFullPanels q).2]
  constructor
  · intro h
    have k : 1 + q = 1 := congrArg (fun p : FlSix => p.2.1) h
    omega
  · rintro rfl
    rfl

/-!
Divide the sts expansion by v cubed. The excess becomes C′(s), already fixed by the bar. Subtracting it leaves a fixed element with leading term H(sts). Every shorter x has coefficient v raised to ℓ(x)−3, which has strictly negative degree. Uniqueness now identifies the remainder with C′(sts). Thus all six P(x,sts) are one. The other reduced expression gives the same corrected answer after its own subtraction.

**Exercise 23.4 · Solve the panel correction.** Suppose one subtracts a scalar multiple of the two-term s panel by writing the sts product as the uniform vector plus a pair of equal extra entries in positions e and s. Determine that scalar and check uniqueness.

**Solution.** Equating the first coordinate with one plus the proposed scalar forces the scalar to be q. Substitution gives the second coordinate correctly and the remaining four entries already agree. This is the unnormalized coefficient of the correction.
-/

theorem flCorrectionUnique (q k : Int) :
    flJS q (flJT q (flJS q flStart)) =
      flPlus (1,1,1,1,1,1) (k,k,0,0,0,0) ↔ k = q := by
  rw [(flFullPanels q).1]
  simp only [flPlus, Prod.mk.injEq]
  omega

/-!
## What geometry must explain

The complete galleries with stationary steps allowed in Chapter 22 have a fiber of size q+1 over the two positions e and s for the word sts. The other fibers have size one. More geometrically the extra choices occur when the two endpoint lines coincide in the projective plane of Chapter 17. In that case any point on the common line can be the middle point and the middle line is fixed. For distinct lines the middle point is their unique intersection. Thus each exceptional fiber is a projective line, with the excess q marking the difference from a point.

Compare the projective line over the singular point of Chapter 13. There the exceptional point has codimension three. Here the exceptional locus consists of the cells e and s and has codimension two in the three-dimensional flag space. A line over a point contributed a term we wanted to remember in the first case, while here we removed an entire lower panel contribution to get the self-dual basis. A theory that distinguishes these situations must account for both the fiber and where it sits. This will lead us from ordinary functions to complexes of sheaves.
-/

/-!
# 24. From an open cover to an obstruction

On the complex projective line choose the closed point at infinity and its affine complement. A function constant on each of the two pieces consists of two numbers. Suppose we put a one-dimensional vector space at every point instead. How much information is missing from this list of dimensions?

**Figure 24 · An overlap test.** Local sections on two open sets restrict to their intersection. A global section supplies matching restrictions, and matching sections must glue uniquely.

## Topology and coefficients

From G14 we retain the language of restriction, gluing and derived global sections. We change the topology and the coefficients. Until we explicitly discuss finite fields, take a complex algebraic variety with its ordinary analytic topology and rational vector spaces as coefficients. A sheaf here does not have to be a module over regular functions. Its local sections need not be algebraic functions. Write Q for the field of rational numbers and Q on a space for the constant sheaf with that fiber.

A presheaf assigns a space F(U) to every open set U, together with linear maps from sections on larger opens to sections on smaller ones. Restriction to the same open is the identity and successive restrictions compose. The sheaf axiom says that sections on a cover agreeing on all overlaps glue uniquely. In particular F of the empty set is the zero vector space. The constant sheaf consists of locally constant functions. Merely giving one rational number per nonempty open would fail to glue two distinct values on a disconnected open.

For two opens U and V covering Y, put W equal to their intersection. The sequence

0 → F(Y) → F(U) ⊕ F(V) → F(W)

is exact at its first two nonzero terms, with last arrow the difference of restrictions. Uniqueness gives injectivity on the left. Existence identifies the kernel of the difference with the image. Surjectivity on the right would be an additional requirement.

## What the two pieces can see

In a model of one cover let a and b be restriction maps into overlap data. Encode a compatible pair by its two entries and the proof that their restrictions agree. This construction only uses sets, so we can test the precise role of uniqueness separately from linearity.
-/

def ShMatch {U V W : Type} (a : U → W) (b : V → W) :=
  { p : U × V // a p.1 = b p.2 }

/-!

**Lemma 24.1 · A universal restriction.** Suppose maps u and v from a space of parameters P to U and V have equal restrictions at every parameter. Then there is a map to matching pairs with those two components.

**Proof.** At a parameter p place u(p) and v(p) in the two slots. The compatibility equation at p gives exactly the certificate required by the subtype. The projections recover the prescribed values by construction.
-/

theorem shMatchExists {P U V W : Type} (a : U → W) (b : V → W)
    (u : P → U) (v : P → V) (h : ∀ p, a (u p) = b (v p)) :
    ∃ f : P → ShMatch a b,
      (∀ p, (f p).val.1 = u p) ∧ (∀ p, (f p).val.2 = v p) := by
  exact ⟨fun p => ⟨(u p,v p), h p⟩, fun _ => rfl, fun _ => rfl⟩

/-!

**Exercise 24.2 · The separatedness check.** Show that two maps from P to the space of matching pairs with equal first and second components at each parameter are equal.

**Solution.** Fix a parameter. Equality of the components identifies the pairs, and the two proofs of compatibility do not constitute extra data in the subtype. Apply function extensionality to the resulting pointwise equality.
-/

theorem shMatchUnique {P U V W : Type} {a : U → W} {b : V → W}
    (f g : P → ShMatch a b)
    (u : ∀ p, (f p).val.1 = (g p).val.1)
    (v : ∀ p, (f p).val.2 = (g p).val.2) : f = g := by
  funext p
  exact Subtype.ext (Prod.ext (u p) (v p))

/-!
## A cover whose overlap has two components

Remove the origin from the complex plane. Let U and V be the complements there of the positive and negative real rays respectively. Both are connected. Their intersection consists of the upper and lower half planes. For the constant sheaf a section over the overlap is a pair of numbers. The difference of two restrictions has the same value on both components. In particular a section with values zero above and one below cannot be obtained in this way.

Use integer coefficients for the next two checks. Exactly the same subtractions apply over Q. On the overlap record the lower value minus the upper one.
-/

def shJump (p : Int × Int) : Int := p.2 - p.1

def shDiff (u v : Int) := (v-u,v-u)

/-!

**Proposition 24.3 · Which differences come from the opens?** An integer pair on the overlap is a difference of two restrictions exactly when its jump is zero.

**Proof.** A difference has equal coordinates, hence zero jump. Conversely zero jump makes both entries equal to the first. Take zero on the first open and that common value on the second.
-/

theorem shZeroJump (p : Int × Int) :
    (∃ u v, shDiff u v = p) ↔ shJump p = 0 := by
  obtain ⟨x,y⟩ := p
  simp only [shDiff, shJump, Prod.mk.injEq]
  constructor
  · rintro ⟨u,v,h,k⟩
    omega
  · intro h
    exact ⟨0,x,by omega,by omega⟩

/-!

**Exercise 24.4 · Classifying the obstruction.** Show that two overlap pairs have the same jump exactly when adding a common restriction difference to both entries of the first gives the second. Show also that every integer occurs as a jump.

**Solution.** Equality of the jumps says that the change in the upper coordinate equals the change in the lower one. Use this common change as the section on the second open and zero on the first. Conversely adding the same number to both entries leaves the jump unchanged. To prescribe a jump put zero above and the prescribed value below.
-/

theorem shJumpClasses (p q : Int × Int) :
    (shJump p = shJump q ↔
      ∃ u v, q.1 = p.1 + (v-u) ∧ q.2 = p.2 + (v-u)) ∧
    (∀ k, ∃ r, shJump r = k) := by
  unfold shJump
  constructor
  · constructor
    · intro h
      exact ⟨0,q.1-p.1,by omega,by omega⟩
    · rintro ⟨u,v,h,k⟩
      omega
  · intro k
    exact ⟨(0,k),by simp⟩

/-!
# 25. Local systems and a circuit around zero

A stalk Fₓ is the space of germs at x. Two sections on neighborhoods of x define the same germ when their restrictions agree on some smaller neighborhood. In particular, a section with zero germ at each point is zero, by uniqueness of gluing. A sheaf morphism is an isomorphism if it is one on every stalk. Indeed a target section admits local preimages by surjectivity on germs, shrinking neighborhoods to obtain equality of sections. On overlaps the differences of those preimages have zero germs everywhere by injectivity. The preimages therefore glue uniquely.

A local system is a sheaf locally isomorphic to a constant sheaf. On a small connected trivializing open, two points have canonically identified fibers once a trivialization is given. Changing trivialization multiplies both by the same matrix on a connected overlap. Composing these identifications along subdivisions of a path gives parallel transport. Refinement does not change the answer. A grid of small rectangles in a homotopy shows that the result depends only on the path class with endpoints fixed, since transport around each small rectangle in a trivializing open is the identity.

## Making a local system on the punctured plane

Use the two slit opens of Chapter 24 and the same vector space E on both. Glue by the identity on the upper half plane and an invertible map M on the lower half plane. Choose a direction for the generating loop so that its transport is M. A section gives two vectors that must agree on the upper overlap. On the lower overlap the common vector must be fixed by M. Conversely a fixed vector gives a section. A loop with opposite orientation uses the inverse and gives the same test for sections.

This construction captures every finite rank local system on the punctured plane. Both slit opens are contractible, so transport trivializes the system on each. A change of frame on the second open sets the upper comparison to the identity. The residual simultaneous change of frame conjugates M. Equivariant identifications of fibers give sheaf maps, since the maps on the two trivializing opens then agree on both components of the overlap.

Take a shear on a plane. Its matrix differs from the identity by a square-zero operator of rank one. Keep an integer lattice inside the rational representation, and allow any integer to specify the number of turns.
-/

def shTurn (n : Int) (p : Int × Int) := (p.1 + n*p.2,p.2)

/-!

**Proposition 25.1 · The transport law.** Applying the shear for n turns and then m turns is the shear for m plus n turns. In particular transport for the opposite number of turns undoes the first transport.

**Proof.** The second coordinate stays fixed. The first acquires n times the second and then m times the same second coordinate. Distributivity combines the additions, and opposite coefficients add to zero.
-/

theorem shComposeTurns (m n : Int) (p : Int × Int) :
    shTurn m (shTurn n p) = shTurn (m+n) p ∧
    shTurn (-n) (shTurn n p) = p := by
  obtain ⟨x,y⟩ := p
  simp only [shTurn, Prod.mk.injEq, Int.add_mul, Int.neg_mul]
  exact ⟨⟨by omega,trivial⟩,by omega,trivial⟩

/-!

**Exercise 25.2 · The global sections.** Determine the lattice vectors fixed by one turn. Show that those vectors are fixed by every integer number of turns.

**Solution.** Equality of the first coordinates gives x plus y equal to x. Thus y must vanish, and then every multiple of y vanishes. Conversely zero second coordinate gives invariance already at one turn.
-/

theorem shTurnFixed (p : Int × Int) :
    (shTurn 1 p = p ↔ p.2 = 0) ∧
    (p.2 = 0 → ∀ n, shTurn n p = p) := by
  obtain ⟨x,y⟩ := p
  constructor
  · simp [shTurn]
    omega
  · intro h n
    change y = 0 at h
    simp [shTurn,h]

/-!
## A short exact sequence without an invariant lift

The first coordinate axis is a constant subsystem and the quotient given by the second coordinate is constant too. Over Q a section of this quotient with value one lifts near any point. Yet no global section of the middle local system can lift it. We see the failure of right exactness of global sections even for locally trivial bundles of vector spaces with locally constant transition functions.

**Lemma 25.3 · Projecting the orbit.** Every integer y has a lift through the second projection. The second projection is unchanged by the shear. Still, no lift of one is fixed by a single turn.

**Proof.** Use the pair with first coordinate zero as a lift. The shear formula leaves the second coordinate unchanged. If a lift of one were fixed, the preceding exercise would force one to vanish.
-/

theorem shLiftFails :
    (∀ y : Int, ∃ p : Int × Int, p.2 = y) ∧
    (∀ n p, (shTurn n p).2 = p.2) ∧
    ¬ ∃ p : Int × Int, p.2 = 1 ∧ shTurn 1 p = p := by
  refine ⟨fun y => ⟨(0,y),rfl⟩,fun _ _ => rfl,?_⟩
  rintro ⟨p,h,k⟩
  have e := (shTurnFixed p).1.mp k
  omega

/-!

**Exercise 25.4 · The connecting obstruction.** Lift a quotient value y by choosing any first coordinate x. Measure the difference in the first coordinate after one circuit. Show it is independent of x and identify the resulting map on quotient values.

**Solution.** The lifted vector returns with first coordinate x plus y. Subtracting the chosen x gives y. Thus the obstruction is the identity on the quotient lattice in these coordinates. Reversing the generator would reverse the sign.
-/

theorem shDefect (x x' y : Int) :
    (shTurn 1 (x,y)).1 - x = y ∧
    (shTurn 1 (x',y)).1 - x' = (shTurn 1 (x,y)).1 - x := by
  simp [shTurn]
  omega

/-!
# 26. What a complex remembers

Put sections on the two slit opens in degree zero, and sections on their overlap in degree one. The difference of restrictions becomes an arrow d between the two spaces. Its kernel records global sections, while its cokernel records failures to write overlap data as a difference. This device will let us compare arbitrarily long lists of compatibility conditions.

**Figure 26 · A degree of a complex.** At the middle term the image from the left lies in the kernel on the right. Their quotient is the cohomology at that degree.

A cochain complex has objects Kⁱ indexed by integers, with arrows d raising degree by one and consecutive arrows composing to zero. Its cohomology in degree i is the kernel in degree i modulo the image from degree i minus one. This quotient makes sense in an abelian category, for example that of sheaves. A cocycle is killed by d. A coboundary is in the image of d. We regard a single object as a complex in degree zero. In the derived discussion we use cohomologically bounded complexes unless indicated otherwise.

A map of complexes commutes with the differentials. Thus it carries cycles to cycles and boundaries to boundaries, and gives maps of cohomology. A quasi-isomorphism is a map inducing isomorphisms on all cohomology objects. In forming the derived category one first identifies homotopic maps and then formally inverts quasi-isomorphisms. This permits replacing a complex by a convenient resolution. It does not license discarding its maps and retaining only a list of dimensions.

## Shifts and signs

Write shift(d,K) for K shifted by d. The object in degree i is then the old object in degree i plus d. Its differential is multiplied by the sign of d, positive for even d and negative for odd d. Consequently a single object shifted by d appears in degree minus d. For example the shifted constant sheaf shift(2,Q) has its only cohomology sheaf in degree minus two.
-/

def shShift (p : Int → Nat) (d i : Int) := p (i+d)

/-!

**Lemma 26.1 · Two shifts.** For any integer-indexed dimension profile, shifting first by d and then by e gives the profile shifted by d plus e.

**Proof.** At degree i the successive lookups go to i plus e and then to i plus e plus d. Associativity and commutativity of integer addition identify this with i plus the sum of d and e.
-/

theorem shShiftLaw (p : Int → Nat) (d e : Int) :
    shShift (shShift p d) e = shShift p (d+e) := by
  funext i
  unfold shShift
  exact congrArg p (by omega)

/-!

**Exercise 26.2 · A moving degree.** A profile has value one at degree a and zero elsewhere. Determine exactly which degree has value one after shifting by d.

**Solution.** The shifted lookup is nonzero precisely when i plus d is a. Solving for i gives a minus d. This subtraction recurs whenever a stalk formula uses a dimension shift.
-/

theorem shShiftPoint (a d i : Int) :
    shShift (fun j => if j = a then 1 else 0) d i = 1 ↔
      i = a-d := by
  simp only [shShift]
  split <;> omega

/-!
## The cone calculation

For a map f from A to B form a complex whose degree i is Bⁱ plus A in degree i plus one. Its differential sends (b,a) to (d b + f a, −d a). Applying this twice gives (d²b + d f a − f d a, d²a), which vanishes. This is the cone of f. Its subcomplex B and quotient A shifted by one give a triangle A → B → cone(f) → shift(1,A). Distinguished triangles are those isomorphic to cone triangles in the derived category. Applying cohomology yields a long exact sequence. In particular the cone has zero cohomology exactly when f is a quasi-isomorphism.

Here is a coordinate test of the off-diagonal sign. Use one-dimensional groups in three consecutive degrees and let consecutive differentials act by integer multiplication. In the first term of the cone square, k is the incoming B differential, l the outgoing one, h the A differential, and u,v the consecutive components of f.
-/

def shConeStep (k h u : Int) (p : Int × Int) :=
  (k*p.1 + u*p.2, -(h*p.2))

/-!

**Proposition 26.3 · Vanishing of the cone square.** Suppose l times k and j times h vanish, and l times u equals v times h. The two cone steps with coefficients (k,h,u) and (l,j,v) then compose to zero.

**Proof.** Distribute l over the two summands. The term with lk vanishes, and the term with lu cancels the negative term with vh. The other coordinate is jh times the second input, also zero.
-/

theorem shConeSquare (k l h j u v : Int) (p : Int × Int)
    (bk : l*k = 0) (ah : j*h = 0) (map : l*u = v*h) :
    shConeStep l j v (shConeStep k h u p) = (0,0) := by
  simp [shConeStep, Int.mul_add, Int.mul_neg,
    ← Int.mul_assoc, bk, ah, map]
  omega

/-!

**Exercise 26.4 · Trying the other sign.** Keep both differentials positive in the definition of the cone. Take k and j zero and l, h, u, v all one. Check that the original hypotheses hold and the new square on (0,1) has first entry two.

**Solution.** Both consecutive products use a zero and the commuting equation compares two copies of one. With the altered sign, the first step gives (1,1). The next first entry is their sum. This explains the negative sign even before introducing any general rule about shifted morphisms.
-/

theorem shConeWrongSign :
    let step := fun (k h u : Int) (p : Int × Int) =>
      (k*p.1 + u*p.2,h*p.2)
    (1: Int)*0 = 0 ∧ (0: Int)*1 = 0 ∧ (1: Int)*1 = 1*1 ∧
    step 1 0 1 (step 0 1 1 (0,1)) = (2,0) := by
  decide

/-!
# 27. Deriving global sections

A sheaf map can be surjective on every stalk and fail to be surjective on global sections. Chapter 25 exhibited exactly that failure. To put the missing obstruction into a functor, replace the sheaf by a resolution on which taking sections captures higher cohomology.

## Why a resolution enters

The global sections functor Γ is left exact. Kernels are computed section by section, and the condition of mapping to zero is preserved by gluing. Choose an injective resolution beginning with F embedded in I⁰. Exactness in positive degrees and the kernel at degree zero give a quasi-isomorphism from F to the complex I. Apply Γ term by term to I. The resulting complex represents the right derived global sections RΓ(F). Its cohomology groups are the sheaf cohomology of F. For a bounded complex the cohomology of RΓ is often called hypercohomology.

This construction uses the theorem that the category of all sheaves of vector spaces has enough injectives. One can see an embedding explicitly. For each point x map to the skyscraper with value Fₓ there, by taking germs. Together they embed F into their product by the stalk test. A map to a skyscraper with value V is a linear map on the source stalk to V. Since taking stalks is exact and vector spaces are injective, each such skyscraper is injective. Coordinatewise extension proves the product is injective. Iterating on cokernels gives the desired resolution. These injectives need not be constructible.

Comparison maps extending the identity between injective resolutions exist by lifting out of each image subobject into the next injective target. Two lifts are homotopic by the same extension applied to their difference. This gives independence up to canonical isomorphism in the derived category. A short exact sequence gives a long exact cohomology sequence. In degree one the connecting map records the obstruction to lifting a global section of the quotient.

## Computing the punctured plane again

The two slit opens and every component of their overlap are contractible. A local system is constant there and acyclic for sections, by the comparison of sheaf and ordinary cohomology on these spaces. The acyclic cover theorem therefore computes derived global sections by the two-term complex of the cover. For a monodromy operator M its differential, with suitable order of frames, is

(u,v) ↦ (v − u,v − Mu).

Subtracting the first output from the second leaves u − Mu. Change input coordinates to u and v − u. The latter variable maps by the identity to the first output. This direct summand has zero cohomology. We have reduced to a single copy of E in each degree with map 1 − M.

The following calculations use an integer scalar m for M. The elimination works for any m, including values that are not invertible over the integers. For a lattice local system in rank one use only the two units.
-/

def shCoverMap (m : Int) (p : Int × Int) :=
  (p.2-p.1,p.2-m*p.1)

/-!

**Lemma 27.1 · Eliminating the contractible pair.** Take input (x,x+y), then subtract the first output from the second. The new output is (y,(1−m)x).

**Proof.** The first difference gives y. In the second subtract y to get x minus mx, which is the displayed product. Both changes of coordinates are invertible by addition or subtraction.
-/

theorem shEliminate (m x y : Int) :
    let p := shCoverMap m (x,x+y)
    (p.1,p.2-p.1) = (y,(1-m)*x) := by
  simp only [shCoverMap, Int.sub_mul, Int.one_mul, Prod.mk.injEq]
  omega

/-!

**Exercise 27.2 · Lifting an overlap pair.** Given two integers a and b, find a criterion for (a,b) to lie in the image of the cover map.

**Solution.** The previous elimination requires b minus a to be a multiple of one minus m. Conversely if x witnesses this condition, use x on the first open and x plus a on the second. Both restrictions then give the specified differences.
-/

theorem shImage (m a b : Int) :
    (∃ p, shCoverMap m p = (a,b)) ↔
    ∃ x, b-a = (1-m)*x := by
  constructor
  · rintro ⟨⟨x,y⟩,p⟩
    simp only [shCoverMap, Prod.mk.injEq] at p
    refine ⟨x,?_⟩
    rw [Int.sub_mul, Int.one_mul]
    omega
  · rintro ⟨x,h⟩
    rw [Int.sub_mul, Int.one_mul] at h
    refine ⟨(x,x+a),?_⟩
    simp only [shCoverMap, Prod.mk.injEq]
    omega

/-!

**Proposition 27.3 · A torsion obstruction.** For sign monodromy on the integer lattice the pair (0,1) is outside the image but twice that pair is in the image.

**Proof.** The difference of the entries must be divisible by two. One fails this condition, while for two the witness in the criterion is one. Passing to rational coefficients kills this obstruction.
-/

theorem shSignTorsion :
    (¬ ∃ p, shCoverMap (-1) p = (0,1)) ∧
    (∃ p, shCoverMap (-1) p = (0,2)) := by
  rw [shImage, shImage]
  exact ⟨by omega,1,rfl⟩

/-!
## Euler characteristic without a choice of basis

For finite dimensional E and arbitrary monodromy, the kernel and cokernel of 1 − M have equal dimension. The identity summand eliminated above contributes nothing to the alternating sum. Thus the Euler characteristic of this local system on the punctured plane is zero even though its two cohomology dimensions can depend strongly on M.

**Exercise 27.4 · Cancellation by ranks.** For a two-term complex with term dimensions a and b and differential of rank r, let k and c be the kernel and cokernel dimensions. Assuming the two rank formulas, show that the alternating difference k minus c agrees with a minus b as an integer.

**Solution.** Substitute a = k + r and b = c + r. The common rank cancels in the integer difference. Using natural number subtraction could lose a negative Euler characteristic.
-/

theorem shEulerTwo (a b r k c : Nat) (h : a = k+r)
    (l : b = c+r) : (k : Int) - c = (a : Int) - b := by
  omega

/-!
# 28. A stalk and a costalk at the same point

A constructible complex K on a complex variety has bounded cohomology sheaves that are locally constant of finite rank along the pieces of some finite algebraic stratification. We choose smooth locally closed strata with the boundary of a stratum a union of lower-dimensional strata, refining to a Whitney stratification when local topological triviality is needed. Morphisms live in the bounded derived category with constructible cohomology. The word constructible describes cohomology sheaves. One need not impose that condition on the terms of an injective resolution.

Take an open inclusion j of U into Y with complementary closed inclusion i of Z. For the inverse image write j star and i star with the star upstairs, or simply restriction in words. Write j shriek for extension by zero, whose stalks off U vanish. The ordinary direct image along j has sections on V given by sections over V intersected with U. Its stalk outside U need not vanish. We use Rj star for its derived direct image. For the closed inclusion direct image just places a sheaf on Z inside Y, with zero stalks elsewhere.

## Two localization triangles

For an ordinary sheaf F there is a short exact sequence from extension by zero of its open restriction to F to direct image of its closed restriction. Verify it on stalks. On the open set the first map is the identity and the last term vanishes. At each point of Z the first term vanishes and the second map is the identity. For a complex the resulting distinguished triangle reads

j shriek of K restricted to U → K → i direct image of K restricted to Z → shift by one of the first term.

There is a second triangle. Resolve K by injectives, take sections supported on Z, then include into all sections, and finally restrict to the open complement. Injectives are flabby, so on this resolution restriction is surjective. We get

i direct image of i shriek K → K → Rj star of K restricted to U → shift by one of the first term.

Here i shriek denotes the exceptional inverse image, the complex of derived sections with support on Z viewed on Z. For a single point x the first term records the costalk of K at x. The stalk instead comes from ordinary inverse image. The two triangles exchange their roles under duality.

## A disk and its puncture

On a small complex disk D about zero, the stalk of Q at zero has dimension one in degree zero. The costalk is the relative cohomology of the pair consisting of D and its puncture. The restriction from the disk to the puncture is an isomorphism on degree zero. The puncture has one further generator in degree one. Its connecting image gives the sole relative group in degree two. More generally a real ball of positive dimension r punctured at its center retracts onto a sphere of dimension r minus one. Relative cohomology is reduced cohomology of that sphere shifted up by one degree, hence is one-dimensional in degree r. Reduced cohomology also gives the right answer for the two components in dimension one.
-/

def shConcentrated (a i : Int) : Nat := if i = a then 1 else 0

def shBallStalk (d : Int) := shShift (shConcentrated 0) d

def shBallCostalk (n d : Int) :=
  shShift (shConcentrated (2*n)) d

/-!

**Lemma 28.1 · The two profiles.** In a smooth complex ball of dimension n, encode the ordinary and supported cohomology just computed by their rank profiles. After shifting by d their nonzero degrees are minus d and twice n minus d respectively.

**Proof.** The first profile starts in degree zero and the second in degree twice the complex dimension. Apply the single-degree shift calculation of Chapter 26 twice.
-/

theorem shDegrees (n d i : Int) :
    (shBallStalk d i = 1 ↔ i = -d) ∧
    (shBallCostalk n d i = 1 ↔ i = 2*n-d) := by
  constructor
  · rw [← Int.zero_sub d]
    exact shShiftPoint 0 d i
  · exact shShiftPoint (2*n) d i

/-!

**Exercise 28.2 · Centering the two profiles.** Find the unique shift making those two degrees negatives of one another.

**Solution.** Their sum is twice n minus twice d. It vanishes precisely for d equal to n. This explains the complex dimension shift used below.
-/

theorem shCenterDegrees (n d : Int) :
    -d + (2*n-d) = 0 ↔ d = n := by
  omega

/-!

**Proposition 28.3 · Pointwise reflection.** Shift by the complex dimension n. The costalk dimension at degree i equals the stalk dimension at degree minus i.

**Proof.** The costalk test is i plus n equal to twice n. The reflected stalk test is minus i plus n equal to zero. Both conditions say i equals n. The two indicators agree in both cases.
-/

theorem shBallReflection (n i : Int) :
    shBallCostalk n n i = shBallStalk n (-i) := by
  simp only [shBallCostalk, shBallStalk, shShift, shConcentrated]
  split <;> split <;> omega

/-!

**Exercise 28.4 · Distinguishing two extensions.** On a punctured disk start with Q. Over the missing point compare the zero stalk of extension by zero with the stalk of Rj star. Encode the punctured disk groups by the sum of the degree-zero and degree-one indicators. Show that this sum differs from zero but its alternating sum vanishes.

**Solution.** The disk with center removed retracts onto a circle, so the derived direct image at the center has one generator in each of degrees zero and one. Degree zero alone detects the difference from the zero stalk. The two terms cancel in the alternating sum.
-/

theorem shPunctureTest :
    let p := fun i => shConcentrated 0 i + shConcentrated 1 i
    p 0 ≠ 0 ∧ (p 0 : Int) - p 1 = 0 := by
  decide

/-!
# 29. Correspondences in six operations

Take a map f from Y to Z. At the level of ordinary functions we can pull a function back by precomposition, or sum it over a finite fiber to go forward. For sheaves we need to specify how supports behave and whether we are computing a left or a right adjoint.

**Figure 29 · A correspondence.** One can pull an object to the middle space and then push it to the other side. The support requirement on the second operation matters.

## A dictionary for the arrows

We use the constructible six-operation formalism for separated complex algebraic varieties. The inputs are bounded constructible complexes with field coefficients. The statements of preservation of constructibility, base change, projection formula and existence of the exceptional adjunction below are theorems of this formalism, used here as inputs.

The inverse image f star upstairs, denoted pull(f), is exact on sheaves of vector spaces. Its right adjoint is the derived direct image, denoted push(f). Direct image with proper support, denoted push!(f), has right adjoint pull!(f), the exceptional inverse image. Direct image with proper support means that locally on the base one takes sections whose closed support maps properly to the base, then derives this functor. For a map to a point we get compactly supported cohomology. For a proper map, push! and push agree. For an open immersion pull! and pull agree.

The other two operations are derived tensor product and derived internal Hom. On sheaves of vector spaces tensor product is exact in each variable, as can be seen on stalks. The adjunction with internal Hom identifies maps from A tensored with B to C with maps from A to the internal Hom from B to C. All these identifications are natural in the entries.

The projection formula identifies push!(f) applied to K tensored with pull(f)L with push!(f)K tensored with L. For a cartesian square the pullback of push! is the proper-support pushforward of the pullback. Apply this to the inclusion of a point z. The stalk of push!(f)K at z is compactly supported cohomology of the fiber with coefficients in K. For proper f this computes the stalk of push(f) as well. Dropping properness for ordinary push would give the wrong answer for the punctured disk of Chapter 28, whose fiber at the missing point is empty.

## Composing two correspondences

Let Y, Z and W be spaces and let K on Y × Z and L on Z × W be kernels. Pull both to the triple product, tensor, and push with proper support along the projection to Y × W. At (y,w) the resulting complex computes compactly supported cohomology over the intermediate z. For three kernels either bracketing gives the push with proper support from the fourfold product of the three pulled back factors tensored together. Indeed pull the inner projection through the next projection by base change, move the extra tensor factor inside with the projection formula, and compose the two pushes. The same fourfold expression results in either order.

One can see the underlying base change on sets before invoking any cohomology. For f from A to C and g from B to C, a point of the pullback consists of a pair with equal images. Its fiber over b is the fiber of f over g(b).
-/

def ShOver {A C : Type} (f : A → C) (c : C) :=
  {a : A // f a = c}

def ShSquareOver {A B C : Type} (f : A → C)
    (g : B → C) (b : B) :=
  {p : A × B // f p.1 = g p.2 ∧ p.2 = b}

def shForgetBase {A B C : Type} {f : A → C} {g : B → C}
    {b : B} (p : ShSquareOver f g b) : ShOver f (g b) :=
  ⟨p.val.1,p.property.1.trans (congrArg g p.property.2)⟩

def shAddBase {A B C : Type} (f : A → C) (g : B → C)
    (b : B) (p : ShOver f (g b)) : ShSquareOver f g b :=
  ⟨(p.val,b),p.property,rfl⟩

/-!

**Theorem 29.1 · The fiber identification.** Forgetting the fixed base coordinate and reinserting it are inverse maps between these two fibers.

**Proof.** Inserting and forgetting returns the original first coordinate. In the other order the first coordinate stays the same and the new second coordinate equals the old one by the defining condition. Proofs of the conditions contribute no additional data.
-/

theorem shBaseChange {A B C : Type} (f : A → C) (g : B → C)
    (b : B) :
    (∀ p, shForgetBase (shAddBase f g b p) = p) ∧
    (∀ p, shAddBase f g b (shForgetBase p) = p) := by
  constructor
  · intro p
    rfl
  · intro p
    exact Subtype.ext (Prod.ext rfl p.property.2.symm)

/-!

**Exercise 29.2 · A pulled back weight.** On a fiber of f over c, prove that a weight w pulled back from C takes the constant value w(c).

**Solution.** Apply w to the defining equality for a point of the fiber. This is the identity allowing a base weight to leave a fiber sum.
-/

theorem shFiberWeight {A C V : Type} (f : A → C) (c : C)
    (w : C → V) (x : ShOver f c) : w (f x.val) = w c := by
  exact congrArg w x.property

/-!
To test the algebra of the formulas use a finite list of points with repetitions allowed. A repeated point contributes once per occurrence. The two successive sums in the next exercise describe independent intermediate indices.
-/

def shSum {A : Type} (xs : List A) (w : A → Int) :=
  (xs.map w).sum

/-!

**Proposition 29.3 · A finite projection formula.** Multiplying each weight on a list by the same integer c multiplies the sum by c.

**Proof.** For the empty list both expressions vanish. Separate the first summand, apply the assertion to the tail and combine by distributivity.
-/

theorem shProjection {A : Type} (xs : List A) (w : A → Int)
    (c : Int) :
    shSum xs (fun x => w x * c) = shSum xs w * c := by
  unfold shSum
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_mul]

/-!

**Exercise 29.4 · Interchanging two finite fibers.** Take integer weights on two Boolean indices. Prove equality of the two orders of summation without any symmetry assumption on the weights.

**Solution.** Expand both list sums. Each contains the four weights once. The two middle terms occur in opposite orders, so commutativity and associativity suffice.
-/

theorem shSumSwap (w : Bool → Bool → Int) :
    let xs := [false,true]
    shSum xs (fun x => shSum xs (w x)) =
      shSum xs (fun y => shSum xs (fun x => w x y)) := by
  simp only [shSum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

/-!
# 30. Duality exchanges the two tests

At a point, dualizing a complex of finite dimensional vector spaces reverses its degrees and dualizes its maps with a differential sign. Extending this definition by dualizing stalks independently would miss the topology of the ambient space. We have already seen this topology in the difference between stalk and costalk.

## The dualizing complex

For a space Y write a for its map to a point. The dualizing complex ω on Y is pull!(a)Q. The Verdier dual D K is the derived internal Hom from K to ω. On a smooth complex manifold of dimension n the dualizing complex is the orientation sheaf shifted by 2n. The complex charts give a preferred real orientation, so the orientation sheaf is constant. For a finite rank local system L the dual is therefore its dual local system shifted by 2n. The formula applies on the smooth locus of a singular variety, but using it on the whole variety without checking local topology may give the wrong answer.

Use the constructible Verdier duality theorem. The evaluation K → D D K is an isomorphism. Duality exchanges push! with push and pull! with pull. In particular, for an inclusion of a point x the stalk of D K is the dual complex of the costalk of K, and vice versa. On a map to a point the duality statement identifies the dual of compactly supported cohomology in degree i with ordinary cohomology of D K in degree minus i.

For a smooth connected complex n-fold this yields duality between compactly supported cohomology in degree i and ordinary cohomology in degree 2n minus i with dual local coefficients. For instance the complex affine line has one ordinary generator in degree zero and one compactly supported generator in degree two. A projection to a point in a correspondence must remember which theory was used.

## A useful numerical model

A point profile has two rank functions, one measuring ordinary restriction and the other exceptional restriction. Reflecting the degrees and interchanging the functions is the rank operation predicted by Verdier duality.
-/

structure ShData where
  stalk : Int → Nat
  costalk : Int → Nat

def shDual (p : ShData) : ShData :=
  ⟨fun i => p.costalk (-i),fun i => p.stalk (-i)⟩

def shMove (p : ShData) (d : Int) : ShData :=
  ⟨shShift p.stalk d,shShift p.costalk d⟩

/-!

**Lemma 30.1 · Numerical biduality.** Dualizing a profile twice recovers it.

**Proof.** Each function returns to its original slot. Its argument is negated twice and thus is unchanged. Use extensionality on each of the two functions.
-/

theorem shTwice (p : ShData) : shDual (shDual p) = p := by
  cases p
  simp [shDual]

/-!

**Exercise 30.2 · Sliding a shift through duality.** Show that the dual of a shifted profile is the oppositely shifted dual profile.

**Solution.** In degree i on the first side we read the original opposite slot at minus i plus d. On the other side the lookup is the negative of i minus d. These are equal integers. The same argument works for both slots.
-/

theorem shDualShift (p : ShData) (d : Int) :
    shDual (shMove p d) = shMove (shDual p) (-d) := by
  simp only [shDual, shMove, shShift, ShData.mk.injEq]
  constructor <;> funext i
  · exact congrArg p.costalk (by omega)
  · exact congrArg p.stalk (by omega)

/-!

**Proposition 30.3 · A smooth normalized profile.** For a smooth complex ball of dimension n with the constant sheaf shifted by n, the point profile is self-dual.

**Proof.** By Chapter 28 the costalk at minus i has the rank of the stalk at i. The same equality with i negated identifies the other slot. These equalities determine the two functions.
-/

theorem shSmoothDual (n : Int) :
    let p : ShData := ⟨shBallStalk n,shBallCostalk n n⟩
    shDual p = p := by
  simp only [shDual, ShData.mk.injEq]
  constructor
  · funext i
    simpa only [Int.neg_neg] using shBallReflection n (-i)
  · funext i
    exact (shBallReflection n i).symm

/-!
## The limit of numerical duality

Two rank-one local systems on the punctured plane have identical point profiles throughout that smooth space. Take the two monodromies 1 and −1. A linear isomorphism between fibers would have to intertwine those two scalars, hence would have to vanish. In particular equality of all point profiles alone cannot prove that two complexes are isomorphic. A similar issue arises for an isomorphism to a dual. Existence of a nondegenerate invariant form requires information about the transport.

**Exercise 30.4 · A pairing on the local system.** Let a generator of the fundamental group act by a scalar m on a rational line. A nonzero invariant bilinear form forces m squared to equal one. Verify the corresponding criterion for an integer scalar and a nonzero integer pairing coefficient c.

**Solution.** Invariance reads c times m squared equal to c. Cancel c. The factorization of m squared minus one as the product of m minus one and m plus one then gives the two signs. Conversely either sign leaves the coefficient unchanged.
-/

theorem shScalarPair (m c : Int) (h : c ≠ 0) :
    c*(m*m) = c ↔ m = 1 ∨ m = -1 := by
  constructor
  · intro e
    have q : m*m = 1 := by
      apply Int.eq_of_mul_eq_mul_left h
      simpa using e
    have k : (m-1)*(m+1) = 0 := by
      rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one, q]
      omega
    rcases Int.mul_eq_zero.mp k with l | l <;> omega
  · rintro (rfl | rfl) <;> simp

/-!
# 31. From a sheaf to a function

For a bounded constructible complex K define its Euler function at x by the alternating sum of dimensions of the stalk cohomology groups. On any stratum adapted to K these dimensions are constant. On a distinguished triangle, take the long exact sequence of stalk cohomology. Alternating dimensions along this finite exact sequence sum to zero, because each intermediate image enters twice with opposite signs. The middle Euler function is therefore the sum of the two outer ones.

This construction replaces direct sum by addition and derived tensor product by multiplication. For the latter statement take the stalk and use the Künneth formula over a field. In total degree n a term from degrees i and j with i plus j equal to n has sign the product of the two original signs. One degree shift changes the sign. In particular a pair of copies of the same object in adjacent degrees disappears from the Euler function.

## Integrating over the middle space

For a constructible function constant with value c on each piece of a finite partition, its Euler integral is the sum over pieces of c times their compactly supported Euler characteristics. Refinement gives the same answer by additivity for an open and its closed complement. Compactly supported Euler characteristic of each complex affine space equals one, since its unique compactly supported generator is in even degree.

The stalk of push!(f)K computes compactly supported cohomology on the fiber. Its Euler characteristic is the Euler integral of the stalk function there. To justify this equality, cut the fiber into strata. Localization reduces to one local system and its shifts by additivity and cohomological truncation. On a locally closed stratum use a finite triangulation compatible with the algebraic pieces, allowing open simplices. On each open simplex the local system is constant. An open real d-simplex contributes rank times the sign of d, by compactly supported cohomology of Euclidean space. Summing proves the assertion. Thus convolution of kernels goes to convolution by Euler integration.

## What became of q?

The family of projective lines in the flag example has q plus one points over a finite field. Its complex Euler characteristic is two. The graded cohomology retains a generator in degree zero and another in degree two. Assigning q to degree two recovers 1 plus q in this example. Such an assignment to raw dimensions is not additive in triangles, as the cancellation of adjacent degrees warns us.

A different realization over a finite field uses constructible complexes of ℓ-adic sheaves with a Frobenius structure, with ℓ distinct from the field characteristic. Here ℓ denotes a prime. At a rational point use the alternating trace of geometric Frobenius on the stalk. The Grothendieck–Lefschetz trace formula sends push with proper support to summation over rational points. This is an additional arithmetic theorem. It does not follow by changing the symbol for Euler characteristic. For the projective line the degree-two generator has eigenvalue q. For the affine line only that compactly supported generator remains.
-/

def shEuler (p : Int × Int) := p.1-p.2

def shTensorParity (p q : Int × Int) :=
  (p.1*q.1 + p.2*q.2,p.1*q.2 + p.2*q.1)

/-!

**Proposition 31.1 · Folding degrees by parity.** If a pair stores the even and odd totals, form a product pair by collecting equal parities in the first entry and opposite parities in the second. The Euler number of the product is the product of Euler numbers.

**Proof.** Distribute the product of the two differences. The equal-parity terms have positive signs and the mixed terms occur with negative signs. Reorder the resulting four terms.
-/

theorem shEulerProduct (p q : Int × Int) :
    shEuler (shTensorParity p q) = shEuler p * shEuler q := by
  simp only [shEuler, shTensorParity, Int.sub_mul, Int.mul_sub]
  omega

/-!

**Exercise 31.2 · An invisible change.** Show that adding r in each parity leaves the Euler number fixed and that this operation accounts for every pair of integer profiles with equal Euler number.

**Solution.** The two additions cancel under subtraction. Conversely, equality of differences makes the change in the odd entry equal to that in the even one. Use the latter as r.
-/

theorem shEulerLoss (p q : Int × Int) :
    shEuler p = shEuler q ↔
    ∃ r, q.1 = p.1+r ∧ q.2 = p.2+r := by
  unfold shEuler
  constructor
  · intro h
    exact ⟨q.1-p.1,by omega,by omega⟩
  · rintro ⟨r,u,v⟩
    omega

/-!
## The rank-one correspondence revisited

For two flags in a plane, let the off-diagonal function be T. Squaring T sums over lines different from both endpoints. With equal endpoints we remove one point from a projective line. With distinct endpoints we remove two. Counting points gives q and q minus one. Euler integration on the complex line gives one and zero, since the punctured affine line has compactly supported Euler characteristic zero. Thus the reflection becomes an involution in the Euler model.

**Lemma 31.3 · Removing the forbidden lines.** Encode the total as q plus one. The two remainders are q and q minus one, and at q equal to one the pair is the coefficient vector of the identity.

**Proof.** Subtract one or two from the total according to equality of the endpoints. Substituting one leaves the vector (1,0) in diagonal and off-diagonal order.
-/

theorem shRankOne (q : Int) :
    let cut := fun z : Int => (z+1-1,z+1-2)
    cut q = (q,q-1) ∧ cut 1 = (1,0) := by
  dsimp
  constructor
  · apply Prod.ext <;> dsimp <;> omega
  · rfl

/-!

**Exercise 31.4 · A lost parameter.** Compare the polynomials 1 plus q and 2. Determine all integer specializations at which they agree, and explain the consequence for Euler functions.

**Solution.** Subtract one to obtain q equal to one. Both profiles have Euler number two when the displayed exponents represent half of even cohomological degrees. Only the first records a generator in degree two. A numerical Euler calculation cannot decide which graded answer is present.
-/

theorem shSpecialize (q : Int) : 1+q = 2 ↔ q = 1 := by
  omega

/-!
# 32. Support and the perverse heart

A smooth complex d-fold places its constant sheaf in degree minus d to achieve self-duality. If a variety has strata of different dimensions, a single global shift need not produce the desired boundary behavior. The middle perverse conditions specify how much cohomology may survive at each stratum.

## Two inequalities

Fix a constructible complex K and an adapted stratification, refined for exceptional restrictions as well. Let S be a stratum of complex dimension s and x a point of S. Require the following two vanishings.

**Support.** At x the stalk cohomology vanishes in degrees i greater than minus s.

**Cosupport.** At x the costalk cohomology vanishes in degrees i less than s.

The resulting objects are middle perverse sheaves. Equivalently every cohomology sheaf in degree i has support dimension at most minus i, and the same is true of the Verdier dual. Indeed the largest dimension on which a given stalk degree persists is exactly what the first test bounds. Pointwise duality converts the second test into the first for the dual complex.

There is a common source of sign mistakes. If we take exceptional inverse image to the stratum S, rather than all the way to a point, the second vanishing bound on S is minus s. Going from S to a point by exceptional inverse image adds 2s to every local degree by the ball calculation, so the point bound becomes positive s. Ordinary restriction from S to a point has no such correction.

We use the theorem that these two halves give a t-structure on the bounded constructible derived category. In particular their intersection, the perverse heart, is abelian. Its short exact sequences yield distinguished triangles. Write pH⁰ for zeroth cohomology in this t-structure. It takes a complex to an object of the perverse heart. Ordinary degree-zero cohomology would already lose a nonzero shifted local system on a positive-dimensional smooth variety.
-/

def ShUpper (s : Int) (p : ShData) :=
  ∀ i, p.stalk i ≠ 0 → i ≤ -s

def ShLower (s : Int) (p : ShData) :=
  ∀ i, p.costalk i ≠ 0 → s ≤ i

def ShPerverse (s : Int) (p : ShData) :=
  ShUpper s p ∧ ShLower s p

/-!

**Lemma 32.1 · Reflecting one inequality.** The support test on the dual profile is equivalent to the cosupport test on the given profile.

**Proof.** A nonzero costalk in degree i becomes a nonzero dual stalk in degree minus i. Comparing minus i with minus s reverses the inequality. For the converse reflect the argument again.
-/

theorem shReflectBound (s : Int) (p : ShData) :
    ShUpper s (shDual p) ↔ ShLower s p := by
  constructor
  · intro h i e
    have k := h (-i) (by simpa [shDual] using e)
    omega
  · intro h i e
    have k := h (-i) e
    omega

/-!

**Proposition 32.2 · Self-duality of the conditions.** Both bounds hold for a profile exactly when they hold for its dual.

**Proof.** The preceding equivalence exchanges one pair of tests. Apply it to the dual and remove the double dual to exchange the remaining pair. Reorder the conjunction.
-/

theorem shPerverseDual (s : Int) (p : ShData) :
    ShPerverse s (shDual p) ↔ ShPerverse s p := by
  unfold ShPerverse
  have k := shReflectBound s (shDual p)
  rw [shTwice] at k
  rw [shReflectBound, ← k, and_comm]

/-!
## A smooth support and its boundary

If a local system of positive rank on a smooth d-fold is shifted by e, then its point stalk occurs in degree minus e and its costalk in degree 2d minus e. The support bound on the open stratum forces e at least d, while cosupport forces e at most d. On a smaller stratum of the same smooth variety the two bounds become strict for the normalized shift. This strict inequality will distinguish an intermediate extension from a sum with extra terms on the boundary.

**Exercise 32.3 · Finding the shift from vanishing.** In the single-rank smooth profile, prove directly that the perverse tests in dimension d force the shift e to be d.

**Solution.** Test the support inequality on the unique nonzero stalk degree and the cosupport inequality on the unique nonzero costalk degree. The indicated pair of inequalities leaves only one value of e.
-/

theorem shForceShift (d e : Int)
    (h : ShPerverse d ⟨shBallStalk e,shBallCostalk d e⟩) :
    e = d := by
  have u := h.1 (-e) (by
    change shBallStalk e (-e) ≠ 0
    rw [((shDegrees d e (-e)).1).mpr rfl]
    decide)
  have l := h.2 (2*d-e) (by
    change shBallCostalk d e (2*d-e) ≠ 0
    rw [((shDegrees d e (2*d-e)).2).mpr rfl]
    decide)
  omega

/-!

**Exercise 32.4 · Restriction to a smaller stratum.** A smooth stratum of dimension s lies inside a smooth d-fold, with s at most d. Test the two degrees of the normalized constant sheaf against s. When are both inequalities strict?

**Solution.** The tested degrees are minus d and d. Comparing the first to minus s and the second to s gives the same inequality twice. Strictness means precisely that the dimension has dropped.
-/

theorem shSmoothBounds (s d : Int) (h : s ≤ d) :
    (-d ≤ -s ∧ s ≤ 2*d-d) ∧
    ((-d < -s ∧ s < 2*d-d) ↔ s < d) := by
  omega

/-!
# 33. Extending through a boundary

Fix a dense smooth open U in a pure d-dimensional variety Y, with inclusion j, and a local system L on U. We seek a perverse extension of P = shift(d,L) to Y that introduces neither a subobject nor a quotient supported entirely on the complement. Merely asking for an extension gives too many choices. Any perverse sheaf supported on the boundary could be added as a direct summand.

## A construction by an image

In the perverse heart take the image of the canonical map

pH⁰ of push!(j)P → pH⁰ of push(j)P.

Denote this image by j intermediate P, or by IC(Y,L) with the open understood. This is the perverse normalization of the intersection complex. For a locally closed support take the same construction in its closure and extend by the closed inclusion.

Here is the argument for the defining property. Restriction to the open is t-exact by the point tests. The two objects in the display are respectively the left and right adjoints to restriction on the perverse hearts. Indeed derived push! is right t-exact as a left adjoint of a t-exact functor, and derived push is left t-exact as a right adjoint. The orthogonality of t-truncations allows zeroth perverse cohomology when mapping from the former or to the latter with the other entry in the heart. Both restrict to P, and the displayed map restricts to the identity.

The left object therefore has no nonzero map to a boundary object by adjunction. Its image admits no nonzero boundary quotient. Dually the right object receives no nonzero map from a boundary object, so the image admits no nonzero boundary subobject. For another extension E the corresponding maps from the left object to E and from E to the right restrict to identities. The cokernel of the first and kernel of the second are supported on the boundary. Under the two requirements they vanish. Thus E is identified with the image by an isomorphism respecting the original identification on U.

A set model isolates the factorization step. Declare a map onto when every target has a preimage. A second map embeds its source if equal outputs imply equal inputs.
-/

def ShOnto {A B : Type} (f : A → B) := ∀ b, ∃ a, f a = b

def ShEmb {B C : Type} (g : B → C) :=
  ∀ b b', g b = g b' → b = b'

/-!

**Lemma 33.1 · The image of the composite.** If f is onto and g can be composed after it, a point is in the image of the composite exactly when it is in the image of g.

**Proof.** In one direction use the image of a witness under f. In the other direction choose an f-preimage of a witness for g and substitute.
-/

theorem shImageFactor {A B C : Type} (f : A → B) (g : B → C)
    (h : ShOnto f) (c : C) :
    (∃ a, g (f a) = c) ↔ ∃ b, g b = c := by
  constructor
  · rintro ⟨a,e⟩
    exact ⟨f a,e⟩
  · rintro ⟨b,e⟩
    obtain ⟨a,rfl⟩ := h b
    exact ⟨a,e⟩

/-!

**Exercise 33.2 · Uniqueness of the comparison.** If g embeds B in C and two maps to B agree after composition with g, prove that they agree. How does this enter an image argument?

**Solution.** Evaluate the composite equality on an arbitrary input. Cancel g by injectivity. In an abelian category the corresponding cancellation is the defining property of a monomorphism into the right object.
-/

theorem shImageUnique {A B C : Type} (g : B → C) (h : ShEmb g)
    (f k : A → B) (e : g ∘ f = g ∘ k) : f = k := by
  funext a
  exact h _ _ (congrFun e a)

/-!
## Strict bounds on the boundary

We also use the standard intermediate extension criterion. In addition to being perverse and having the specified open restriction, require the stalk degrees at a boundary stratum of dimension s to be strictly below minus s and the costalk degrees strictly above s. These are exactly the no-quotient and no-subobject conditions. Indeed restriction to the closed complement lies in the nonpositive perverse half, and exceptional restriction lies in the nonnegative half. A boundary quotient or subobject is detected by the respective zeroth perverse cohomology by closed adjunction. Its vanishing moves the bound one step. The pointwise form follows from Chapter 32.

For the punctured disk and the trivial system the constant sheaf on the whole disk shifted by one satisfies these strict tests at the center. The stalk degree is minus one, the costalk degree one. In contrast the derived direct image of the shifted open system has stalk degrees minus one and zero, by Chapter 28. The extra zero obstructs intermediate extension.
-/

def ShStrict (s : Int) (p : ShData) :=
  (∀ i, p.stalk i ≠ 0 → i < -s) ∧
  (∀ i, p.costalk i ≠ 0 → s < i)

/-!

**Proposition 33.3 · The strict test is dual.** Strict bounds for a point profile imply the strict bounds for its dual.

**Proof.** Reflect a nonzero dual stalk back to an original costalk. Its degree is strictly greater than s. Negating gives strict inequality below minus s. The other half uses the original stalk bound in the same way.
-/

theorem shStrictDual (s : Int) (p : ShData) (h : ShStrict s p) :
    ShStrict s (shDual p) := by
  constructor
  · intro i e
    have k := h.2 (-i) e
    omega
  · intro i e
    have k := h.1 (-i) e
    omega

/-!

**Exercise 33.4 · The extra zero.** On a zero-dimensional boundary show that adding one stalk generator in degree zero to any profile prevents strictness, regardless of its costalk.

**Solution.** The new count in degree zero is a natural number plus one. It cannot be zero. Strictness would force zero to be less than zero.
-/

theorem shExtraZero (p : ShData) :
    ¬ ShStrict 0 ⟨fun i => p.stalk i + shConcentrated 0 i,
      p.costalk⟩ := by
  intro h
  have k := h.1 0 (by simp [shConcentrated])
  omega

/-!
# 34. How small must a resolution be?

Let f from M to Y be proper and surjective, with M smooth of pure complex dimension n. Suppose Y is irreducible of dimension n and f is finite étale over a dense smooth open. Choose a stratification adapted to the map, so over each stratum the family is topologically locally trivial. On a stratum S of dimension s let r be the dimension of the fiber.

**Figure 34 · The semismall inequality.** The stratum codimension is compared with twice the fiber dimension. A strict gap on every boundary stratum gives the small map inequality.

We call the map semismall if twice r is at most n minus s on every stratum. It is small if this inequality is strict on every stratum outside the dense open. Equivalently in this setting look at the loci where fiber dimension is at least k for positive k. Their codimensions must be at least twice k for semismallness, strictly greater for smallness. Strata of positive codimension with zero-dimensional fibers automatically satisfy the strict inequality.

## Where the factor two comes from

Consider the proper direct image K of the constant sheaf on M shifted by n. At y in S its degree i stalk is the cohomology of the fiber in degree i plus n. A complex algebraic variety of dimension r has no cohomology above real dimension 2r, by triangulation. Thus every nonzero stalk degree is at most 2r minus n. Semismallness gives the support test of Chapter 32. Verdier duality supplies the other half since the input on M is self-dual and f is proper. Hence K is perverse.

If f is small, both tests are strict on the boundary. On the open, K is the local system of functions on the finite fibers shifted by n. By Chapter 33 the whole complex is its intermediate extension. In particular if f is a small resolution that is an isomorphism over the open, K is IC(Y,Q). This argument identifies the answer without using the general decomposition theorem.

At equality a top-dimensional fiber class may survive in precisely the forbidden degree for strictness. A nonempty proper fiber of dimension r has nonzero top rational cohomology, dual to the span of the fundamental cycles of its r-dimensional irreducible components. Hence equality on a boundary stratum really can force extra summands. Monodromy can permute these components.
-/

def shSlack (n s r : Int) := n-s-2*r

/-!

**Proposition 34.1 · The support budget.** If a fiber cohomology degree j is at most twice r and the numerical slack is nonnegative, the shifted degree passes the support bound. It passes strictly if the slack is positive.

**Proof.** Subtract n from the bound on j. The result is at most minus s minus the slack. A positive slack improves the inequality by at least one.
-/

theorem shBudget (n s r j : Int) (u : j ≤ 2*r)
    (h : 0 ≤ shSlack n s r) :
    j-n ≤ -s ∧ (0 < shSlack n s r → j-n < -s) := by
  unfold shSlack at *
  omega

/-!

**Exercise 34.2 · Recovering the geometric inequality.** Assume that the top fiber degree really occurs. Show that its shifted support test is equivalent to semismallness on this stratum, and that attaining equality detects zero slack.

**Solution.** Substitute j equal to twice r. Move n and s to the same side in both the inequality and the equality. This recovers the slack with exactly the stated sign.
-/

theorem shBudgetConverse (n s r : Int) :
    (2*r-n ≤ -s ↔ 0 ≤ shSlack n s r) ∧
    (2*r-n = -s ↔ shSlack n s r = 0) := by
  unfold shSlack
  omega

/-!
## Pairs of points with the same image

The part of the fiber product M ×ᵧ M over S has dimension s plus twice r. Indeed over a fixed y choose two independent points in the fiber. Fiber dimensions add and the base contributes s. Thus semismallness is equivalent to the dimension of this fiber product being at most n, with equality already over the dense open. A stratum with zero slack is called relevant. Only relevant strata can support components of dimension n. This reformulation is especially useful for the Steinberg variety in Springer theory.

**Lemma 34.3 · Detecting relevance by a product.** The deficit of the dimension s plus r plus r from n is the slack. The stratum is relevant precisely when that dimension equals n.

**Proof.** Collect the two equal contributions. Subtracting their sum and the base dimension gives the slack, which vanishes exactly at equality.
-/

theorem shFiberPair (n s r : Int) :
    n-(s+r+r) = shSlack n s r ∧
    (s+r+r = n ↔ shSlack n s r = 0) := by
  unfold shSlack
  omega

/-!

**Exercise 34.4 · A blowup at a point.** Blow up the origin of complex affine n-space, with n positive. Its exceptional fiber parametrizes lines through the origin and thus has dimension n minus one. Determine when the inequality is weak and when it is strict.

**Solution.** The blowup is the space of pairs consisting of a point and a line containing it. Away from zero the line is forced. At zero the base stratum has dimension zero, so the slack is two minus n. Only n at most two is allowed, and strictness requires n equal to one. In that case the blowup is already an isomorphism.
-/

theorem shBlowup (n : Int) (h : 1 ≤ n) :
    (0 ≤ shSlack n 0 (n-1) ↔ n ≤ 2) ∧
    (0 < shSlack n 0 (n-1) ↔ n = 1) := by
  unfold shSlack
  omega

/-!
# 35. What the decomposition theorem supplies

The pointwise bounds restrict the possible degrees of a pushforward. They alone do not split a complex or make monodromy semisimple. For those conclusions we need a geometric theorem.

## The input from geometry

Use the following version of the decomposition theorem over the complex numbers, with rational coefficients. For a proper algebraic map f from a smooth pure n-dimensional variety M to Y, the derived direct image of shift(n,Q) is isomorphic to a finite direct sum of shifted intersection complexes on closed irreducible supports. Each is the intermediate extension from a semisimple local system on a smooth dense open of its support. Equivalently the complex splits as a sum of its perverse cohomology objects shifted back to their degrees, and each such object is semisimple. One can choose a stratification so the supports are closures of strata. Existence of the splitting does not choose a preferred isomorphism in general.

This statement is a theorem used here, not a consequence of the numerical checks below. The rational coefficient hypothesis will matter in Chapter 42. Arbitrary constructible complexes on the source cannot replace the normalized constant complex in this statement.

For a semismall map as in Chapter 34, all perverse degrees except zero vanish. To extract the local system on S inspect the stalk degree minus s. A summand supported on a strictly larger stratum closure has strictly smaller stalk degrees on S by intermediate extension. A summand whose support misses S has no stalk there. On S itself only the local systems with that support remain. Proper base change therefore identifies the coefficient system on S with cohomology of the fiber in degree n minus s. It is zero for positive slack and is the top fiber cohomology for zero slack.

For a small map only the dense open contributes, recovering the earlier result. For a map with two relevant strata, one open and one a point, the extra term is a skyscraper whose dimension counts top components of the special fiber. In the blowup of a smooth surface at a point it has dimension one, from the fundamental class of the exceptional projective line.

## Stripping off known pieces

Fix a stalk and a degree after all shifts have been translated to the same convention. The dimension of a direct sum is the sum of the dimensions. A known contribution cannot exceed the total. This matters when working with natural numbers in Lean, since truncated subtraction at a negative answer could hide a contradiction.
-/

def ShBalance (total known extra : Nat) := total = known + extra

/-!

**Lemma 35.1 · Legal subtraction.** A nonnegative missing contribution exists exactly when the known contribution is at most the total. In that case the missing contribution is unique and equals the ordinary natural-number difference.

**Proof.** A sum of a known number and a nonnegative number is at least the known number. Conversely the inequality allows subtracting the known number and adding it back without loss. Any solution must have that difference by cancellation.
-/

theorem shRemainder (total known : Nat) :
    ((∃ extra, ShBalance total known extra) ↔ known ≤ total) ∧
    (∀ extra, ShBalance total known extra →
      extra = total-known) := by
  unfold ShBalance
  constructor
  · constructor
    · rintro ⟨a,h⟩
      omega
    · intro h
      exact ⟨total-known,by omega⟩
  · intro a h
    omega

/-!

**Exercise 35.2 · The special stalk of a blowup.** In degrees minus two and zero, the normalized total stalk at the blown-up point has ranks (1,1). The smooth base contribution has ranks (1,0). Determine the missing pair under a direct sum decomposition.

**Solution.** The degree minus two entry is exhausted by the base. In degree zero the base contributes nothing, so the missing term contributes one. The resulting pair describes exactly the point summand predicted above.
-/

theorem shSurfaceExtra (a b : Nat) :
    (ShBalance 1 1 a ∧ ShBalance 1 0 b) ↔ (a,b) = (0,1) := by
  simp only [ShBalance, Prod.mk.injEq]
  omega

/-!
## Reading a monodromy action

Suppose the top fiber has two irreducible components over every point of a relevant stratum, and a loop interchanges them. With rational coefficients the two top classes span a permutation representation. Its invariant and anti-invariant lines are generated by the sum and difference. Reconstructing arbitrary coordinates from those generators requires division by two. A count of components provides rank, and a record of transport provides the representation.

**Proposition 35.3 · Two eigenlines.** In integer coordinates exchange fixes the sum vector and negates the difference vector. Twice any pair is the sum coefficient times the sum vector plus the difference coefficient times the difference vector, where the coefficients are the sum and difference of the input entries.

**Proof.** Swap the two entries in each displayed generator. For the reconstruction add the sum and difference to get twice the first entry. Subtract the difference instead to get twice the second.
-/

theorem shSwapLines (a b : Int) :
    Prod.swap ((1,1) : Int × Int) = (1,1) ∧
    Prod.swap ((1,-1) : Int × Int) = (-1,1) ∧
    (a+b+(a-b),a+b-(a-b)) = (2*a,2*b) := by
  refine ⟨rfl,rfl,?_⟩
  rw [Prod.mk.injEq]
  omega

/-!

**Exercise 35.4 · A coefficient warning.** Is the first coordinate vector an integral combination of the two generators? Identify the obstruction.

**Solution.** If the coefficients are x and y, the equations are x plus y equal to one and x minus y equal to zero. Adding them would give twice x equal to one. Hence the rational splitting does not give a splitting into these two lattices over the integers.
-/

theorem shNoHalf : ¬ ∃ x y : Int, x+y = 1 ∧ x-y = 0 := by
  omega

/-!
# 36. A threefold with two small resolutions

Consider the affine variety Y of two by two complex matrices A with determinant zero. Every nonzero point has rank one. Such a matrix is a nonzero column times a nonzero row, and rescaling one factor can be undone by inversely rescaling the other. This gives dimension three, as can also be seen on a chart where the first entry is nonzero and the last entry is forced by the determinant. The differential of the determinant vanishes precisely at the zero matrix. There the tangent space has dimension four, so the origin is singular.

## Remembering a line

Let M consist of pairs (A,L) with L a line in the target plane and image of A contained in L. It is a closed incidence subvariety of Y times the projective line, so projection to Y is proper. Over a line L the fiber of projection to the projective line consists of all maps from the source plane to L. This is a rank-two vector bundle, the sum of two tautological line bundles. Consequently M is smooth of dimension three. Over a nonzero matrix the line is its image and depends regularly on the matrix, as seen by taking any nonzero column. Over zero every line occurs.

The dimension test reads twice one strictly less than three. The resolution is small. A second resolution remembers a kernel line in the source instead. Now the fiber over a chosen line consists of maps out of the one-dimensional quotient of the source and into the target. Again we obtain a smooth rank-two bundle and the same dimensions. Therefore both resolutions give the same perverse direct image, identified by their common restriction to the rank-one open.

## A calculation in the image resolution

On the chart of lines spanned by (1,t), write the two columns as x and y times that vector. On the chart spanned by (u,1) write the coefficients as z and w. The transition requires tu = 1 and gives z = tx, w = ty. Use integer identities to check this polynomial description and direct images of chart points. The same polynomial expansions hold over the complex field.
-/

abbrev ShMatrix := (Int × Int) × (Int × Int)

def shDet (m : ShMatrix) := m.1.1*m.2.2 - m.2.1*m.1.2

def shNorth (t x y : Int) : ShMatrix := ((x,t*x),(y,t*y))

def shSouth (u z w : Int) : ShMatrix := ((u*z,z),(u*w,w))

/-!

**Lemma 36.1 · The image lies in the cone.** The determinant vanishes on both chart parametrizations.

**Proof.** In the first chart both determinant products use exactly x, y and t. Reorder them and subtract. In the second chart the same argument uses u, z and w.
-/

theorem shRankOneCharts (t x y : Int) :
    shDet (shNorth t x y) = 0 ∧ shDet (shSouth t x y) = 0 := by
  simp only [shDet, shNorth, shSouth]
  constructor <;> apply Int.sub_eq_zero_of_eq <;> ac_rfl

/-!

**Exercise 36.2 · Gluing the chart formulas.** With integer parameters satisfying ut = 1, evaluate the second chart at tx and ty and compare with the first. State which part of the complex geometry this calculation checks.

**Solution.** Its first entries are utx and uty. Use the equation to recover x and y. The remaining entries were already tx and ty. This is a consistency test on the formulas. Integer units alone do not parametrize the whole complex overlap.
-/

theorem shChartChange (u t x y : Int) (h : u*t = 1) :
    shSouth u (t*x) (t*y) = shNorth t x y := by
  simp only [shSouth, shNorth, ← Int.mul_assoc, h, Int.one_mul]

/-!
## The intersection complex at the origin

The projective line has rational cohomology of rank one in degrees zero and two only. For example its decomposition into an affine line and a closed point gives a compactly supported long exact sequence. The point contributes in degree zero and the affine line in degree two, and every connecting group in the adjacent degree vanishes. Properness identifies this with ordinary cohomology. After shifting by three, the IC stalk at zero has generators in degrees minus three and minus one. The shifted constant complex on Y itself would have only the first. Thus even a singularity resolved by an exceptional set of small dimension can carry a visible intersection cohomology correction. Duality gives costalk degrees one and three.

**Proposition 36.3 · Strictness of the two-generator stalk.** Suppose a stalk profile vanishes outside degrees minus three and minus one, with costalk given by reflection. Then the strict boundary test at a point holds.

**Proof.** Either allowed stalk degree is negative. A nonzero costalk reflects to one of these negative degrees and is therefore positive. The bounds at a zero-dimensional stratum follow.
-/

theorem shConeStrict (p : ShData)
    (h : ∀ i, p.stalk i ≠ 0 → i = -3 ∨ i = -1)
    (e : ∀ i, p.costalk i = p.stalk (-i)) : ShStrict 0 p := by
  constructor
  · intro i k
    have r := h i k
    omega
  · intro i k
    rw [e] at k
    have r := h (-i) k
    omega

/-!

**Exercise 36.4 · General rectangular rank one.** For maps from a source of dimension a to a target of dimension b, the image-line incidence space has dimension a plus b minus one. Over zero the fiber has dimension b minus one. Assuming both dimensions positive, determine precisely when the strict inequality holds and when it becomes equality.

**Solution.** Subtract twice the fiber dimension from a plus b minus one. The result is a minus b plus one. For integer dimensions this is positive exactly when b is at most a. Equality occurs when b is one more than a. Thus for a wide choice of shapes it matters which side of the matrix carries the line.
-/

theorem shRectangular (a b : Int) :
    (0 < shSlack (a+b-1) 0 (b-1) ↔ b ≤ a) ∧
    (shSlack (a+b-1) 0 (b-1) = 0 ↔ b = a+1) := by
  unfold shSlack
  omega

/-!
# 37. The exceptional curve of a surface

Replace the threefold by the surface Y defined by xy = z² in complex three-space. View its points as symmetric two by two matrices with diagonal entries x,y and off-diagonal entry z. The gradient of xy minus z² vanishes only at the origin. A nonzero such symmetric matrix has rank one, so remembering its image line is again an isomorphism over the smooth open.

Over a line L the symmetric tensors with image contained in L are exactly the elements of L tensored with itself. To see this, extend a spanning vector of L to a basis. Having image in L kills the second row, and symmetry kills the second column. Only the first diagonal entry remains. The incidence variety is therefore the total space of the square of the tautological line bundle on the projective line. Projection to Y is proper by the same closed incidence argument as before. The zero section E maps to the origin.

## Semismall and no smaller

This time twice the fiber dimension equals the dimension of the surface. Both strata are relevant. The derived direct image with shift two has stalk cohomology at the origin in degrees minus two and zero. The decomposition theorem assigns the whole degree-zero piece to the skyscraper at the origin. The intermediate extension of the constant system on the smooth locus consequently has a single stalk generator at the origin, in degree minus two.

There is a second way to reach that answer over Q. The map taking (u,v) to (u²,v²,uv) identifies Y with the quotient of the plane by simultaneous sign change. Indeed the invariant monomials have even total exponent and are products of these three generators. The only relation needed is xy = z², since reducing the exponent of z to zero or one gives monomials with distinct images. A link of the origin is the quotient of the three-sphere by the antipodal action. The radial coordinate can be taken from the norm on the source. Its link is real projective three-space, a rational homology sphere, so relative cohomology at the vertex is concentrated in degree four. Thus the constant sheaf shifted by two passes both strict point tests and is already the rational intersection complex.

**Lemma 37.1 · Normal forms for even monomials.** Every pair of natural exponents with even sum is uniquely of the form (2a+r,2b+r), with r zero or one.

**Proof.** The exponents have the same remainder modulo two. Take their quotients by two for a and b. Equality of the first coordinate in two descriptions forces equal remainders and equal first quotients. Equality of the second then forces equal second quotients.
-/

theorem shEvenPowers (m n : Nat) (h : (m+n)%2 = 0) :
    ∃ a b r : Nat, r ≤ 1 ∧ m = 2*a+r ∧ n = 2*b+r ∧
      ∀ c d s : Nat, s ≤ 1 → m = 2*c+s → n = 2*d+s →
        a = c ∧ b = d ∧ r = s := by
  refine ⟨m/2,n/2,m%2,by omega,by omega,by omega,?_⟩
  intro c d s l u v
  omega

/-!
## The local intersection number

The normal bundle to the zero section of a line bundle is the line bundle itself. Here it has degree minus two. The self-intersection number of E, computed by integrating the first Chern class of its normal bundle, is therefore minus two. More explicitly a small displacement given by a transverse smooth section intersects E at its zeros counted with oriented signs. The signed count is the Euler number, equal to the first Chern number for a complex line bundle. The tautological line has dual with one zero for a generic linear functional, hence degree minus one. Squaring doubles it.

The local intersection form on the exceptional top cycle has one entry, minus two. In this example the map from supported cohomology to ordinary cohomology along E is exactly that entry. The Thom class generates the supported group in degree two, and its restriction is the Euler class of the normal bundle. A splitting that separates the point contribution needs this map to identify the corresponding one-dimensional spaces. Over Q it does. In characteristic two it vanishes. We return to this difference in Chapter 42.

**Proposition 37.2 · The integral form.** The integer map given by multiplication by minus two is injective. Its image consists of the even integers.

**Proof.** Equal products give equal inputs by cancellation. An output is twice the negative of the input. Conversely twice any number is the output at its negative.
-/

theorem shFormImage (x y z : Int) :
    (-2*x = -2*y → x = y) ∧
    ((∃ a : Int, -2*a = z) ↔ ∃ b : Int, z = 2*b) := by
  refine ⟨by omega,?_⟩
  constructor
  · rintro ⟨a,h⟩
    exact ⟨-a,by omega⟩
  · rintro ⟨b,h⟩
    exact ⟨-b,by omega⟩

/-!

**Exercise 37.3 · Integral idempotent obstruction.** Can any integer rescaling of the exceptional generator yield pairing one with the original generator? Can two independent integer rescalings of the two inputs do so?

**Solution.** After either rescaling the pairing is still a multiple of two. In the second case factor out the product of the input coefficients, leaving the same obstruction. Over Q one can rescale a single input by minus one half.
-/

theorem shNoIntegralDual (a b : Int) :
    -2*a ≠ 1 ∧ (-2*a)*b ≠ 1 := by
  rw [Int.mul_assoc]
  omega

/-!

**Exercise 37.4 · Reduction of the form.** Use Boolean exclusive or for addition in the field of two elements. Model the reduced coefficient by adding the unit to itself. Show the resulting pairing vanishes for every pair, while the space still contains a nonzero vector.

**Solution.** Two copies of the unit add to zero, which annihilates each product. The vector represented by true remains nonzero. Thus the rank of the form drops even though the exceptional top homology remains one-dimensional.
-/

theorem shReducedForm :
    (∀ a b : Bool, ((xor true true) && a && b) = false) ∧
    (∃ a : Bool, a ≠ false) := by
  decide

/-!
# 38. Recording every intermediate flag

Let B be the upper triangular subgroup of GL(n) and let E be the standard full flag. A simple reflection sᵢ exchanges adjacent positions i and i plus one. In a flag, forgetting the i-dimensional subspace leaves a two-dimensional quotient between the neighboring retained subspaces. Filling in the missing subspace means choosing a line in that quotient. The choices form a projective line.

For a word in simple reflections form the space of galleries starting at E, with one step for each letter. At the letter sᵢ allow only the i-dimensional subspace to change. Staying put is permitted. This is a Bott–Samelson variety. Forgetting the last step exhibits it as a projective line bundle over the shorter gallery space. Induction gives smoothness, irreducibility and dimension equal to the number of letters. Incidence equations in a product of projective flag varieties give projectivity. Remembering only the endpoint is therefore a proper map.

For a reduced word for w the endpoint map resolves the Schubert variety X(w). Recall the Bruhat cell calculation. At an ascent, a flag in the larger cell has a unique neighbor in the shorter cell in its partial flag fiber. Indeed the two relevant pivot lines enter at distinct steps in the standard filtration on the quotient plane. The earlier line is forced for the ascending order, while every other line produces the reversed order. Working back along a reduced word gives a unique gallery over the top cell, algebraically because these intersection dimensions are constant there. A gallery reaching that cell cannot have a shorter step in its record, since length increases by at most one at each step. The image is closed and irreducible of dimension at most the word length and contains the top cell of that dimension. Thus it equals its closure and the map is birational.

## A three-letter resolution

Write a flag in a three-dimensional vector space as (L,P), a line in a plane. Consider the word s₁ s₂ s₁. The intermediate line D after the first move must lie in both E₂ and the final plane P. Once D is chosen the two intermediate flags are forced to be (D,E₂) and (D,P). If P differs from E₂, their intersection is a line, so D is unique. If P equals E₂, any line in that plane works. The exceptional fibers are projective lines over the curve X of flags with plane E₂. This curve is the Schubert variety for s₁.

The following general model of the incidence fiber uses a predicate for containment of a line in a plane. It removes the redundant coordinates, including the recorded planes and repeated line.
-/

def ShGallery {L P : Type} (inc : L → P → Prop)
    (e p : P) :=
  {r : (L × P) × (L × P) //
    r.1.2 = e ∧ r.2.2 = p ∧ r.1.1 = r.2.1 ∧
    inc r.1.1 e ∧ inc r.2.1 p}

def shGalleryLine {L P : Type} {inc : L → P → Prop}
    {e p : P} (r : ShGallery inc e p) := r.val.1.1

/-!

**Proposition 38.1 · Removing the record.** A gallery record with first line d exists exactly when that line lies in both specified planes.

**Proof.** The record gives containment in the first plane and containment of its second line in the last plane. The lines are equal. Conversely use d twice, putting each prescribed plane in its own slot.
-/

theorem shGalleryExists {L P : Type} (inc : L → P → Prop)
    (e p : P) (d : L) :
    (∃ r : ShGallery inc e p, shGalleryLine r = d) ↔
    inc d e ∧ inc d p := by
  constructor
  · rintro ⟨⟨⟨⟨x,q⟩,⟨y,k⟩⟩,h⟩,a⟩
    change x = d at a
    obtain ⟨_,_,b,u,v⟩ := h
    change x = y at b
    subst y
    subst d
    exact ⟨u,v⟩
  · rintro ⟨u,v⟩
    exact ⟨⟨((d,e),(d,p)),rfl,rfl,rfl,u,v⟩,rfl⟩

/-!

**Exercise 38.2 · No hidden choices.** Show that the first line determines the gallery record uniquely.

**Solution.** In either record the planes agree with the specified planes and the second line agrees with the first. Replace these entries by their forced values. The hypothesis then identifies the only remaining coordinate.
-/

theorem shGalleryInjective {L P : Type} {inc : L → P → Prop}
    {e p : P} (r k : ShGallery inc e p)
    (h : shGalleryLine r = shGalleryLine k) : r = k := by
  rcases r with ⟨⟨⟨x,q⟩,⟨y,u⟩⟩,a,b,c,_,_⟩
  rcases k with ⟨⟨⟨z,l⟩,⟨w,v⟩⟩,d,f,g,_,_⟩
  change x = z at h
  change q = e at a
  change u = p at b
  change x = y at c
  change l = e at d
  change v = p at f
  change z = w at g
  apply Subtype.ext
  simp only [h, a,b,← c,d,f,← g]

/-!

**Lemma 38.3 · The relevant curve.** In this dimension-three example the curve with a one-dimensional fiber has zero slack. The zero-dimensional fibers away from the curve have positive slack on every stratum of dimension less than three.

**Proof.** Above the curve the sum of the base dimension and twice the fiber dimension is three. For zero-dimensional fibers the slack is just the codimension.
-/

theorem shGallerySlack (s : Int) (h : s < 3) :
    shSlack 3 1 1 = 0 ∧ 0 < shSlack 3 s 0 := by
  unfold shSlack
  omega

/-!
The decomposition of the normalized pushforward therefore has the smooth flag variety term shifted by three and the constant sheaf on X shifted by one. The coefficient on X is constant because the exceptional family is a product with a projective line. At a point on X the two stalk generators occur in degrees minus three and minus one. These are exactly the degrees found at the threefold singularity of Chapter 36. But here one generator belongs to a separate summand even though the target is smooth.

**Exercise 38.4 · The count that sees the extra summand.** Over a field of q elements the three-letter gallery has (q plus one) cubed choices. The number of endpoints is (q squared plus q plus one) times (q plus one). Express the surplus in terms of the exceptional curve.

**Solution.** Its q plus one points have q additional gallery choices each. Expanding both counts gives precisely q(q + 1) as the surplus.
-/

theorem shGalleryCount (q : Nat) :
    (q+1)^3 = (q*q+q+1)*(q+1) + q*(q+1) := by
  rw [Nat.pow_succ, Nat.pow_two, ← Nat.add_mul]
  congr 1
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
  omega

/-!
# 39. The geometric Hecke category

A simple step has two incarnations. As a raw function on pairs of flags it may require a genuine change, giving the Hecke generator Tₛ. The closed geometric step also permits the unchanged flag. That extra point is responsible for the unit term in the self-dual generator.

## The category and the product

Let F be the complex flag variety and G the general linear group. Use G-equivariant constructible complexes on F × F. Equivariance records isomorphisms under the group action compatible with multiplication. For derived morphisms one uses the equivariant derived category, which retains the cohomology of stabilizers. Equivalently fix the first flag at E and work B-equivariantly on F. We use the latter convention for stalk degrees, with no dimension shift when passing to this slice. The unit kernel is the constant sheaf on the diagonal extended by zero, in degree zero. Convolution pulls to triples of flags, tensors, then pushes to the two outside flags, as in Chapter 29. The intermediate flag variety is proper.

Write Zₛ for the closed relation of flags agreeing after forgetting the step s. Let Bₛ denote the constant sheaf on Zₛ shifted by one and extended by zero. Take the additive category generated by the unit, the Bₛ, all convolutions, degree shifts, finite direct sums and direct summands inside the equivariant derived category. This is the geometric Hecke category used here. A word gives a Bott–Samelson complex. On the slice its stalk at a flag is the cohomology of the gallery fiber shifted by the word length. This follows by repeated proper base change. The tensor factors restrict to constant sheaves with one shift per step on the space of galleries.

For any such K record the character by summing over cells x. The coefficient of Tₓ is the sum over degrees i of the stalk dimension at x times v to the power i. Thus shifting by one multiplies the character by v inverse. This is a split additive character. We impose relations for direct sums, keeping adjacent shifts visible, rather than imposing the alternating relations of all triangles. In these conventions Bₛ has character Cₛ = v⁻¹(1 + Tₛ).

## The doubled step

Over Zₛ the fiber for two consecutive identical steps is the entire projective line of intermediate choices, and elsewhere it is empty. In fact the map over Zₛ is a projective line bundle. The constant class and the first Chern class of the relative hyperplane line bundle restrict to a basis on each fiber. By the projective bundle formula the convolution splits as Bₛ shifted by one plus Bₛ shifted by minus one. This matches multiplication by v plus its inverse on the character.

To check the corresponding identity without Laurent polynomials, represent a plus b times T by a pair and fix q. The quadratic relation makes the coefficient of T in its square contribution q minus one.
-/

def shHeckeMul (q : Int) (p r : Int × Int) :=
  (p.1*r.1 + q*(p.2*r.2),
   p.1*r.2 + p.2*r.1 + (q-1)*(p.2*r.2))

/-!

**Lemma 39.1 · The closed relation.** Multiplying the pair (1,1) by itself gives (1+q,1+q).

**Proof.** The two unit factors and the q part of the square contribute one plus q to the first slot. The two mixed terms and the remainder of the square contribute two plus q minus one to the second slot.
-/

theorem shClosedSquare (q : Int) :
    shHeckeMul q (1,1) (1,1) = (1+q,1+q) := by
  simp [shHeckeMul]
  omega

/-!

**Exercise 39.2 · Arbitrary coefficients.** Multiply (a,b) by (1,1). Explain why the result has identical components.

**Solution.** The first component is a plus qb. In the second the mixed b cancels the negative b from the square relation. Geometrically the last closed step sums over a whole partial-flag fiber and hence cannot distinguish two flags in that fiber.
-/

theorem shClosedStep (q a b : Int) :
    shHeckeMul q (a,b) (1,1) = (a+q*b,a+q*b) := by
  simp [shHeckeMul, Int.sub_mul]
  omega

/-!

**Proposition 39.3 · The normalization factor.** On substituting q = v squared and clearing the two inverse powers of v in the doubled step, the coefficient 1 plus q equals v times the sum of v and its inverse. Verify the cleared equation assuming a specified inverse u.

**Proof.** Distribute v across the sum. The mixed product vu is one. The equality then follows by commuting the two summands. This polynomial computation takes place in a commutative scalar model.
-/

theorem shCleared (v u : Int) (h : v*u = 1) :
    1+v*v = v*(v+u) := by
  rw [Int.mul_add,h,Int.add_comm]

/-!
The geometric categorification theorem asserts that the split Grothendieck ring of this category with rational coefficients identifies with the Hecke algebra, with the shift convention and character just given. One can see the key multiplication step in a single partial-flag fiber. It has one point in the shorter cell x and an affine line in xs. If the two coefficient polynomials of a kernel are A and B, then after a closed step the answer at either endpoint is v⁻¹(A + qB). For the word complexes the cohomology of each stalk is concentrated in a single parity fixed by the word length. In the localization sequence of this fiber the point and affine-line terms have the same parity, since compact support adds two degrees on the affine line. Hence the connecting arrows vanish and dimensions add. Starting at the unit proves the parity and the formula inductively for words. Direct summands inherit vanishing of the connecting maps, and shifts and sums give the general case of multiplication by one generator.

**Exercise 39.4 · Why parity matters.** Model a connecting map by a function preserving a specified zero. Suppose every source element is zero unless its degree has parity p, while the target in the next degree vanishes when the source degree has parity p. Prove the map is zero.

**Solution.** If the source has the chosen parity, the target contains only zero. Otherwise the source contains only zero, and its image is zero by the specified preservation.
-/

theorem shParityKills {A B : Type} (f : A → B) (a : A) (b : B)
    (h : f a = b) (p : Prop) (l : ¬p → ∀ x, x = a)
    (r : p → ∀ y, y = b) (x : A) : f x = b := by
  by_cases k : p
  · exact r k _
  · rw [l k x,h]

/-!
# 40. Reading a Kazhdan–Lusztig polynomial

For a permutation w of length d write IC(w) for the intersection complex of X(w), normalized so that its restriction to the top cell is the constant sheaf shifted by d. For x at most w in Bruhat order, take the stalk at any point of the cell of x. The geometric Kazhdan–Lusztig theorem in these conventions gives

P(x,w)(q) = Σⱼ dim H in degree −d + 2j of that stalk, weighted by qʲ.

The sum runs over nonnegative integers j. All other stalk degrees vanish. Equivalently the character of IC(w) in the preceding chapter is the self-dual basis element C(w) = v to the power minus d times the sum of P(x,w)(v²) Tₓ. We use rational coefficients and the positive basis whose simple generator is v⁻¹(1 + Tₛ). The inverse normalization found in some treatments changes how stalk degrees are read.

## Which parts of the formula come from geometry?

Choose a reduced word for w. Its Bott–Samelson complex has IC(w) as a direct summand by the decomposition theorem, with no shift because the top fiber is a point. It occurs only once there. The other summands are supported on smaller Schubert varieties. The stalks of the word complex vanish below degree minus d by the fiber cohomology description. Their parity is that of d by the closed-step calculation. Both features pass to IC(w). Thus the indicated ranks form a polynomial with nonnegative integer coefficients. On the top cell it is one.

For a lower cell x of length l the strict stalk inequality gives −d + 2j less than −l. Hence twice j is at most d minus l minus one. This is the Kazhdan–Lusztig degree bound. Under Hₓ = v to the power minus l times Tₓ, the lower coefficient therefore contains only strictly negative powers of v. The top coefficient in this normalized basis is one.

The other characterization is bar invariance. Under the character identification of Chapter 39 the Verdier duality on the B-equivariant slice induces the Hecke bar. For a word complex this follows because the normalized proper push from the smooth Bott–Samelson variety is self-dual and the character is a product of self-dual generators. Duality reverses shifts. Over Q, decomposition and induction on support express every IC class in terms of word classes and shifts, since lower supports have smaller length and the open multiplicity is one. This also explains how the duality statement passes to all summands. The IC complex itself is self-dual by uniqueness of intermediate extension. Bar invariance and the triangular condition identify its character with C(w).
-/

def shICDegree (d j : Int) := -d+2*j

/-!

**Theorem 40.1 · The degree budget.** The strict support test on the candidate degree indexed by j is equivalent to the bound 2j at most d minus l minus one. In the H basis the corresponding exponent is then negative.

**Proof.** Substitute the degree formula and move d to the right. A strict comparison of integers can be replaced by a weak comparison after decreasing the upper endpoint by one. Converting Tₓ to Hₓ adds l to the exponent.
-/

theorem shKLBound (d l j : Int) :
    (shICDegree d j < -l ↔ 2*j ≤ d-l-1) ∧
    (2*j ≤ d-l-1 → shICDegree d j+l < 0) := by
  unfold shICDegree
  omega

/-!

**Exercise 40.2 · Near the top.** Suppose the length drop is one or two. Show that only the constant term can occur among nonnegative j satisfying the strict bound. What changes at a drop of three?

**Solution.** Twice the index is at most one for the first two drops, forcing the index to vanish. A drop of three permits twice the index to reach two, hence permits an additional linear term. The bound alone does not force its presence.
-/

theorem shNearTop (d l j : Int) (u : 0 ≤ j) :
    (d-l ≤ 2 → shICDegree d j < -l → j = 0) ∧
    (d-l = 3 → (shICDegree d j < -l ↔ j = 0 ∨ j = 1)) := by
  unfold shICDegree
  omega

/-!

**Lemma 40.3 · No collisions.** At a fixed normalization d two candidate degrees coincide exactly when their indices coincide. Conversely an integer i at least minus d with i plus d even has such an index.

**Proof.** Cancel minus d and then the common factor two. For the converse take half of i plus d. The congruence and lower bound give an exact nonnegative quotient.
-/

theorem shKLRecover (d j k i : Int) :
    (shICDegree d j = shICDegree d k ↔ j = k) ∧
    (-d ≤ i → (i+d)%2 = 0 →
      ∃ a : Int, 0 ≤ a ∧ shICDegree d a = i) := by
  unfold shICDegree
  constructor
  · omega
  · intro h l
    exact ⟨(i+d)/2,by omega,by omega⟩

/-!
## Subtracting a smaller support

For the three-letter word in Chapter 38 the upper Schubert variety is the whole smooth flag variety. All its normalized IC stalks have rank one in degree minus three. On the exceptional curve the word complex has one more rank in degree minus one. This is exactly IC of the curve, whose own normalization uses length one. After factoring out v to the power minus three from the whole expression, that smaller summand contributes q, even though its own local polynomial is the constant one.

**Exercise 40.4 · The shifted subtraction.** Let r be the candidate multiplicity in degree minus one of the top IC on the exceptional curve. The total multiplicity there is one, and the smaller support contributes one. Determine r. Compare this with a small resolution where the same total occurs without a smaller summand.

**Solution.** In the three-letter example additivity requires r plus one equal to one, so r is zero. With no smaller support the missing value is one. The two identical fiber profiles lead to different local polynomials because the decomposition depends on supports.
-/

theorem shTwoReadings (r t : Nat)
    (a : ShBalance 1 1 r) (b : ShBalance 1 0 t) :
    r = 0 ∧ t = 1 := by
  unfold ShBalance at *
  omega

/-!
# 41. A linear term at the flag 3412

We can now compute an actual nonconstant Kazhdan–Lusztig polynomial. Work in dimension four and write a flag as a line L inside a plane P inside a hyperplane R. Take the standard reference flag E. For the permutation w with one-line notation 3412 the length is four. We claim its Schubert variety is described by the two conditions

L contained in E₃, and E₁ contained in R.

In fact the rank prescription of the earlier flag chapters gives the lower bounds for the intersections with E₁, E₂, E₃. For L the three bounds are 0,0,1. For P they are 0,0,1, with the last automatic by the ambient dimension. For R they are 1,1,2, with the last two automatic. This verifies the description. In particular this computation concerns the full flag variety. The plane P alone, viewed in the Grassmannian of Chapter 13, has no extra incidence condition.

## An auxiliary plane

Add a plane H satisfying

E₁ + L contained in H contained in E₃ ∩ R.

Here H may differ from P. First choose H between E₁ and E₃. Then choose L inside H and R containing H, independently. Finally choose P between L and R. Each of the four choices is a projective line bundle step. Thus the incidence space is smooth of dimension four, and the map forgetting H is proper. When L differs from E₁ the plane H must equal their sum. When R differs from E₃ it must equal the intersection of R with E₃. These two prescriptions agree where both apply, and define regular inverses on the indicated open sets.

The exceptional locus on the base is the curve C where L = E₁ and R = E₃. The only remaining choice there is P between those subspaces. Over each point of C the fiber consists of all H between the same subspaces, another projective line. The codimension of C in X(w) is three. The map is small. Consequently the normalized direct image already gives IC(w), with both fiber generators on the curve belonging to the same summand.

The curve is the Schubert variety for the middle simple reflection s₂. It has exactly two cells, those of the identity and s₂. In degrees minus four and minus two the two stalks there have ranks one and one. Elsewhere on X(w) only degree minus four survives. Chapter 40 now gives P(e,3412) = P(s₂,3412) = 1 + q, and every other polynomial for an element below w is one.

**Lemma 41.1 · When the choice can vary.** Encode equality L = E₁ by a Boolean p, and equality R = E₃ by a Boolean q. The dimension of the sum is then one or two, while the dimension of the intersection is three or two. Show that there is strict room around dimension two exactly when both equalities hold.

**Proof.** The sum has dimension below two precisely in the first equality case. The intersection has dimension above two precisely in the second. The two conditions are independent tests.
-/

theorem shAuxPlane (p q : Bool) :
    let lo : Nat := if p then 1 else 2
    let hi : Nat := if q then 3 else 2
    (lo < 2 ∧ 2 < hi) ↔ (p = true ∧ q = true) := by
  cases p <;> cases q <;> decide

/-!

**Exercise 41.2 · Testing both cells.** On the exceptional curve check the smallness deficit separately for its two cells and identify the two polynomial indices contributing to the stalk.

**Solution.** The two dimensions of strata are zero and one. Subtracting them and twice the fiber dimension from four leaves two and one. In the degree formula with d equal to four, indices zero and one give precisely minus four and minus two.
-/

theorem shExceptionalCurve :
    shSlack 4 0 1 = 2 ∧ shSlack 4 1 1 = 1 ∧
    shICDegree 4 0 = -4 ∧ shICDegree 4 1 = -2 := by
  decide

/-!
## A local equation for the same answer

Use the chart about E with first three column vectors

(1,a,b,c),    (0,1,d,e),    (0,0,1,f).

The first incidence condition gives c = 0. For the second one, express the first standard vector as a combination of the three columns. The first three entries force coefficients 1, −a, ad − b. Vanishing of the last entry then says ae + (b − ad)f = 0. Replace b by the coordinate u = b − ad. The equation becomes the determinant of the two by two matrix with rows (a,u) and (−f,e). The extra coordinate d is free. This is the threefold cone of Chapter 36 times a line. Its singular set in the chart is a = u = f = e = 0, exactly the chart of C.

**Proposition 41.3 · Eliminating the column coefficients.** With c already zero, the second and third entries of the proposed combination vanish. The negative of its fourth entry equals the determinant after the coordinate change.

**Proof.** In the second entry a cancels with minus a. In the third entry the two terms involving ad cancel, as do b and minus b. For the last entry distribute the outer minus sign. The two remaining products are ae and the negative of the product of b minus ad with minus f.
-/

theorem shLocalEquation (a b d e f : Int) :
    a + (-a) = 0 ∧ b+(-a)*d+(a*d-b) = 0 ∧
    -((-a)*e+(a*d-b)*f) = shDet ((a,-f),(b-a*d,e)) := by
  simp only [shDet, Int.neg_mul, Int.mul_neg, Int.sub_mul]
  omega

/-!

**Exercise 41.4 · A reversible coordinate change.** Check that replacing b by b minus ad leaves a polynomial inverse. Then determine the old b coordinate at a point with a and the new coordinate both zero.

**Solution.** Add ad back, leaving a and d fixed. At a equal to zero the product vanishes and the two coordinates agree. In particular the old b coordinate vanishes on the stated locus.
-/

theorem shChartInverse (a b d u : Int) :
    b-a*d+a*d = b ∧ u+a*d-a*d = u ∧
    (a = 0 → b-a*d = 0 → b = 0) := by
  refine ⟨by omega,by omega,?_⟩
  intro h
  simp [h]

/-!
# 42. What changes after reduction?

Return to the surface xy = z². Over Q its resolution contributed the normalized constant sheaf on the surface and a skyscraper at the vertex. We will locate the precise point at which this splitting fails for coefficients in the field of two elements. The map, its fibers and the dimensions of their cohomology remain the same.

## The map that decides the splitting

Let i include the vertex, let f be the resolution, and let K be the proper pushforward of the constant sheaf shifted by two. The source is still oriented over the new field and the map is semismall. The proof using support and duality still makes K perverse. By proper base change the degree-zero stalk is the second cohomology of the exceptional projective line E. By proper base change for exceptional restriction, or by sections with support, the degree-zero costalk is degree-two cohomology supported on E in the smooth resolution. Both are one-dimensional.

The map from the costalk to the stalk first forgets support and then restricts to E. In the Thom basis and the basis integrating to one on the projective line it is multiplication by minus two, as computed in Chapter 37. If a skyscraper at the vertex with one-dimensional fiber were a direct summand, its costalk to stalk map would be the identity on that summand. The total map would therefore be nonzero. Over the field of two elements the computed map is zero. No such direct summand exists.

In fact the full normalized direct image is indecomposable. Its restriction to the connected smooth open is a rank-one local system shifted by two. In a direct sum decomposition only one summand could have nonzero open restriction. The other would be a perverse sheaf supported on the vertex and hence a direct sum of skyscrapers in degree zero. We just excluded any nonzero such summand. This example separates two principles that are easy to confuse. The support argument gives perversity over either field. Splitting uses more information than degrees and ranks.

**Lemma 42.1 · Testing for a retract.** Suppose a map f from A to B factors the identity on a set V through maps from V to A and from B to V. If f is constant then all elements of V are equal.

**Proof.** Apply the retraction to the equality of the two f-images of included elements. The identity condition turns the two outputs into the original elements.
-/

theorem shRetract {A B V : Type} (f : A → B)
    (u : V → A) (r : B → V)
    (h : ∀ x, r (f (u x)) = x) (k : ∀ a b, f a = f b)
    (x y : V) : x = y := by
  exact (h x).symm.trans
    ((congrArg r (k (u x) (u y))).trans (h y))

/-!

**Exercise 42.2 · An impossible splitting.** Model both one-dimensional spaces over the field of two elements by Booleans. Prove that no pair of functions can exhibit the identity of that field as a retract through the zero map.

**Solution.** Such functions would make every pair of Booleans equal by the preceding lemma. Apply this to false and true. The result fails even before imposing linearity on the proposed functions.
-/

theorem shNoRetraction :
    ¬ ∃ u r : Bool → Bool,
      ∀ x, r ((fun _ : Bool => false) (u x)) = x := by
  rintro ⟨u,r,h⟩
  have k := shRetract (fun _ : Bool => false) u r h
    (fun _ _ => rfl) false true
  cases k

/-!
## Parity in place of semisimplicity

For the stratification by Bruhat cells, a complex is even if both ordinary and exceptional restrictions to each cell are sums of constant sheaves in even degrees. An odd complex is an even one shifted by one. A parity complex is a sum of an even and an odd complex. Exceptional restriction here is to a stratum. Passing to a point adds twice the stratum dimension, preserving parity. The Bott–Samelson complexes satisfy these parity conditions, by the fiber argument of Chapter 39 and duality.

The classification of indecomposable parity sheaves on flag varieties gives, for each w, one supported on X(w) with prescribed top restriction shifted by its length, up to isomorphism. We use this theorem as an input. In characteristic zero we have seen why the normalized intersection complexes occur. In prime characteristic the characters of the normalized indecomposable parity sheaves define the p-canonical basis, where p is the coefficient characteristic. The surface computation gives the local mechanism by which summands can disappear. It does not assert that every small example of a Schubert variety exhibits a change.

**Proposition 42.3 · A point correction preserves parity.** For any integer cohomological degree i and stratum dimension s, passing from exceptional restriction on the stratum to its point degrees by adding 2s preserves parity. A subsequent shift by one reverses it.

**Proof.** The added term is divisible by two. Subtracting one then interchanges the two possible remainders. The check includes negative cohomological indices.
-/

theorem shParityAtPoint (i s : Int) :
    (i+2*s)%2 = i%2 ∧ (i+2*s-1)%2 = 1-i%2 := by
  omega

/-!

**Exercise 42.4 · Perversity allows the extra degree.** Suppose a stalk is supported in degrees minus two and zero and a costalk in degrees zero and two. Assume the stalk has a nonzero degree-zero group. Verify the perverse tests at a point and the failure of the strict test.

**Solution.** Every possible stalk degree is nonpositive and every possible costalk degree is nonnegative. Strictness would demand a negative degree for the nonzero stalk group in degree zero. Hence the two weak tests pass and the strict one fails, whether or not a point summand splits.
-/

theorem shWeakOnly (p : ShData)
    (h : ∀ i, p.stalk i ≠ 0 → i = -2 ∨ i = 0)
    (k : ∀ i, p.costalk i ≠ 0 → i = 0 ∨ i = 2)
    (e : p.stalk 0 ≠ 0) :
    ShPerverse 0 p ∧ ¬ ShStrict 0 p := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i z
    have a := h i z
    omega
  · intro i z
    have a := k i z
    omega
  · intro a
    have u := a.1 0 e
    omega

/-!
# 43. Reading a nilpotent matrix through its kernels

Take a complex vector space V of dimension n and let G be its group of invertible linear maps. The action on the endomorphism space g is conjugation. Our aim is to extract a representation of a finite group, the symmetric group on n letters, from the orbit of a single nilpotent endomorphism x. No ordering of the coordinates of V will survive in this construction. The flags that x preserves will play the role of a space of choices of coordinates.

**Figure 43 · The kernel filtration.** Successive kernels remember how many Jordan blocks survive at the next height. Their dimensions grow, with weakly decreasing increments.

Write N for the nilpotent cone, the closed subset of g given by the vanishing of the nth power. We take its reduced variety structure. The equations are homogeneous, which explains the word cone. Unless otherwise indicated in these chapters dimensions of varieties are complex dimensions, cohomological degrees are ordinary topological degrees and coefficients are rational.

## Recording the Jordan blocks without finding a Jordan basis

The Jordan theorem of linear algebra gives a basis consisting of chains. A chain of length r has vectors v₁ through vᵣ with x v₁ = 0 and x vᵢ = vᵢ₋₁ for each subsequent index i. Order the lengths weakly decreasingly to obtain a partition λ of n. A diagram for λ has that many left-justified boxes in each successive row, with the longest row on top. We use λ′ for the partition of column heights. Equal lists of lengths give conjugate maps by sending one chain basis to another.

If one has access to a rank computation rather than to the vectors of the basis, how can one tell which orbit occurs? Put k(j) equal to the dimension of the kernel of the jth power, starting at k(0) = 0. On the chain of length r exactly the first min(j,r) vectors are killed. Passing from j to j+1 adds one vector for each row of length greater than j. That count is exactly column j+1 of the diagram.

In the code, lengths are stored in a list. The functions accept the empty list and even lists containing zero. This allows us to remove a box without having to delete an empty row before making a calculation.
-/

def sprKernel : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, j => min j r + sprKernel rs j

def sprHeight : List Nat → Nat → Nat
  | [], _ => 0
  | r :: rs, j => (if j < r then 1 else 0) + sprHeight rs j

/-!

**Theorem 43.1 · Recovering a column.** For every list of lengths, the kernel count at j+1 equals the count at j plus the height of column j+1.

**Proof.** For a single row, if j is smaller than its length then increasing j adds one to the minimum. Otherwise the minimum stays fixed. Add the identity for this row to the corresponding identity for the remaining list, starting the induction with no rows.
-/

theorem sprColumn (rs : List Nat) (j : Nat) :
    sprKernel rs (j+1) = sprKernel rs j + sprHeight rs j := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sprKernel, sprHeight, ih]
    split <;> omega

/-!

**Exercise 43.2 · The second difference.** Show that the sequence of new contributions is weakly decreasing. What exactly does the difference of two successive contributions count?

**Solution.** A row longer than j+1 is already longer than j. It contributes to both counts. A row of length j+1 contributes only to the first and a shorter one contributes to neither. Thus the difference counts the blocks of length exactly j+1. The inequality below checks monotonicity even for an unsorted list.
-/

theorem sprColumnOrder (rs : List Nat) (j : Nat) :
    sprHeight rs (j+1) ≤ sprHeight rs j := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [sprHeight]
    split <;> split <;> omega

/-!
These counts prove uniqueness of the partition, since the number of rows of each positive length is determined by the kernels. Conversely, given a sequence of nonnegative, weakly decreasing increments with finite support and total n, draw columns of precisely these heights. The rows give chain lengths for a nilpotent endomorphism with the prescribed sequence. This is a recognition test for proposed rank data.

**Example 43.3 · A seven-dimensional orbit.** Verify that the partition with rows four, two and one has kernel dimensions three, five, six and seven at exponents one through four.

**Proof.** The first column has three boxes. Only two rows reach column two, and only the longest row reaches either of columns three and four. Taking successive partial sums gives the four stated dimensions.
-/

theorem sprSeven :
    let k := sprKernel [4,2,1]
    (k 1,k 2,k 3,k 4) = (3,5,6,7) := by
  decide

/-!

**Exercise 43.4 · Impossible ranks.** Could the kernel dimensions at exponents one, two and three be three, four and six?

**Solution.** The second contribution would be one and the third two. This contradicts monotonicity. The argument does not require knowing the size of the matrix.
-/

theorem sprImpossible (rs : List Nat) (a₁ : sprKernel rs 1 = 3)
    (a₂ : sprKernel rs 2 = 4) : sprKernel rs 3 ≠ 6 := by
  have p : sprKernel rs 2 = sprKernel rs 1 + sprHeight rs 1 :=
    sprColumn rs 1
  have q : sprKernel rs 3 = sprKernel rs 2 + sprHeight rs 2 :=
    sprColumn rs 2
  have h : sprHeight rs 2 ≤ sprHeight rs 1 := sprColumnOrder rs 1
  omega

/-!
## From a partition to a locally closed stratum

Denote the orbit of type λ by O(λ). Fixing the kernel dimensions amounts to fixing ranks of powers. Rank at most r is closed because all minors of size r+1 must vanish, and rank at least r is open. Thus each orbit is locally closed, and the finite list of partitions gives a finite stratification by these sets once we know how their closures meet. The next chapter answers that question by deforming just two chains at a time.

# 44. Moving one box into a lower row

A matrix can lose rank in a limit. Apply this observation to every power and one obtains necessary conditions for one nilpotent orbit to lie in the closure of another. We will prove their sufficiency as well. This is a first instance in which an order on combinatorial data describes the geometry of all the boundary strata.

## Two forms of dominance

Say that λ dominates μ when, for every i, the first i rows of λ have total length at least that of the first i rows of μ. Pad the shorter diagram by zeros. Let S(i) be the sum of the first i row lengths of one partition. Put R(j) equal to the rank of the jth power, the sum over all rows of the positive parts of their lengths minus j. We have two formulas

R(j) = max over i of S(i) − ij,    S(i) = min over j of R(j) + ij.

In the maximum stop when all rows longer than j have been included. For the minimum each expression bounds S(i) from above by the first formula. Equality holds when j is the length of row i, with ties contributing zero surplus. For i zero take j at least the longest length. Both optimizations can be restricted to indices from zero to n. Consequently λ dominates μ exactly when the ranks for λ are at least those for μ at every exponent. By the minors argument of Chapter 43 this is necessary for O(μ) to lie in the closure of O(λ).

## The elementary transfer

Pick lengths a and b with a at least b+2. Replace them by a−1 and b+1. After a reordering this moves one box toward the bottom of the diagram. The corresponding kernel gains one exactly for exponents j strictly greater than b and strictly less than a.
-/

def sprTwo (a b j : Nat) := min j a + min j b

/-!

**Proposition 44.1 · Which ranks change?** Under a transfer from a to b as above, the new kernel contribution of the two rows is the old one plus the indicator of b less than j less than a.

**Proof.** Up to exponent b both minima equal j before and after the move. In the middle range only the shorter contribution grows, by one. Starting at a both totals equal the total length. These three cases exhaust the exponents.
-/

theorem sprTransfer (a b j : Nat) (h : b+2 ≤ a) :
    sprTwo (a-1) (b+1) j =
      sprTwo a b j + (if b < j ∧ j < a then 1 else 0) := by
  unfold sprTwo
  split <;> omega

/-!
Every dominance relation factors into such transfers staying among partitions. Suppose λ dominates μ and they differ. Let i be the first differing row. There λ is larger. Find the first later row j at which λ is smaller than μ, which exists by equality of totals. The length at i exceeds the length at j by at least two since μ is decreasing. Move the donor index to the last occurrence of its length. This index still precedes j. The receiving row j is already first among rows of its length, since an earlier equal row would also have been deficient. The modified list is therefore decreasing.

On the affected interval of prefix sums the old excess over μ was at least one, so the new list still dominates μ. Both changed entries are closer to their desired values. Iterating decreases the sum of absolute differences by two at each step and must finish at μ.

**Exercise 44.2 · Room for the move.** At the two differing rows let the lengths of λ be a,b and the target lengths be u,v with a greater than u, u at least v and v greater than b. Check the gap condition and the decrease in total error on these entries.

**Solution.** Each strict inequality contributes at least one. Their combination gives a at least b+2. The donor has excess a minus u, the recipient deficit v minus b. After the move both are reduced by one with neither crossing the target.
-/

theorem sprError (a b u v : Nat) (h : u < a) (k : v ≤ u)
    (l : b < v) : b+2 ≤ a ∧
    (a-u)+(v-b) = (a-1-u)+(v-(b+1))+2 := by
  omega

/-!
## A polynomial curve of matrices

Start at the desired limit with two chains e₁ through e of index a−1, and f₁ through f of index b+1. For a complex parameter z leave every predecessor map unchanged except the last one on the second chain. Send f of index b+1 to f of index b plus z times e of index a−1, interpreting f of index zero as zero. The matrix is strictly triangular in the displayed ordering, so remains nilpotent.

When z is nonzero the vector at the top of the second chain has a nonzero image under power a−1, namely z times e₁. The ath power kills everything. There are at most two chains in Jordan form since the two top vectors generate under repeated application of the endomorphism. Indeed subtracting the appropriate e vector recovers f of index b and all its successors down the chain. Total dimension then forces lengths a and b, omitting the second when b is zero. The curve specializes at zero to the desired two new lengths. Keeping the other chains fixed and composing closure inclusions proves the converse. The closure of O(λ) is precisely the union of O(μ) for dominated μ.

**Lemma 44.3 · Recovering the remaining block.** Given total length a+b, if there are at most two rows, the largest has length at least a and every row has length at most a, then the two lengths with zero padding are a,b.

**Proof.** The two bounds identify the largest length exactly. Subtract it from the total. This includes the case of a single nonempty row.
-/

theorem sprRemainder (a b r s : Nat) (h : r+s = a+b)
    (u : a ≤ r) (v : r ≤ a) : r = a ∧ s = b := by
  omega

/-!

**Exercise 44.4 · Two incomparable orbits.** Compare types (4,1,1) and (3,3) by their first and third kernel dimensions. Can either orbit specialize to the other?

**Solution.** The first kernel has dimension three in the first type and two in the second. At exponent three the dimensions are five and six. Each proposed specialization would decrease one of these kernel dimensions, which is impossible.
-/

theorem sprCrossing :
    sprKernel [3,3] 1 < sprKernel [4,1,1] 1 ∧
    sprKernel [4,1,1] 3 < sprKernel [3,3] 3 := by
  decide

/-!
# 45. Counting the directions of an orbit

An orbit sits inside a vector space of dimension n squared. How many independent first-order motions of a matrix are produced by conjugation? The answer will supply exactly the codimension needed for the decomposition theorem later. In particular the dimensions computed here concern the orbit itself, before taking its closure.

Write a change of basis close to the identity as id + εA with ε squared zero. Its inverse is id − εA. Conjugating x gives x + ε(Ax − xA), so the tangent image consists of commutators with x. Its kernel is the algebra of maps commuting with x. One can also see the dimension from the orbit-stabilizer theorem for algebraic groups. The stabilizer is the invertible locus in that linear space of commuting maps. This nonempty open set is smooth, irreducible and connected. The orbit is the smooth homogeneous space of dimension n squared minus the dimension of the commuting algebra. In particular the tangent image computed by differentiation has the full dimension of the orbit.

## Maps between chains

View a nilpotent endomorphism as multiplication by t on a module for the polynomial ring. A chain of length a is the cyclic module with generator killed by the ath power of t, with no other independent relations. A commuting map from this chain to a chain of length b is specified by the image of the generator. That image must be killed by the ath power, so there are min(a,b) free coordinates. Conversely every such image works. Extend by applying successive powers of t to it.

On a sum of chains take all ordered pairs of rows, including a row paired with itself, and sum these minima. For a fixed ordered pair the minimum counts columns meeting both rows. Counting by columns first gives the same sum as the sum of the squares of the column heights. Denote it by c(λ). Thus the dimension of O(λ) is n² − c(λ).

The next definitions compute the ordered-pair sum by recursion. Appending a longer chain provides a convenient test of the formula.
-/

def sprPairs : List Nat → List Nat → Nat
  | [], _ => 0
  | r :: rs, ss => sprKernel ss r + sprPairs rs ss

/-!

**Lemma 45.1 · Adding a target chain.** Appending a new chain at the front of the target list adds the kernel count of the source list at the new length to the ordered-pair sum.

**Proof.** For each source row r the additional target contributes the minimum of r and the new length. The kernel count uses the minimum in the opposite order. Symmetry of the minimum identifies these terms. Sum inductively over the source rows.
-/

theorem sprTarget (rs ss : List Nat) (b : Nat) :
    sprPairs rs (b :: ss) = sprKernel rs b + sprPairs rs ss := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sprPairs, sprKernel, ih]
    omega

/-!

**Proposition 45.2 · Enlarging the centralizer.** When a block of length b is added, the commuting dimension grows by b plus twice the old kernel dimension at b.

**Proof.** The new diagonal pair contributes b. New source against old target contributes the old kernel count at b. For the other direction apply the preceding lemma. These three sets of pairs are disjoint.
-/

theorem sprEnlarge (rs : List Nat) (b : Nat) :
    sprPairs (b :: rs) (b :: rs) =
      sprPairs rs rs + b + 2 * sprKernel rs b := by
  rw [sprPairs, sprKernel, sprTarget]
  omega

/-!
## Half a codimension

Put d(λ) equal to the sum of the numbers of boxes strictly above each box in its column. A column of height h contributes h(h−1)/2. Equivalently row i contributes its length times i−1. Counting equal and unequal pairs in each column gives c(λ) = n + 2d(λ). Each orbit therefore has even dimension n(n−1) − 2d(λ). Chapter 44 shows that the one-row orbit is dense in N since it dominates every partition. It has dimension n(n−1), so d(λ) is half the codimension of O(λ) inside N.

-/

def sprTriangle : Nat → Nat
  | 0 => 0
  | h+1 => sprTriangle h + h

/-!

**Exercise 45.3 · A recurrence for pairs of boxes.** Define the triangular number recursively by adding h when the column height increases from h to h+1. Derive the ordered-pair identity h² = h plus twice the triangular number.

**Solution.** At height zero there are no pairs. A new box introduces one diagonal pair and h pairs in each of the two orders with old boxes. The recursion accounts for exactly this increment.
-/

theorem sprSquare (h : Nat) :
    h*h = h + 2*sprTriangle h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [sprTriangle, Nat.succ_mul, Nat.mul_succ]
    omega

/-!

**Exercise 45.4 · Equal dimensions can hide distinct orbits.** Compute the commuting dimensions for the incomparable partitions from Exercise 44.4 and determine their common orbit dimension.

**Solution.** The columns have heights three, one, one, one in the first diagram and two, two, two in the other. Their squared sums both give twelve, confirmed by the ordered-pair count. The ambient dimension is thirty-six, leaving twenty-four. Equality of dimensions alone could not identify these orbits.
-/

theorem sprEqualSize :
    sprPairs [4,1,1] [4,1,1] = 12 ∧
    sprPairs [3,3] [3,3] = 12 ∧ (6:Nat)^2 - 12 = 24 := by
  decide

/-!
# 46. Why the cotangent bundle contains nilpotent matrices

A complete flag F in V has subspaces Fᵢ of dimensions i, from zero up to V, each contained in the next. Write B for the variety of these flags in this part of the book, and B(F) for the stabilizer of a particular one. Its Lie algebra b(F) consists of the endomorphisms preserving every subspace of F. In an adapted basis these are upper triangular matrices. The map from G to B sending g to gF identifies the tangent space at F with the quotient of g by b(F), by differentiation of the transitive action.

## The trace pairing

Pair two endomorphisms x and A by tr(xA). In an adapted basis the matrix unit with its one in row i and column j pairs with x by extracting the entry in row j and column i. Thus the pairing is nondegenerate. Conjugating both arguments preserves it by cyclicity of the trace. A linear functional on the quotient g modulo b(F) is therefore given by an x pairing to zero with all of b(F). Testing the matrix units with i at most j kills the entries of x on and below the diagonal. What remains is strictly upper triangular.

In intrinsic terms this says x takes Fᵢ into Fᵢ₋₁ for every positive i. Such an x will be called lowering for F. The total cotangent bundle is identified with the space of pairs (F,x) satisfying these lowering conditions. This identification is algebraic because it is induced by the invariant pairing on the trivial bundle of matrices and the subbundle of stabilizer algebras. Locally one can choose a basis adapted to the universal flag and use the same coordinate calculation in each fiber.

In coordinates, the following test uses functions on index pairs. It works for arbitrary size and entries in any type with a specified zero. We only need a linear structure to derive the test from the trace pairing.
-/

def sprLower {n : Nat} (x : Fin n → Fin n → Int) :=
  ∀ i j, j ≤ i → x i j = 0

def sprAnnihilates {n : Nat} (x : Fin n → Fin n → Int) :=
  ∀ i j, i ≤ j → x j i = 0

/-!

**Lemma 46.1 · Reversed indices.** A matrix passes every transposed entry test for upper triangular units exactly when it is strictly upper triangular.

**Proof.** To test an entry on or below the diagonal, choose the upper triangular unit with the row and column exchanged. The reverse implication uses the same exchange. No diagonal entry escapes since the inequality permits equality.
-/

theorem sprTraceCriterion {n : Nat} (x : Fin n → Fin n → Int) :
    sprAnnihilates x ↔ sprLower x := by
  constructor
  · intro h i j e
    exact h j i e
  · intro h i j e
    exact h j i e

/-!
To see nilpotence directly, start with a vector in the ith subspace. After k steps its image lies in the subspace of index i minus k, truncated to zero. The key implication only uses membership in a chain of subsets. We give it in this generality, taking a step at index zero to keep a point in the bottom subset.
-/

def sprIter {U : Type} (x : U → U) : Nat → U → U
  | 0, v => v
  | k+1, v => x (sprIter x k v)

/-!

**Theorem 46.2 · Iterating a lowering map.** Suppose x sends every point in level i to level i−1, with subtraction truncated at zero. After k iterations a point starting in level i belongs to level i−k.

**Proof.** The initial statement is exactly the membership assumption. If the claim holds after k steps, apply the lowering property at the current index i−k. Removing one more level agrees with subtracting k+1 at once, even when the bottom has already been reached.
-/

theorem sprDrop {U : Type} (x : U → U) (F : Nat → U → Prop)
    (step : ∀ i v, F i v → F (i-1) (x v))
    (v : U) (i : Nat) (hv : F i v) (k : Nat) :
    F (i-k) (sprIter x k v) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have h := step (i-k) _ ih
    rw [Nat.sub_sub] at h
    exact h

/-!

**Exercise 46.3 · A uniform exponent.** Assume the bottom consists only of a point z and all inputs lie in level n. Prove that the nth iterate is constant at z.

**Solution.** Apply the preceding result with both indices equal to n. The terminal index is zero, and its membership condition forces equality with z. In the flag application z is the zero vector. One extends the finite flag above index n by repeating V.
-/

theorem sprVanish {U : Type} (x : U → U) (F : Nat → U → Prop)
    (n : Nat) (z : U) (top : ∀ v, F n v)
    (bot : ∀ v, F 0 v → v = z)
    (step : ∀ i v, F i v → F (i-1) (x v)) (v : U) :
    sprIter x n v = z := by
  apply bot
  simpa only [Nat.sub_self] using sprDrop x F step v n (top v) n

/-!
## The dimension check

Put m = n(n−1)/2, the number of matrix entries strictly above the diagonal. The tangent space at a flag also has dimension m since it is represented by the strictly lower triangular positions. The total cotangent bundle thus has dimension 2m, the same as N. The coincidence is necessary for the birational map we will construct.

**Exercise 46.4 · A dimension ledger.** If m is the triangular number at n, check that the two equal halves plus n diagonal entries account for all matrix coefficients.

**Solution.** One half contains a position for each unordered pair of distinct indices. Each such pair contributes once to both halves. The identity for a single column in Chapter 45 counts precisely these ordered pairs together with the diagonal.
-/

theorem sprHalf (n : Nat) :
    sprTriangle n + sprTriangle n + n = n*n := by
  have h := sprSquare n
  omega

/-!
# 47. The matrix recovered by the moment map

There are two ways to remove the flag from a cotangent vector. One is immediate from the description by pairs. Simply send (F,x) to x. The other asks how a covector responds when a change of basis starts to move the flag. We will see why these answers coincide and why the first construction is intrinsic.

## An infinitesimal test

For A in g let A on B denote the vector field obtained by differentiating exp(tA) acting on flags at t = 0. For a covector ξ over F set μ(F,ξ)(A) equal to the evaluation of ξ on that tangent vector. This is a linear functional of A. The tangent vector is the coset of A modulo b(F), hence for the lowering matrix x representing ξ the answer is tr(xA). Under the trace pairing μ is exactly the projection to x. Testing every infinitesimal motion determines x, even when the flag itself cannot be recovered from x.

If g₀ acts on the pair, the response at A becomes tr(g₀ x g₀⁻¹ A) = tr(x g₀⁻¹ A g₀). This is equivariance for the coadjoint action. The algebraic core of the calculation needs only a cyclic function on products.
-/

structure SprTrace (M S : Type) where
  mul : M → M → M
  tr : M → S
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  cycle : ∀ a b, tr (mul a b) = tr (mul b a)

/-!

**Lemma 47.1 · Moving the observer.** For any cyclic function on an associative product, testing gxh against A gives the same value as testing x against hAg. No inverse relation is required for this identity.

**Proof.** Reassociate the four factors so that g stands alone at the front. Move it to the back by cyclicity and regroup the other three factors beside x. Taking h equal to the inverse of g gives the change-of-basis formula.
-/

theorem sprRotate {M S : Type} (d : SprTrace M S) (g x h A : M) :
    d.tr (d.mul (d.mul (d.mul g x) h) A) =
      d.tr (d.mul x (d.mul (d.mul h A) g)) := by
  rw [d.assoc, d.assoc g x, d.cycle g, d.assoc]

/-!
## The sign of the symplectic form

Let p be the bundle projection. The tautological one-form θ evaluates a tangent vector u at (F,ξ) by applying ξ to the image of u under the derivative of p. Take the symplectic form Ω to be −dθ. In coordinates q on the base and dual coordinates pᵢ on the fibers we have θ equal to the sum of pᵢ dqᵢ and Ω equal to the sum of dqᵢ wedged with dpᵢ. This is nondegenerate as each pair of coordinate directions supplies an invertible two by two alternating block.

The cotangent lift of the group action preserves θ. Indeed its base derivative acts on the projected vector, while the covector transforms by the dual of the inverse derivative. They cancel in the pairing. Write A lift for the lifted field. For this field the Lie derivative of θ therefore vanishes. Cartan's identity gives

ι(A lift)Ω = d(ι(A lift)θ) = d μ(A).

Here μ(A) is the function evaluating the moment map on A. This is the Hamiltonian convention used below. A convention using dθ for the symplectic form would need a corresponding change of sign.

Test the equation in one coordinate pair. A tangent vector with components a,b has contraction a dp − b dq. Evaluating on c,d gives ad − bc. The next calculation retains integral coefficients, enough to check both signs and the nondegeneracy test.
-/

def sprArea (u v : Int × Int) := u.1*v.2 - u.2*v.1

/-!

**Proposition 47.2 · A nondegenerate block.** If the alternating form on u against every integral coordinate pair vanishes, u is zero.

**Proof.** Evaluate on the first coordinate vector to obtain the negative of the second coordinate of u. Evaluating on the second returns its first coordinate. Both must vanish.
-/

theorem sprAreaTest (u : Int × Int)
    (h : ∀ v, sprArea u v = 0) : u = (0,0) := by
  have a₁ := h (1,0)
  have a₂ := h (0,1)
  simp [sprArea] at a₁ a₂
  exact Prod.ext a₂ a₁

/-!

**Exercise 47.3 · A lifted dilation.** The infinitesimal dilation of the base coordinate q lifts to (q,−p). The response function is qp. Verify that contraction with the lifted field on the test vector (c,d) gives the differential pc + qd of this function.

**Solution.** Substitute the two coordinates in the alternating block. Its second term subtracts the negative product of p and c, giving the required sum. This sign records the inverse action on the cotangent coordinate.
-/

theorem sprDilation (q p c₁ d : Int) :
    sprArea (q,-p) (c₁,d) = p*c₁ + q*d := by
  simp only [sprArea, Int.neg_mul, Int.sub_neg]
  exact Int.add_comm _ _

/-!

**Exercise 47.4 · An invisible infinitesimal motion.** A scalar change of basis fixes every flag, hence its infinitesimal response is zero. Check directly on two by two upper triangular matrices that the trace pairing with a strictly upper triangular matrix vanishes.

**Solution.** The first diagonal entry of the product can only use the zero first diagonal entry of the lowering matrix or the zero lower-left entry of the upper triangular test. The second row of the lowering matrix vanishes. Their diagonal sum is therefore zero. This verifies more than the scalar test in this chart.
-/

theorem sprBorelTest (u a₁ b₁ d : Int) :
    (0*a₁ + u*0) + (0*b₁ + 0*d) = 0 := by
  simp

/-!
# 48. Resolving the cone by remembering a flag

The moment map of Chapter 47 has image in N, since a lowering endomorphism is nilpotent. Denote its corestriction by π from the cotangent bundle Y of B to N. For x in N let Bₓ be the fiber. We will prove that π is a proper birational map with smooth source. These conditions are the meaning of a resolution here.

**Figure 48 · The Springer space.** A pair of a nilpotent matrix and a flag it lowers can be projected either to the matrix or to the flag. The two fibers answer different questions.

## Existence, properness and uniqueness on an open set

A nilpotent endomorphism admits a lowering flag. Take its chains in any order and within each chain place the predecessor before its preimage. The spans of initial segments give a complete flag with the required property. Conversely a flag stable under x is automatically lowering. Indeed the induced endomorphism of each successive one-dimensional quotient is nilpotent, so is zero. This equivalence concerns points, and we will use reduced fibers throughout the geometric calculations.

The incidence conditions defining Y inside B × g are closed. For each i they are the vanishing of the bundle map from the ith universal subspace to the quotient by the preceding subspace, induced by x. The projection is projective since B is projective, so π is proper. The source is a vector bundle over the smooth irreducible flag variety and is therefore smooth and irreducible.

Over the one-block orbit the dimensions of the kernels of the successive powers are precisely 1,2 through n. Every lowering flag has Fᵢ contained in the kernel of the ith power. Equality of dimensions identifies Fᵢ with that kernel. This inverse to π on the dense orbit is regular. On a constant-rank locus a kernel is a subbundle, as solving by an invertible minor shows locally. Thus the kernels define a morphism into the flag variety, proving birationality.

**Lemma 48.1 · The one-block counts.** For a single row of length n the ith kernel count is i for every i at most n.

**Proof.** The count is the smaller of i and n plus the contribution of the empty diagram. The bound selects i.
-/

theorem sprRegularCount (n i : Nat) (h : i ≤ n) :
    sprKernel [n] i = i := by
  simp [sprKernel, Nat.min_eq_left h]

/-!

**Exercise 48.2 · The last possible step.** Suppose the list of positive lengths sums to n and some row has length n. If that row comes first, prove that the list has no remaining rows. Explain why the regular orbit is open when n is positive.

**Solution.** The sum of the remaining lengths is zero. Any first positive entry in the tail contradicts this sum. For the geometric statement the power with exponent n−1 is nonzero exactly when a row has length n. This is an open condition on the entries. For n equal to one the zeroth power is the identity.
-/

theorem sprSingle (n : Nat) (rs : List Nat)
    (total : (n :: rs).sum = n) (pos : ∀ r ∈ rs, 0 < r) :
    rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    have h := pos r (by simp)
    simp only [List.sum_cons] at total
    omega

/-!
## A surface that can be drawn in coordinates

For n equal to two, write a trace-zero matrix with rows (a,b) and (c,−a). Its determinant vanishes exactly when a² + bc = 0. Squaring the matrix gives this same expression times the identity. The cone is a surface singular only at the origin, by the three partial derivatives. A flag is just a line L. The incidence conditions say that the image lies in L and L lies in the kernel.

On the chart L spanned by (1,u), a covector killing L is a multiple of the row (−u,1). Thus x is the outer product of the chosen spanning vector and this row, times a scalar z. Its three coordinates are a = −uz, b = z, c = −u²z. They satisfy the cone equation. To check the identity without depending on a choice of polynomial library, set w equal to uz in the following integral calculation.
-/

def sprChart (u z : Int) := (-(u*z), z, -(u*(u*z)))

/-!

**Proposition 48.3 · Landing on the quadratic cone.** The integral chart coordinates satisfy the quadratic equation at all values of u and z.

**Proof.** The square of the first entry is the product uz times uz. The last two entries contribute its negative by associativity and commutativity of multiplication. These cancel. The polynomial calculation works over the complex numbers as well.
-/

theorem sprConeChart (u z : Int) :
    let p := sprChart u z
    p.1*p.1 + p.2.1*p.2.2 = 0 := by
  simp only [sprChart]
  rw [Int.neg_mul_neg, Int.mul_neg, ← Int.mul_assoc z u,
      Int.mul_comm z u]
  omega

/-!
On the other chart take L spanned by (v,1) and the annihilating row (1,−v). If the scalar is w, the lower-left entry is w. Comparing this entry on the overlap gives v = 1/u and w = −u²z. The differential dv equals −du divided by u². Hence w dv equals z du, precisely the change of coordinates for a cotangent vector. The entire zero section, a projective line, maps to the vertex.

**Exercise 48.4 · Transition without division.** If uv = 1 in the integers and w = −u²z, verify that changing charts back gives −v²w = z. Identify which step would be invalid at the missing chart point.

**Solution.** The two minus signs cancel. Use the two factors vu to reduce the remaining product to z. At a point with u zero there is no inverse coordinate v. The calculation is an identity under the overlap relation, independent of the size of the ring of scalars.
-/

theorem sprChartReturn (u v z w : Int)
    (h : v*u = 1) (e : w = -(u*(u*z))) : -(v*(v*w)) = z := by
  rw [e, Int.mul_neg, Int.mul_neg, Int.neg_neg]
  rw [← Int.mul_assoc v u, h, Int.one_mul,
      ← Int.mul_assoc v u, h, Int.one_mul]

/-!
# 49. Two projective lines in a Springer fiber

A fiber can have several irreducible components even though the total space Y is smooth and irreducible. Consider n equal to three and x of type (2,1). This is the subregular orbit, the largest orbit strictly below the regular one. Write L for the image of x and K for its kernel. Then L is a line inside the plane K, since the square of x vanishes. For a flag consisting of a line D inside a plane H the lowering conditions become

**Figure 49 · Two projective lines.** The families with fixed plane K and fixed line L meet at the flag (L,K). Each drawn oval represents a whole projective line.

D lies in K,    xH lies in D,    L lies in H.

If H = K the middle condition is automatic and D ranges over all lines in K. This gives a projective line C₁. If H differs from K, then xH is nonzero and must be L, so D = L. Conversely fixing D = L permits every plane through L, including K. This gives another projective line C₂, the lines of the quotient V/L. Their only common point is (L,K). Both conditions defining the two pieces are closed, and each piece has points outside the other, so these are the two irreducible components.

## Encoding the incidence restriction

Record by p whether D equals L and by q whether H equals K. With the outer incidence conditions imposed, only the case where both answers are false is excluded. In the next check the predicates can be arbitrary subsets. This permits the same inclusion argument for flags over any field.
-/

def sprAllowed (p q : Prop) := (¬ q → p)

/-!

**Proposition 49.1 · The two branches.** If equality of H with K is decidable, the implication from H different from K to D equal to L is equivalent to membership in the union defined by p or q.

**Proof.** Decide q. If true, the second part of the union holds. Otherwise the implication gives p. In the reverse direction a proof of p suffices, and q is incompatible with the premise of the implication.
-/

theorem sprBranches (p q : Prop) [Decidable q] :
    sprAllowed p q ↔ p ∨ q := by
  constructor
  · intro h
    by_cases e : q
    · exact Or.inr e
    · exact Or.inl (h e)
  · rintro (hp | hq) h
    · exact hp
    · exact False.elim (h hq)

/-!
The two parameters D and H also exhibit the reduced local picture at the common point. Identify the choices D in K with a projective line and the choices H through L with a second projective line. In their product the fiber is the union of the two coordinate rulings through (L,K). Near that point choose affine coordinates u and v vanishing respectively at L and K. The reduced union has equation uv = 0. Its two tangent directions lie in different factors.

**Exercise 49.2 · The local crossing.** Check in the integer coordinate model that the product equation cuts out exactly the two axes. Indicate what property of the scalars matters.

**Solution.** A product in the integers vanishes exactly when one factor vanishes. The same implication holds over the complex numbers. In a ring with nonzero square-zero elements, two such equal coordinates can satisfy the equation without lying on either axis as points over that ring.
-/

theorem sprNode (u v : Int) : u*v = 0 ↔ u = 0 ∨ v = 0 := by
  exact Int.mul_eq_zero

/-!
## Two ways of measuring the fiber

Over a finite field of q elements, each projective line contains q+1 rational points. To see this use the affine chart with one coordinate and add its one point at infinity. The two lines share one point, so the fiber contains 1+2q points. We chose x in Jordan form over that field and both components and their intersection are defined there.

Over the complex numbers filter the fiber by the common point, then the first line, then the union. Each successive difference beyond the point is a complex affine line. Alternatively use Mayer–Vietoris on the union of the two spheres, triangulating with the common point as a vertex. In degree zero the map from the two component cohomologies to that of the common point takes the difference of constants and is onto. Thus there is one global constant and no first cohomology. In degree two we have two independent orientation classes.

**Lemma 49.3 · Gluing constants.** The difference map on integer pairs has kernel the diagonal and attains every integer.

**Proof.** Subtraction gives zero exactly for equal entries. To obtain any prescribed value use that value as the first entry and zero as the second. This computes the integral degree-zero map before extending coefficients.
-/

theorem sprDifference :
    (∀ x y : Int, x-y = 0 ↔ x = y) ∧
    (∀ z : Int, ∃ x y : Int, x-y = z) := by
  constructor
  · intro x y
    omega
  · intro z
    exact ⟨z,0,by simp⟩

/-!

**Exercise 49.4 · A finite field check.** Verify the point count and evaluate it at q equal to two. Compare with the count of all full flags in dimension three over the same field.

**Solution.** Add the two counts and subtract the common point. At q equal to two the result is five. A line is specified by any of the seven nonzero vectors. After choosing it there are three lines in the quotient giving the three possible planes. Thus only five of twenty-one flags are stable under this x.
-/

theorem sprFive :
    (∀ q : Nat, (q+1)+(q+1)-1 = 1+2*q) ∧
    (1+2*2 = (5:Nat) ∧ 7*3 = (21:Nat)) := by
  exact ⟨by intro q; omega, rfl, rfl⟩

/-!
The top cohomology is two dimensional. The Springer group action will make it an irreducible representation of the symmetric group on three letters. A permutation of the two components could never do this. Every permutation representation on two letters has an invariant line of constants. Finding the actual action will require a construction outside this individual fiber.
-/

/-!
# 50. Cutting the fiber by its last hyperplane

We will build an affine paving for Bₓ by induction on n. A paving is a finite filtration by closed subvarieties whose successive differences are affine spaces. The closedness requirement matters when using the long exact sequence for cohomology with compact support. A decomposition into sets with the right cardinalities would be insufficient.

Write λ with r positive parts in decreasing order. In row i choose a top generator uᵢ of a Jordan chain of length λᵢ. Let H be the hyperplane at the penultimate step of a lowering flag. It must contain xV. Conversely any hyperplane containing xV is stable under x, and completing H to a lowering flag amounts to choosing a lowering flag for the restriction of x to H.

Hyperplanes containing xV form the projective space of nonzero linear functionals on V/xV modulo scalar. The residue classes of the r generators are a basis of V/xV. Partition this projective space into cells Uᵢ according to the last nonzero coordinate of the functional. Normalize that coordinate to one. The earlier i−1 coordinates are arbitrary and all later ones vanish. Thus Uᵢ is affine of dimension i−1. The union through Uᵢ is closed, given by vanishing of the coordinates after i.

## Trivializing a family of flags

Over the coordinate functional supported at i, the hyperplane has every chain except that chain i loses its top generator. Denote the resulting partition after sorting by λ(i), omitting a zero if necessary. Consider a general functional of Uᵢ with earlier coordinates aⱼ. For each j less than i replace uⱼ by uⱼ − aⱼ uᵢ and extend along its chain by applying x. Keep all other generators fixed. This defines a map commuting with x, since λⱼ is at least λᵢ. Its inverse adds back the same multiples and is polynomial in the parameters. The map takes the coordinate hyperplane onto the chosen one, since the new earlier generators are killed by the functional, as are xV and all later generators.

Applying these changes of basis to all subspaces of a flag identifies the inverse image of Uᵢ with Uᵢ times the Springer fiber for λ(i). The inverse uses the inverse changes of basis with the same regular parameters. This is an isomorphism of varieties, which lets us control the geometry of every step of the induction.

The following check models the change on two generator coordinates. Let p be the earlier coefficient and q the pivot coefficient. The shear subtracts a times p from q. The target functional has entries a and one.
-/

def sprShear (a : Int) (v : Int × Int) := (v.1,v.2-a*v.1)

/-!

**Lemma 50.1 · A change of pivot.** Evaluation by the new functional after the shear equals the old pivot coordinate. Applying the shear with opposite parameter inverts the operation.

**Proof.** The extra term in the evaluation cancels the subtracted multiple of the first coordinate. For the inverse, the first coordinate never changes and the second gains back precisely the multiple previously removed.
-/

theorem sprShearLaws (a₁ : Int) (v : Int × Int) :
    a₁*(sprShear a₁ v).1 + (sprShear a₁ v).2 = v.2 ∧
    sprShear (-a₁) (sprShear a₁ v) = v := by
  constructor
  · simp only [sprShear]
    omega
  · apply Prod.ext
    · rfl
    · simp only [sprShear, Int.neg_mul]
      omega

/-!

**Exercise 50.2 · The reason for sorting.** Let d applications of x kill the new summand uᵢ. If the old generator is killed by the jth power and d is at most j, verify that the jth power also kills the summand. Is it safe to add a generator from a longer chain?

**Solution.** Once the orbit under x reaches zero it remains there. Write j as d plus an extra number of steps and induct on that number. If the added generator has a longer chain, its jth image can be nonzero. The proposed map on generators would then fail to respect the defining relation on the shorter chain.
-/

theorem sprStillZero {U : Type} (x : U → U) (z v : U)
    (hz : x z = z) (d j : Nat) (h : d ≤ j)
    (e : sprIter x d v = z) : sprIter x j v = z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [← Nat.add_assoc, sprIter, ih, hz]

/-!
## Assembling a closed filtration

Start with the empty diagram, whose flag space is a point. Assume the smaller fibers admit pavings. Pull back the closed filtration of the projective base. Inside a new stratum take Uᵢ times each closed step in the smaller paving, adjoining the whole earlier inverse image. The result is closed in the current inverse image. Its complement is open in the open stratum and hence open in that inverse image. Each successive difference is a product of affine spaces, thus affine. This proves the induction.

**Proposition 50.3 · The complement test.** Given an earlier subset A inside a current set, suppose the complement of A is U and C is a condition on points of U. The complement of the enlarged step A together with the points of U satisfying C is exactly U with C removed.

**Proof.** A point outside the enlarged step must be outside A, so it lies in U. It must then fail C. Conversely any point of U failing C belongs to neither part of the enlarged step.
-/

theorem sprComplement (A U C : Prop) (e : U ↔ ¬ A) :
    ¬ (A ∨ (U ∧ C)) ↔ U ∧ ¬ C := by
  constructor
  · intro h
    have u := e.mpr (fun a => h (Or.inl a))
    exact ⟨u,fun c₁ => h (Or.inr ⟨u,c₁⟩)⟩
  · rintro ⟨u,k⟩ (a₁ | ⟨_,c₁⟩)
    · exact e.mp u a₁
    · exact k c₁

/-!

**Exercise 50.4 · Equal rows, different cells.** For λ = (2,2), identify the two smaller diagrams and verify equality of their kernel counts at every exponent. How are their contributions to a paving distinguished?

**Solution.** Shortening either row gives (2,1) after sorting. Swapping the two row lengths leaves their minima sum unchanged. The two base cells have dimensions zero and one, so the second copy contributes one extra dimension to every cell of the smaller paving.
-/

theorem sprRowSwap (i j k : Nat) :
    sprKernel [i,j] k = sprKernel [j,i] k := by
  simp only [sprKernel, Nat.add_zero]
  exact Nat.add_comm _ _

/-!
# 51. The top cells know standard tableaux

Let P(λ) be the polynomial in u obtained by adding one term u to the power d for every affine cell of dimension d in the preceding paving. The empty partition has polynomial one. Chapter 50 gives a recursion with one summand per positive row,

**Figure 51 · Removing corners.** The shape (2,1) admits two choices. Removing the lower box leaves a row and removing the upper right box leaves a column. Both paths end at one box.

P(λ) = sum over i of u to the power i−1 times P(λ(i)).

A complex affine d-space has compactly supported cohomology of rank one in degree 2d and zero elsewhere. At every stage of the closed filtration the long exact sequence for the open difference and the preceding closed set then gives vanishing in odd degrees and short exact sequences in even degrees, by induction. Ranks add in those sequences. Since Bₓ is projective, compactly supported cohomology equals ordinary cohomology. Thus the coefficient of u to the power d is the Betti number in degree 2d. Odd degrees vanish.

## The largest exponent

Recall d(λ), the number of unordered pairs of boxes in a column, summed over columns. For a row i put k equal to the last index of a row with length λᵢ. Removing a box in row i and sorting has exactly the effect of removing the last box of row k. That column had height k, so d drops by k−1. By induction the largest exponent in the ith summand is

i−1 + d(λ) − (k−1) = d(λ) − (k−i).

It reaches d(λ) exactly when i = k. There is always such an index in a nonempty partition. This proves that the dimension of Bₓ is d(λ), since the largest dimension of a finite stratification is the dimension of the whole variety. It also proves the recursion for the leading coefficient. Keep precisely the removals at actual corners.
-/

def sprCellDim (i d : Nat) := (i-1)+d

/-!

**Proposition 51.1 · The defect of a pivot.** If the positive row index i is at most k, the largest contribution formed from a smaller dimension d lies at most at (k−1)+d. Equality holds exactly when i is k.

**Proof.** Add the same d to the two nonnegative row offsets. Their difference is k−i, and the positivity hypothesis ensures that subtracting one did not identify distinct indices.
-/

theorem sprTopCell (i k d : Nat) (h : 1 ≤ i) (e : i ≤ k) :
    sprCellDim i d ≤ k-1+d ∧
    (sprCellDim i d = k-1+d ↔ i = k) := by
  unfold sprCellDim
  omega

/-!
A standard tableau is a filling by 1 through n increasing across each row and down each column. The largest entry is in a corner, and any standard tableau on the remaining shape extends by placing n in that corner. The leading coefficient thus counts standard tableaux, by the same recursion and initial value one. It counts the top-dimensional irreducible components too. Each top cell is open in its irreducible closure, which must be a component by dimension. Two disjoint such cells cannot be dense in the same irreducible variety. Every component of maximal dimension contains a dense cell by finiteness of the paving.

## Worked counts

Write a small polynomial as its list of coefficients in ascending powers, dropping trailing zeros. Adding a shifted copy to a list can be handled by padding missing coefficients with zero. We need only a shift by one for the two-row shapes below.
-/

def sprPolyAdd : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | a₁ :: p, b₁ :: q => (a₁+b₁) :: sprPolyAdd p q

def sprDoubleRow (p q : List Nat) :=
  sprPolyAdd p (0 :: q)

/-!

**Example 51.2 · Recovering the two lines.** The recursion for (2,1) takes smaller polynomials 1+u and 1 to 1+2u. Applying the equal-row recurrence to that result gives 1+3u+2u² for (2,2).

**Proof.** For (2,1) the first removal leaves (1,1), the complete flag of a plane. The second leaves (2), a point. For (2,2) both removals leave (2,1). Add the unshifted and shifted coefficient lists in each case.
-/

theorem sprTwoRows :
    let p := sprDoubleRow [1,1] [1]
    p = [1,2] ∧ sprDoubleRow p p = [1,3,2] := by
  decide

/-!

**Exercise 51.3 · The hook with one short row.** Show that if the polynomial of (a−1,1) is 1+(a−1)u with a at least two, then the polynomial of (a,1) is 1+au. Determine the initial value for this induction.

**Solution.** Removing from the last row leaves a single chain and contributes one shifted point. Adding that point to the coefficient of u increases it by one. At a equal to one the fiber is the whole flag variety of a plane, with polynomial 1+u.
-/

theorem sprHookStep (a₁ : Nat) (h : 2 ≤ a₁) :
    sprDoubleRow [1,a₁-1] [1] = [1,a₁] := by
  change [1,a₁-1+1] = [1,a₁]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a₁)]

/-!

**Exercise 51.4 · The number of all cells.** Prove that the sum of coefficients of the two-row recurrence is the sum of the two input sums. Why need this count differ from the number of tableaux?

**Solution.** Adding coefficient lists adds their totals, by induction on the two lists. Inserting a leading zero has no effect. The totals remember removals from all rows, including those tied with a later row. Standard tableaux count only choices that are top-dimensional at every stage. For (2,2) the total is six and the leading coefficient two.
-/

theorem sprPolyTotal (p q : List Nat) :
    (sprDoubleRow p q).sum = p.sum + q.sum := by
  have h : ∀ a₁ b₁ : List Nat,
      (sprPolyAdd a₁ b₁).sum = a₁.sum + b₁.sum := by
    intro a₁
    induction a₁ with
    | nil => intro b₁; simp [sprPolyAdd]
    | cons x xs ih =>
      intro b₁
      cases b₁ with
      | nil => simp [sprPolyAdd]
      | cons y ys =>
        simp only [sprPolyAdd, List.sum_cons, ih]
        omega
  simp [sprDoubleRow, h]

/-!
# 52. A map exactly at the semismall bound

Why was the fiber dimension half a codimension? The calculation combines two different counts on the same columns of a diagram. Centralizer entries count ordered pairs including repeated boxes. The induction on hyperplanes counts choices of an earlier row above a given box. The passage from ordered pairs to a diagonal and two orders of distinct pairs creates the factor two.

Let D = n(n−1), the dimension of N and of Y. Over O(λ) the fiber dimension is d(λ) by Chapter 51 and the orbit dimension is D − 2d(λ) by Chapter 45. For a proper map from a smooth D-dimensional source, the semismall bound over a stratum of dimension s requires twice the fiber dimension to be at most D−s. A stratum attaining equality is relevant. Here every orbit is relevant.

The stratified calculations are legitimate on each orbit. The restriction of the map over an orbit G/H is the bundle associated to the stabilizer H acting on a single fiber, by equivariance. Local analytic sections of the homogeneous space projection give local trivializations. One may take a smooth constructible refinement if required in a sheaf statement. A piece of smaller dimension inside an orbit then satisfies a strict inequality.
-/

def sprRelevant (D s d : Nat) := s + 2*d = D

/-!

**Theorem 52.1 · Matching the two counts.** Suppose the ambient dimension is n², the orbit dimension s plus its centralizer dimension c equals n², and c = n+2d. Then the stratum is relevant for a map of dimension n²−n.

**Proof.** Substitute the column pair count for c. Rearrange to expose an added n on the left and cancel it against the subtraction on the right. The equation already ensures the natural subtraction is exact.
-/

theorem sprEquality (n s₁ c₁ d : Nat)
    (orbit : s₁+c₁ = n*n) (pairs : c₁ = n+2*d) :
    sprRelevant (n*n-n) s₁ d := by
  unfold sprRelevant
  omega

/-!

**Exercise 52.2 · A refinement cannot create a second equality.** Replace a relevant stratum by a smooth piece of strictly smaller dimension, keeping fiber dimension unchanged. Prove the semismall bound becomes strict.

**Solution.** The new sum of the stratum dimension and twice the fiber dimension decreases strictly. The old sum was the source dimension.
-/

theorem sprRefine (D s₁ r d : Nat)
    (e : sprRelevant D s₁ d) (h : r < s₁) :
    r+2*d < D := by
  unfold sprRelevant at e
  omega

/-!
## An application of the decomposition theorem

Take the shifted direct image K = Rπ∗ Q on Y shifted by D, viewed on N. In this notation the shift is applied to the constant sheaf before or after pushforward with the same result. Proper base change gives stalk cohomology in degree j equal to the cohomology of Bₓ in degree j+D. Since the fiber has complex dimension d, this is zero for j+D greater than 2d. The bound gives j at most −s whenever the stalk is nonzero. Duality on the smooth source and proper direct image make K self-dual. These two observations give the perverse support and cosupport conditions.

By the semismall decomposition theorem over the rationals, K is the direct sum of the intersection complexes of the orbit closures with local systems given on the orbits by the top fiber cohomology. Here IC is normalized to restrict to the given local system shifted by the dimension of its orbit. This use of the theorem requires projectivity and the smooth source verified in Chapter 48. A direct sum decomposition over the integers would require further intersection-form information.

Because the centralizer in G is connected, its action on the cohomology of the fiber is trivial. A path from a stabilizer element to the identity induces a homotopy of self-maps. In the associated bundle description the resulting cohomology local systems are therefore constant. Thus the multiplicity of the IC complex for λ is the number of standard tableaux of shape λ. We have yet to explain why its multiplicity space should carry a symmetric group action.

**Proposition 52.3 · The degree that survives.** For a relevant stratum the stalk shift sends degree −s to degree 2d. Every larger stalk degree lands strictly above the fiber range.

**Proof.** Write D as s+2d and subtract s after converting to signed degrees. Translation by D preserves the strict order of integers.
-/

theorem sprStalkDegree (D s₁ d : Nat) (e : sprRelevant D s₁ d) :
    -(s₁ : Int)+D = 2*(d : Int) ∧
    ∀ j : Int, -(s₁ : Int) < j → 2*(d : Int) < j+D := by
  unfold sprRelevant at e
  constructor
  · omega
  · intro j h
    omega

/-!

**Exercise 52.4 · Dimension three in full.** For n equal to three verify the relevance equations for the regular, subregular and zero orbits. Compute the sum of the squares of the three IC multiplicities.

**Solution.** The orbit dimensions are six, four and zero. The fiber dimensions are zero, one and three. The two extremal shapes admit one standard tableau each, and the middle shape admits two. The sum of their squares is six, foreshadowing a six-dimensional endomorphism algebra.
-/

theorem sprThreeStrata :
    sprRelevant 6 6 0 ∧ sprRelevant 6 4 1 ∧
    sprRelevant 6 0 3 ∧ (1:Nat)^2 + 2^2 + 1^2 = 6 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-!
# 53. Letting the eigenvalues separate

Outside the nilpotent cone a stable flag need no longer be lowering. Replace Y by the space Yg of pairs (F,x) where x preserves F, allowing every x in g. Projection to the matrix is the Grothendieck simultaneous resolution p. It is proper by the same incidence argument as before. Projection to B now has fibers the stabilizer algebras b(F), so Yg is a smooth vector bundle of total dimension m + (m+n) = n². The extra n parameters are the induced scalars on the successive quotients of the flag.

The list of these scalars is a morphism to the space of ordered n-tuples of complex numbers. Forgetting their order gives exactly the coefficients of the characteristic polynomial, since x is triangular in an adapted basis. At the all-zero tuple the imposed condition is that x be lowering. Thus the original resolution occurs inside a family in which the eigenvalues can move separately.

## How many flags lie over a matrix?

For a matrix with distinct eigenvalues every invariant subspace is a sum of eigenlines. Indeed the projection onto each line is a polynomial in x by Lagrange interpolation. Such a projection preserves every invariant subspace. A stable complete flag therefore amounts to an ordering of the n eigenlines. Over this regular semisimple open set U, p is an n factorial sheeted covering. Locally the distinct roots vary analytically by the implicit function theorem, and the projection polynomials give analytic eigenlines, furnishing the local sheets.

More generally let x have r distinct eigenvalues, with generalized eigenspaces of dimensions n₁ through nᵣ. The projections to these spaces are again polynomials in x, this time by the Chinese remainder theorem for the relatively prime powers of the linear factors. A stable flag is an interleaving of stable complete flags on the generalized eigenspaces. At each step exactly one summand grows. On that summand subtract its eigenvalue times the identity. Stability then becomes the lowering flag condition for the resulting nilpotent part.

For a fixed word of summand choices, direct sum of the prescribed flag steps is an algebraic map from the product of the smaller fibers to the whole fiber. Its inverse intersects the flag with the generalized eigenspaces, a regular operation where intersection dimensions are fixed. These words define disjoint closed pieces, since their parameter spaces are projective. Thus the dimension of the fiber is the sum of the smaller dimensions dᵢ. The number of words matters for the number of components, though it contributes nothing to dimension.

Here is an independent recurrence for the two-summand interleavings. It counts the empty choice just once.
-/

def sprShuffle : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | i+1, j+1 => sprShuffle i (j+1) + sprShuffle (i+1) j

/-!

**Lemma 53.1 · The first letter.** For two positive multiplicities the number of interleavings in the recurrence is the sum of the numbers after using a letter of the first or the second kind. With zero copies of the second kind there is one possibility.

**Proof.** The two first letters give disjoint cases and deleting that letter leaves the indicated smaller word. When only the first kind is available every entry is forced. The recurrence implements these choices, including the empty word.
-/

theorem sprFirstLetter (i j : Nat) :
    sprShuffle (i+1) (j+1) =
      sprShuffle i (j+1) + sprShuffle (i+1) j ∧
    sprShuffle i 0 = 1 := by
  constructor
  · rw [sprShuffle]
  · cases i <;> rw [sprShuffle]

/-!

**Exercise 53.2 · Collision of two eigenvalues.** Suppose a matrix on a space of dimension four has two generalized eigenspaces of dimension two. Count their possible words and compare with the distinct-eigenvalue count. What if each part has a single Jordan block?

**Solution.** There are six ways of choosing two of the four positions for the first summand, also obtained from the recurrence. The distinct-eigenvalue count is twenty-four. If each part has a single block the two smaller flags are unique, giving precisely six points in the reduced fiber.
-/

theorem sprCollision :
    sprShuffle 2 2 = 6 ∧ (4:Nat)*3*2*1 = 24 := by
  simp [sprShuffle]

/-!
## The strict bound for p

Fix the partition on each generalized eigenspace and allow the r eigenvalues to vary distinctly. The commuting dimension c is the sum of the smaller commuting dimensions, because a commuting operator preserves each generalized eigenspace. Thus c = n + 2d where d is the fiber dimension. Each orbit has dimension n²−c, and varying eigenvalues adds r dimensions. One can work over ordered distinct tuples, where the centralizer of a fixed block display is independent of those values. Removing a finite ambiguity of order does not affect dimension.

The resulting stratum has codimension c−r = 2d + (n−r) in g. This is strictly larger than twice the fiber dimension except on U. Therefore p is small. We use the convention allowing a generically finite map with several sheets. In particular p need not be birational onto g.

**Proposition 53.3 · Measuring strictness.** If c = n+2d and r is strictly less than n, then c−r exceeds twice d by exactly n−r.

**Proof.** Regroup the summands in c and subtract r from n, which is permitted by the stated inequality. The remaining difference is positive.
-/

theorem sprSmall (c₁ n d r : Nat) (h : c₁ = n+2*d) (k : r < n) :
    c₁-r = 2*d+(n-r) ∧ 2*d < c₁-r := by
  omega

/-!

**Exercise 53.4 · Returning to the nilpotent cone.** For a fixed nilpotent orbit compare its codimension in g to its codimension in N. Why can smallness become equality after restriction?

**Solution.** The nilpotent cone itself has codimension n. The orbit has codimension n+2d in g and twice d in N. Passing to the smaller target removes exactly the excess n with no change in fiber dimension.
-/

theorem sprRestrict (D n s₁ d : Nat) (h : s₁ + 2*d = D) :
    D+n-s₁ = n+2*d ∧ D-s₁ = 2*d := by
  omega

/-!
# 54. Two actions on an ordering

Over U the simultaneous resolution has turned into a covering by orderings. We need to keep track of two commuting operations. One starts with a loop of matrices and continues each eigenline along the loop. The other simply permutes the positions in an ordered list. Only the second operation gives automorphisms of the covering over every point at once.

## Labels versus positions

Choose one reference ordering over a fixed matrix. Represent another ordering by a bijection w from positions to labels. A loop permutes the labels by some σ, sending w to σ after w. Rearranging the positions by τ sends w to w after τ. These operations commute by associativity. For a left action on the set of orderings use w after the inverse of τ. On functions on orderings use pullback by the inverse action. This last convention ensures the operators on functions also multiply in the order of a left action.

Every permutation of the labels is realized by a loop. At a diagonal base point choose distinct real eigenvalues in increasing order. For two adjacent ones move them around a half-circle about their midpoint, keeping the others fixed. They exchange without collision. The resulting diagonal path ends at the original diagonal matrix conjugated by the corresponding transposition matrix. Simultaneously conjugate the path by a continuous path of invertible matrices from the identity to that transposition. Such a path exists since the complex general linear group is connected, or by rotating the eigenvalue −1 of the transposition to 1 in reverse. The resulting matrix path is a loop. Its continued eigenlines exchange the two labels. Adjacent transpositions generate the whole symmetric group.

We check the commuting operations on arbitrary functions between sets. Bijectivity is needed to speak of orderings and inverses, but the interchange itself is more general.
-/

def sprOnLabels {P L : Type} (s₁ : L → L) (w : P → L) := s₁ ∘ w

def sprOnPlaces {P L : Type} (t₁ : P → P) (w : P → L) := w ∘ t₁

/-!

**Theorem 54.1 · Independent actions.** Changing the labels of a list and changing its positions in either order produce exactly the same list.

**Proof.** At position i both operations first compute the new position, then read the old list, then change the label. Equality at each position proves function equality.
-/

theorem sprInterchange {P L : Type} (f : L → L) (g : P → P)
    (w : P → L) :
    sprOnLabels f (sprOnPlaces g w) =
    sprOnPlaces g (sprOnLabels f w) := by
  funext i
  rfl

/-!

**Exercise 54.2 · Which product is reversed?** Compute the result of changing the positions by g and then by h. Which composite of positions does it use?

**Solution.** To read the resulting list at i, first apply h to i, then g and finally read w. Thus the right multiplier is g after h. This explains the inversion in the definition of a left action.
-/

theorem sprRightOrder {P L : Type} (g h : P → P) (w : P → L) :
    sprOnPlaces h (sprOnPlaces g w) = sprOnPlaces (g ∘ h) w := by
  rfl

/-!
## The full commutant of the local system

Let W be the symmetric group and take the vector space with basis the points of a fiber. The monodromy representation is the left regular action after our choice of reference ordering. An endomorphism A commuting with every left translation is determined by the image of the basis vector at the identity. Indeed A of the vector at w is the left translate by w of that single image. Conversely arbitrary right translations commute with left translations and their images of the identity basis vector run through a basis. They form a basis of the commutant. Index right translations by inverses for the algebra isomorphism with the group algebra rather than its opposite.

The following equivariance argument isolates the determination by one vector. Think of f and g as the restrictions of two candidate endomorphisms to the orbit of a basis vector.

**Lemma 54.3 · A value at one point determines the rest.** Suppose every point of a set is obtained by a movement of one point z. If two maps intertwine all movements with the same operators on their target and agree at z, they agree everywhere.

**Proof.** For an arbitrary input choose a movement that carries z to it. The two equivariance equations reduce the comparison to applying a single target operator to the given equality at z.
-/

theorem sprAtOne {W U V : Type} (m : W → U → U) (r : W → V → V)
    (z : U) (orbit : ∀ u, ∃ w, m w z = u) (f g : U → V)
    (hf : ∀ w u, f (m w u) = r w (f u))
    (hg : ∀ w u, g (m w u) = r w (g u)) (e : f z = g z) :
    f = g := by
  funext u
  obtain ⟨w,hw⟩ := orbit u
  rw [← hw, hf, hg, e]

/-!

**Exercise 54.4 · The two-sheet matrix.** Find all integral two by two matrices commuting with the exchange of the two coordinates. Interpret the two parameters in the regular representation of the group of order two.

**Solution.** Applying the exchange to the left swaps the two rows, while applying it to the right swaps the two columns. Equality identifies the two diagonal entries and the two off-diagonal entries. Thus one obtains a linear combination of the identity and the swap. The four entries below are listed in row order.
-/

theorem sprCommuteSwap (a₁ b₁ c₁ d : Int) :
    ((c₁,d,a₁,b₁) = (b₁,a₁,d,c₁)) ↔
      a₁ = d ∧ b₁ = c₁ := by
  simp only [Prod.mk.injEq]
  omega

/-!
# 55. How the symmetric group reaches the nilpotent cone

A loop in the regular semisimple open set cannot be based at a nilpotent matrix when n exceeds one. To act on the cohomology of a Springer fiber, the symmetric group must cross the discriminant. The extension is made at the level of sheaves. The fibers themselves need no geometric action by permutations.

## Extension and restriction

Let L on U be the local system of functions on the sheets of p. The local picture gives it rank n factorial. The shifted direct image M of the constant sheaf under p, with shift n², is the intermediate extension of L shifted by n² from U. This is the small map theorem, applied using Chapter 53. By full faithfulness of intermediate extension on perverse sheaves from the open set, every endomorphism of L extends uniquely to M. In particular the relations among the operators of Chapter 54 extend. One can also see uniqueness directly. The image of a difference of two extensions would be supported on the boundary, contradicting the absence of perverse subobjects there.

Write i for the inclusion of N in g. The inverse image of N under p has underlying topological space the lowering incidence variety Y, since stability is lowering at every nilpotent point. This identification suffices for constructible sheaves on complex points even if a scheme-theoretic fiber carries extra nilpotents. Proper base change identifies the restriction of M, shifted by −n, with the Springer sheaf K of Chapter 52. The shift corrects n² to n²−n. Applying restriction and this shift to the extended endomorphisms gives a group action on K.

**Lemma 55.1 · The two shifts.** In signed cohomological degree j the corrected Grothendieck shift gives the same ordinary degree as the Springer shift.

**Proof.** Add the shifts in their order of application. Subtracting n after adding n squared gives the same integer as adding their difference. This is independent of whether j is positive.
-/

theorem sprShift (j n : Int) :
    j-n+n*n = j+(n*n-n) := by
  omega

/-!
To formalize the relation argument, model restriction by an injective function on two sets of endomorphisms preserving composition. We use this injectivity only for restriction from the intermediate extension to the dense open set. Restriction in the other direction of the diagram, from all of g to N, requires functoriality but no injectivity.
-/

structure SprLift (E F : Type) where
  comp : E → E → E
  prod : F → F → F
  read : E → F
  faithful : ∀ a₁ b₁, read a₁ = read b₁ → a₁ = b₁
  mult : ∀ a₁ b₁, read (comp a₁ b₁) = prod (read a₁) (read b₁)

/-!

**Proposition 55.2 · Relations extend uniquely.** If the restrictions of three endomorphisms satisfy a product equation, the corresponding equation holds before restriction in the faithful model.

**Proof.** Apply injectivity. Compatibility with products converts the required equality of restrictions to the given equation.
-/

theorem sprExtendLaw {E F : Type} (d : SprLift E F) (x y z : E)
    (h : d.prod (d.read x) (d.read y) = d.read z) :
    d.comp x y = z := by
  apply d.faithful
  rw [d.mult, h]

/-!

**Exercise 55.3 · The longer braid.** Prove the same assertion for a braid equation between the restrictions of two chosen generators. Spell out the placements of parentheses.

**Solution.** Choose the product of the first two factors first on each side. Apply injectivity and use product compatibility for each of the two nested products on both sides. No change in associativity is needed.
-/

theorem sprExtendBraid {E F : Type} (d : SprLift E F) (x y : E)
    (h : d.prod (d.prod (d.read x) (d.read y)) (d.read x) =
         d.prod (d.prod (d.read y) (d.read x)) (d.read y)) :
    d.comp (d.comp x y) x = d.comp (d.comp y x) y := by
  apply d.faithful
  simp only [d.mult, h]

/-!
## Normalizing the action

On a regular nilpotent the fiber is one point. Which one-dimensional representation acts on it? The inclusion of constant functions into L is invariant under the group. It extends from the constant perverse sheaf on g to M. Concretely this map is induced by pullback of constants along p, since both maps coincide on U and extensions are unique. At a regular nilpotent it sends the constant one to the generator of the cohomology of the point, hence the action there is trivial.

There is another construction using Fourier transform of sheaves. The comparison theorem of Achar, Henderson, Juteau and Riche identifies the difference between the two Weyl group actions as a sign twist. Throughout these chapters we keep the restriction normalization. Under it the zero orbit will give the sign representation on top cohomology.

**Exercise 55.4 · Fixed constants.** Suppose a map f from a space of constant sections onto a target is fixed after composition with a given operator. Show that this operator fixes every target element.

**Solution.** For any target element lift it through f. Evaluating the operator on the resulting image has no effect by the hypothesis. The surjectivity is precisely what we have for the point fiber, and need not hold for higher cohomology elsewhere.
-/

theorem sprFixedImage {U V : Type} (f : U → V) (T₁ : V → V)
    (onto : ∀ v, ∃ u, f u = v) (h : ∀ u, T₁ (f u) = f u) :
    ∀ v, T₁ v = v := by
  intro v
  obtain ⟨u,rfl⟩ := onto v
  exact h u

/-!
# 56. From top cohomology to a partition representation

For x of Jordan type λ the symmetric group acts on every cohomology group of Bₓ. It is the top degree 2d(λ) that assigns a single irreducible representation to this orbit. We separate three issues. First identify where this space appears in the direct image. Then show how an endomorphism algebra would imply irreducibility. Finally specify the partition label, which requires substantial input beyond a match of dimensions.

## One matrix block per support

The semismall decomposition of K from Chapter 52 consists of pairwise nonisomorphic simple IC objects with multiplicity spaces M(λ). At a point of the orbit of dimension s, stalk degree −s sees only the summand of that support. Indeed an IC extension from a larger stratum has strict support inequality on the boundary, and a support missing the orbit contributes nothing. The own-stratum term is the constant local system with fiber M(λ). By proper base change and Proposition 52.3 this identifies M(λ) with the top cohomology. One can take M(λ) intrinsically as the space of maps from the simple IC object to K.

A morphism between distinct simple objects vanishes and the endomorphisms of each simple here are scalars, as one sees by restriction to its dense orbit. Hence End(K) is the product of full matrix algebras on the multiplicity spaces. The symmetric group algebra acts through an algebra map to this product. If it is onto, each multiplicity space is irreducible, since a nonzero vector can be sent anywhere by a suitable matrix. Two distinct spaces cannot be equivalent, since a block projection acts identically on one and by zero on the other.

The next observation isolates this last implication without presupposing the isomorphism of algebras.

**Lemma 56.1 · Separating two blocks.** Suppose an endomorphism acts identically on the source and constantly at zero on the target. Every intertwiner for these actions is the zero map.

**Proof.** Write an arbitrary source vector as its image under the specified action. Intertwining moves this action to the target, where its value is always zero.
-/

theorem sprSeparate {U V : Type} (A : U → U) (B₁ : V → V)
    (z : V) (f : U → V) (h : ∀ u, f (A u) = B₁ (f u))
    (one : ∀ u, A u = u) (zero : ∀ v, B₁ v = z) :
    ∀ u, f u = z := by
  intro u
  have k := h u
  rw [one, zero] at k
  exact k

/-!
## The type A Springer theorem

We invoke the classical type A Springer correspondence in the restriction convention, as described in the first part of Zhiwei Yun's lectures on Springer theories. The action on the top cohomology of Bₓ is the irreducible Specht representation indexed by λ, with each irreducible of the symmetric group obtained once as λ varies. Equivalently the action map from the group algebra to End(K) is an isomorphism with this assignment of blocks. The equivalence of the two formulations uses the split semisimplicity of the rational symmetric group algebra and its decomposition into the endomorphism rings of the rational Specht modules. These representation-theoretic and geometric classification statements are inputs to this chapter.

Recall a construction of a Specht module. Take the vector space on fillings of the diagram by the n distinct labels, identifying fillings differing by reordering within rows. Such row classes are called tabloids. For a fixed filling, form the alternating sum of the tabloids obtained by permuting the entries independently within each column. The span of these sums over all fillings is the Specht module. Permuting labels carries one alternating sum to the corresponding sum for the new filling, since column stabilizers transform by conjugation.

For a single row there is only one tabloid and no nontrivial column permutation. For a single column the alternating sum over all labels transforms by the sign character. For shape (n−1,1) a tabloid is determined by the label of the lower box. Antisymmetrizing the first column gives the difference of two basis vectors, so the module is the sum-zero subspace of the permutation representation. Indeed the differences with one fixed basis vector express every sum-zero vector. Its dimension is n−1 in agreement with Chapter 51.

## A two-dimensional calculation

For n equal to three put u equal to e₁−e₂ and v equal to e₂−e₃. In this basis the adjacent exchanges act on a coefficient pair (a,b) by (b−a,b) and (a,a−b). The formulas are integral, so all the computations can be made on a lattice before extension to the rationals.
-/

abbrev SprPlane := Int × Int

def sprS (p : SprPlane) : SprPlane := (p.2-p.1,p.2)
def sprT (p : SprPlane) : SprPlane := (p.1,p.1-p.2)

/-!

**Proposition 56.2 · Two reflections.** Both operators square to the identity and their two alternating products of length three agree.

**Proof.** Applying either operator twice subtracts a difference from the quantity used to form it. Both triple products take (a,b) to (−b,−a), as substitution shows.
-/

theorem sprReflections (p : SprPlane) :
    sprS (sprS p) = p ∧ sprT (sprT p) = p ∧
    sprS (sprT (sprS p)) = sprT (sprS (sprT p)) := by
  obtain ⟨a₁,b₁⟩ := p
  refine ⟨?_,?_,?_⟩ <;> apply Prod.ext <;>
    simp only [sprS, sprT] <;> omega

/-!

**Exercise 56.3 · Testing the invariant line.** Show that no nonzero vector of this lattice is fixed by both generators. Why would a permutation basis on the components of the subregular fiber fail?

**Solution.** The first fixed equation gives b equal to twice a, and the second gives a equal to twice b. Hence three times a is zero, forcing a and b both zero. A rational fixed vector could be scaled to an integral one. In a permutation basis the sum of the basis vectors would give a nonzero fixed vector.
-/

theorem sprNoConstant (p : SprPlane) (h : sprS p = p)
    (k : sprT p = p) : p = (0,0) := by
  obtain ⟨a₁,b₁⟩ := p
  simp only [sprS, sprT, Prod.mk.injEq] at *
  omega

/-!

**Exercise 56.4 · Detecting a three-cycle.** Verify that a vector and its first two images under the product of the two generators sum to zero.

**Solution.** The product with the second generator applied first sends (a,b) to (−b,a−b). Its square sends the input to (b−a,−a). The two coordinate sums vanish. This is the quadratic relation satisfied by a primitive cube root of unity, realized on a rational plane.
-/

theorem sprCycleSum (p : SprPlane) :
    let q := sprS (sprT p)
    let r := sprS (sprT q)
    p.1+q.1+r.1 = 0 ∧ p.2+q.2+r.2 = 0 := by
  simp only [sprS, sprT]
  omega

/-!
# 57. The components of the Steinberg variety

The action obtained by extending a covering is canonical, yet it does not look like the counting operators at the start of the book. To find an operator kernel we place two lowering flags over one matrix. The resulting space

Z = Y × Y over N, the fiber product,

is the Steinberg variety. Its points are triples (F,H,x) with x lowering for both flags. It is closed inside Y × Y. Its two projections to Y are proper since each is a base change of π. The variety itself need not be compact.

## Projecting away the matrix

Consider first the projection from Z to B × B. Its target decomposes into G-orbits indexed by relative positions w in the symmetric group. As in the earlier flag calculation, let ℓ(w) be the number of inversions of w. The orbit of a pair has dimension m + ℓ(w), where m is the dimension of B. To see this, choose F freely. The allowed H then form a cell of dimension ℓ(w) for its stabilizer.

Choose simultaneous coordinates so that F is standard and H has vectors in order w(1) through w(n). A matrix unit in position (i,j) lowers F precisely when i precedes j in the standard order. It lowers H precisely when i precedes j in the permuted order, or equivalently when the position of i is less than that of j. Thus the common lowering space has dimension m−ℓ(w). Indeed the disagreements are the inversions of the inverse permutation, in bijection with inversions of w by swapping the two output labels into increasing order.

The spaces of common lowering matrices form a vector bundle over the orbit. On the orbit the linear conditions defining the intersection of the two lowering spaces have constant rank by transitivity. Their kernel therefore varies as a subbundle. Write Z°(w) for the resulting locally closed subset of Z. Its dimension is always 2m = D, independently of w.

## Counting compatible pairs

In the next calculation a list of distinct natural labels records their order. For a pair in the list call it increasing if the earlier label is smaller and a disagreement if the later label is smaller. For the formal count we assign equal labels to the second case so the enumerative identity also holds on general lists. We apply it to lists without repeats.
-/

def sprBefore (a₁ : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if a₁ < x then 1 else 0) + sprBefore a₁ xs

def sprAgree : List Nat → Nat
  | [] => 0
  | x :: xs => sprBefore x xs + sprAgree xs

def sprDisagree : List Nat → Nat
  | [] => 0
  | x :: xs => (xs.length - sprBefore x xs) + sprDisagree xs

/-!

**Lemma 57.1 · A first-row bound.** The number of later labels greater than a fixed label is at most the length of the list of later labels.

**Proof.** Adding one entry increases the length by one and the count by at most one. Start at the empty list.
-/

theorem sprBeforeBound (a₁ : Nat) (xs : List Nat) :
    sprBefore a₁ xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [sprBefore, List.length_cons]
    split <;> omega

/-!

**Theorem 57.2 · All pairs accounted for.** The two pair counts sum to the triangular number of the list length.

**Proof.** The contributions involving the first entry sum to the length of the tail because the first-row bound makes the subtraction exact. Add the triangular number for the tail and use its recursion.
-/

theorem sprAllPairs (xs : List Nat) :
    sprAgree xs + sprDisagree xs = sprTriangle xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := sprBeforeBound x xs
    simp only [sprAgree, sprDisagree, List.length_cons, sprTriangle]
    omega

/-!

**Exercise 57.3 · A four-letter pair of flags.** For the order 3,1,4,2 determine the dimension of the common lowering space, the dimension of the orbit and the total dimension.

**Solution.** The increasing pairs are (3,4), (1,4) and (1,2). There are three disagreements, giving orbit dimension six plus three. Adding the common lowering dimension three gives twelve.
-/

theorem sprFourLetters :
    let w := [3,1,4,2]
    sprAgree w = 3 ∧ sprTriangle 4 + sprDisagree w = 9 ∧
    sprTriangle 4 + sprDisagree w + sprAgree w = 12 := by
  decide

/-!
## Taking closures

Each Z°(w) is irreducible, being a vector bundle on an orbit of a connected general linear group. Its closure Z(w) therefore has dimension D. These closures are distinct. If two agreed, the two locally closed strata would be disjoint nonempty open subsets of the same irreducible closure. Moreover none can be properly contained in another, by equality of dimensions. Their finite union covers Z, so they are exactly its irreducible components.

At the identity position the closure is the diagonal copy of Y. At the longest position the common lowering space is zero and the orbit of opposite flags is dense in B × B, so the closure is all pairs of flags over the zero matrix. These two extremes will give an identity operator and an operator supported at one fiber.

**Exercise 57.4 · Testing the extremes.** Compute both pair counts in the two opposite orders on four letters. Which order can support a nonzero common lowering map?

**Solution.** All six pairs agree in increasing order, and all six disagree in decreasing order. The decreasing order therefore gives no common lowering direction. The increasing order gives the whole strictly upper triangular space.
-/

theorem sprOpposite :
    let a₁ := [1,2,3,4]
    let b₁ := [4,3,2,1]
    (sprAgree a₁,sprDisagree a₁) = (6,0) ∧
    (sprAgree b₁,sprDisagree b₁) = (0,6) := by
  decide

/-!
# 58. Composing cycles rather than counting points

A point of Z consists of a pair of choices lying over the same matrix. In Chapter 3 a kernel on a finite set acted by counting intermediate flags. A positive-dimensional family of intermediate choices can no longer be handled by adding a unit contribution from each point. We will use intersections to match the middle flags and a proper map to eliminate them.

**Figure 58 · Three projections.** Two adjacent pairs specify the cycles being composed. Keeping the two outside entries gives the output pair. All three flags lie over the same nilpotent element.

## Which homology group?

For a locally compact complex algebraic variety S use Borel–Moore homology with rational coefficients. One model uses locally finite chains. A noncompact oriented manifold of real dimension k has a fundamental class in degree k in this theory. Equivalently the group in degree k is the cohomology in degree −k of the derived global sections of the dualizing complex. On a smooth complex variety of dimension D the dualizing complex is the constant sheaf shifted by 2D. For proper S, Borel–Moore homology is ordinary homology.

For a variety of complex dimension D this homology vanishes above 2D. One proof uses a finite decomposition into smooth locally closed pieces and the localization exact sequence for a closed part and its open complement. On each piece the assertion follows from the smooth formula. In degree 2D the group has a basis consisting of the fundamental classes of the components of dimension D. Remove their singular loci, pairwise intersections and any smaller components. The removed part has dimension at most D−1 so both relevant adjacent groups vanish. The remaining pieces are connected smooth open subsets of the top components. Their degree 2D groups are one dimensional with the complex orientations. Apply this to Chapter 57. We get n factorial independent classes in the top homology of Z.

## The operation

Regard the first entry of a pair as the output and the second as the input. On the triple fiber product of Y over N write p₁₂, p₂₃ and p₁₃ for the three projections retaining the indicated factors. A second kernel acts first. In the product of two copies of Z take the exterior product of their classes, then impose equality of the two middle Y entries by the refined intersection with the diagonal of Y. The result lives on the triple fiber product. Push it along p₁₃. This map is proper by base change of π. The use of a refined diagonal intersection is essential even when the middle equality fails to impose independent equations.

More precisely, the diagonal in Y × Y is a smooth embedding of complex codimension D. Its oriented Gysin operation, pulled back to the diagram of supports, drops real degree by 2D. This is the operation defined by capping with the Thom class of the diagonal, with support in the matched locus. Thus input degrees a and b produce a+b−2D. In top degree the output is again in top degree.
-/

def sprDegree (D a₁ b₁ : Int) := a₁+b₁-2*D

/-!

**Lemma 58.1 · Regrading the product.** Measuring a class by its defect from degree 2D turns the degree rule for convolution into addition. In particular two top-degree inputs give a top-degree output.

**Proof.** Subtract the output degree from 2D and distribute the minus sign. The two copies of 2D can be grouped with the two input degrees separately. At top degree both defects vanish.
-/

theorem sprDegreeRule (D a₁ b₁ : Int) :
    2*D - sprDegree D a₁ b₁ = (2*D-a₁)+(2*D-b₁) ∧
    sprDegree D (2*D) (2*D) = 2*D := by
  unfold sprDegree
  omega

/-!

**Exercise 58.2 · Two intermediate flags.** Verify that both orders of applying the degree rule to three kernels give the same degree. What else must be checked to conclude associativity of convolution?

**Solution.** Each parenthesization contributes the three input degrees and subtracts twice the real dimension of Y. For equality of classes one also needs compatibility of the two diagonal Gysin operations with each other and with the proper pushforwards. On the product of the three kernels the matching diagonals occupy disjoint pairs of ambient factors. Their Thom classes multiply independently, and interchanging their even degrees has sign one. Proper base change for the supported Gysin maps and functoriality of pushforward then give the same class from the fourfold fiber product. These intersection-theoretic properties are used here as standard results.
-/

theorem sprDegreeAssoc (D a₁ b₁ c₁ : Int) :
    sprDegree D (sprDegree D a₁ b₁) c₁ =
    sprDegree D a₁ (sprDegree D b₁ c₁) := by
  unfold sprDegree
  omega

/-!
## The sheaf meaning of a top class

Here is the additive identification with the endomorphisms of K. Cancel the equal shifts on source and target and write the source using proper direct image with compact supports. By adjunction one obtains maps from the constant sheaf on Y to the extraordinary inverse image along π of its ordinary direct image. For the Cartesian square with top left corner Z, proper base change in its dual form identifies that extraordinary inverse image with direct image along the second projection of the extraordinary inverse image along the first projection. Another adjunction gives maps on Z from the constant sheaf to the extraordinary inverse image of the constant sheaf on Y. Since Y is smooth, the latter is the dualizing complex on Z shifted by −2D. These maps are exactly Borel–Moore classes of degree 2D.

The standard correspondence theorem identifies composition in this description with the convolution just described. Changing the order of input and output can instead produce the opposite algebra. See the work of Douglass and Röhrle on Steinberg homology for the convolution description and its relation to the Weyl group algebra. With our order and the type A Springer theorem, the top convolution algebra is the rational group algebra of the symmetric group. The diagonal is its identity because matching a flag against the diagonal simply remembers that same flag once.

**Proposition 58.3 · Keeping track of the dualizing shift.** In the calculation on Z, cohomological degree zero after a shift by −2D reads homology degree 2D. Replacing the target by a further shift of j gives homology degree 2D−j.

**Proof.** On the dualizing complex the cohomological index becomes j−2D. Borel–Moore indexing negates it. At j zero this returns the top degree.
-/

theorem sprDualShift (D j : Int) :
    -(j-2*D) = 2*D-j ∧ -(0-2*D) = 2*D := by
  omega

/-!

**Exercise 58.4 · Checking the diagonal at the level of supports.** Define the composite of two relations by existence of a middle element. Verify both unit laws for the equality relation.

**Solution.** If equality is the first relation the middle element must be the output. In the other order it must be the input. Each forced choice also gives the converse implication. This support calculation explains the two projections but does not account for intersection multiplicities.
-/

theorem sprRelUnit {U : Type} (R : U → U → Prop) (x y : U) :
    ((∃ z, x = z ∧ R z y) ↔ R x y) ∧
    ((∃ z, R x z ∧ z = y) ↔ R x y) := by
  simp

/-!
# 59. The coefficient minus two

In size two the top homology of the Steinberg variety has two basis elements. Write Δ for the diagonal and C for the component over zero, the product E × E of two copies of the exceptional projective line in Y. We will multiply C by itself. The computation shows why the component basis and the group basis have to be distinguished.

## The excess intersection

Write x and y for the two outside points in E. The intermediate point lies in E twice, once as the input of the first kernel and once as the output of the second. Intersecting the middle terms inside the surface Y requires the self-intersection of E. For a smooth divisor the self-intersection is the first Chern class of its normal line bundle capped with the divisor class. One can see the appearance of that class by restricting the Thom class of the normal bundle back to its zero section, which gives the Euler class. Here the normal bundle of the zero section in the cotangent bundle is the cotangent line of the projective line itself.

The charts in Chapter 48 gave the transition for that cotangent line. Its degree is −2. Indeed the meromorphic differential du on the projective line is nonvanishing and regular on the finite chart, and equals −dv divided by v² in the coordinate v = 1/u. Thus its divisor consists of a pole of order two at infinity. After the proper pushforward over the middle projective line the self-intersection contributes its degree. Consequently

C ∗ C = −2 C,    Δ ∗ C = C ∗ Δ = C.

The sign comes from a line bundle of negative degree. The supports by themselves would have given no way to determine it. In particular the component C cannot be the nontrivial permutation of two letters inside the group algebra, since it does not square to the unit.

## An algebra with its integral basis visible

Use a pair (a,b) for aΔ + bC. We work over the integers to see precisely when a projection needs division. Product coefficients follow from the intersection relation and bilinearity.
-/

def sprSurface (u v : SprPlane) : SprPlane :=
  (u.1*v.1, u.1*v.2 + u.2*v.1 - 2*u.2*v.2)

def sprValues (u : SprPlane) : SprPlane := (u.1,u.1-2*u.2)

/-!

**Proposition 59.1 · A reflection from an exceptional curve.** The element S = Δ+C squares to Δ, and C multiplied by S in either order gives −C.

**Proof.** The mixed terms in the square give two copies of C, canceled by its self-intersection. A single mixed term remains against the negative two copies when multiplying by C. This gives the negative of C in both orders.
-/

theorem sprSurfaceLaw :
    sprSurface (1,1) (1,1) = (1,0) ∧
    sprSurface (0,1) (1,1) = (0,-1) ∧
    sprSurface (1,1) (0,1) = (0,-1) := by
  decide

/-!
The diagonal and S form another integral basis, since C is S minus the diagonal. Their table is the group table for the two-element group. The normalization is visible geometrically. On the regular nilpotent point the class C acts by zero since its support is over the vertex, so S acts by one. On the top class of the exceptional fiber C acts by the degree −2 and S acts by minus one. These are precisely the two blocks of the Springer action. The same signs occur for the dual actions on the corresponding one-dimensional cohomology groups.

**Theorem 59.2 · Two scalar readings.** The map taking (a,b) to the two eigenvalues a and a−2b carries multiplication to coordinatewise multiplication.

**Proof.** For the first coordinate retain only the diagonal coefficients. The second calculation subtracts twice the coefficient of C from the product of the two diagonal coefficients. Expanding the product of the proposed two eigenvalues gives the same two mixed terms and the positive contribution four times the product of the C coefficients.
-/

theorem sprValueProduct (u v : SprPlane) :
    sprValues (sprSurface u v) =
      ((sprValues u).1*(sprValues v).1,
        (sprValues u).2*(sprValues v).2) := by
  apply Prod.ext
  · rfl
  · simp only [sprValues, sprSurface]
    grind

/-!

**Exercise 59.3 · An integral obstruction.** Characterize the possible pairs of integer readings and prove that they determine the coefficient pair uniquely.

**Solution.** The first reading determines a. The difference of the readings is twice b, hence even. Conversely if this difference is twice an integer b choose that coefficient. Equality of twice two integers implies equality of those integers, giving uniqueness.
-/

theorem sprSurfaceImage (p q : Int) :
    ((∃ u, sprValues u = (p,q)) ↔ ∃ k : Int, p-q = 2*k) ∧
    (∀ u v, sprValues u = sprValues v → u = v) := by
  constructor
  · constructor
    · rintro ⟨⟨x,y⟩,h⟩
      simp only [sprValues, Prod.mk.injEq] at h
      exact ⟨y,by omega⟩
    · rintro ⟨k,e⟩
      exact ⟨(p,k),Prod.ext rfl (show p-2*k = q by omega)⟩
  · intro u v h
    simp only [sprValues, Prod.mk.injEq] at h
    apply Prod.ext <;> omega

/-!
Over the rationals the idempotent projecting onto the exceptional sign block is −C/2. Its complementary projector is Δ+C/2. The two readings (0,1) are not in the integral image, explaining why the decomposition cannot be carried out in this integral algebra. Reduction modulo two makes C a nonzero square-zero element in the reduced coefficient algebra. This is an explicit warning about transferring a rational decomposition theorem across coefficient fields.

**Exercise 59.4 · The denominator is necessary.** Exclude an integer element with readings (0,1) and find an element with readings (0,2).

**Solution.** The first difference is odd and the second difference is minus two. Apply the image criterion, using the negative of C in the second case.
-/

theorem sprHalfObstruction :
    (¬ ∃ u, sprValues u = (0,1)) ∧ sprValues (0,-1) = (0,2) := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := (sprSurfaceImage 0 1).1.mp h
    omega
  · decide

/-!
# 60. A surface slice and two reflections

Return to the fiber of type (2,1) from Chapter 49. The two components C₁ and C₂ are projective lines meeting once. They live inside a six-dimensional resolution, so we cannot intersect them as divisors in that ambient space. To compute an intersection matrix cut in a direction transverse to the four-dimensional orbit. This will produce a smooth surface around the two curves.

## A transverse family in three by three matrices

Use x equal to the matrix unit in position (1,2). In the trace-zero matrices take the four-dimensional affine subspace through x whose rows are

(a, 1, 0),    (b, a, c),    (d, 0, −2a).

To check transversality, the commutator of an arbitrary matrix A with x has column two equal to the first column of A before subtracting the second row of A in row one. Its free entries are a trace-zero diagonal pair in positions one and two, together with entries in positions (1,2), (1,3) and (3,2). None of their linear combinations lies in the translation space of the displayed slice except zero. These two spaces have dimensions four and four and span the trace-zero space of dimension eight.

The trace of the square of the displayed matrix is 6a² + 2b. Its determinant is −2a³ + 2ab + cd. In size three with trace zero, nilpotence is equivalent to both expressions vanishing by the characteristic polynomial. Eliminate b to obtain

b = −3a²,    cd = 8a³.

The second equation is the surface singularity usually called type A₂, after replacing 2a by a new coordinate. Its partial derivatives vanish simultaneously only at the origin.

**Proposition 60.1 · Eliminating the extra coordinate.** For integral values of the four parameters, the two equations from the trace of the square and determinant are equivalent to the displayed reduced equations.

**Proof.** The first linear equation in b gives b equal to minus three times the square. Substitute this into the determinant. The two cubic terms sum to minus eight times the cube. Reversing the substitution proves sufficiency. The same elimination works over the complex numbers.
-/

theorem sprSlice (a₁ b₁ c₁ d : Int) :
    (6*a₁*a₁ + 2*b₁ = 0 ∧
      -2*a₁*a₁*a₁ + 2*a₁*b₁ + c₁*d = 0) ↔
    (b₁ = -3*a₁*a₁ ∧ c₁*d = 8*a₁*a₁*a₁) := by
  constructor
  · rintro ⟨h,k⟩
    have e : b₁ = -3*a₁*a₁ := by grind
    exact ⟨e, by rw [e] at k; grind⟩
  · rintro ⟨e,f⟩
    rw [e]
    constructor <;> grind

/-!
## Why the inverse image is a symplectic surface near the fiber

Let L be the translation space of the slice and M its annihilator under the trace pairing in the trace-zero space. That pairing is nondegenerate there. The annihilator of the tangent space of the orbit is the trace-zero centralizer of x, by cyclicity of the trace. Since L is complementary to the tangent space, M is complementary to this centralizer.

The inverse image of the slice in Y is defined by four moment map equations obtained by testing against a basis of M and fixing the values at x. At any point over x the four lifted infinitesimal motions from M span a symplectic subspace. Indeed pairing the lifted motions for A and B gives tr(x times the commutator of A and B), by differentiating the moment identity of Chapter 47 along the action. The radical of this alternating form on all trace-zero matrices is exactly the centralizer of x. Its restriction to the complement M is therefore nondegenerate.

It follows that the differentials of the four equations are independent. Their common kernel is the symplectic orthogonal complement of the four motions. Thus the inverse image is smooth of dimension two along the fiber and has a nonvanishing symplectic form there. In particular its canonical line bundle is trivial near the fiber. By adjunction the normal bundle of either projective line in this surface is its own cotangent bundle of degree −2. The two tangent directions at their intersection are independent by the coordinate-ruling description in Chapter 49, so their mutual intersection is one.

## Recovering the rank two root lattice

In the component basis the intersection matrix has diagonal entries −2 and off-diagonal entries one. Its determinant is three. Orthogonal reflection in the hyperplane perpendicular to Cᵢ sends a class v to v plus its intersection with Cᵢ times Cᵢ. The plus sign is forced by the negative self-intersection.
-/

def sprForm (u v : SprPlane) : Int :=
  (-2*u.1+u.2)*v.1 + (u.1-2*u.2)*v.2

def sprReflect (p q : SprPlane) : SprPlane :=
  (p.1 + sprForm p q * q.1, p.2 + sprForm p q * q.2)

/-!

**Theorem 60.2 · The intersection reflections.** The two reflections obtained from the component basis are the two operators of Chapter 56 in the same order.

**Proof.** The first intersection number is minus twice the first coordinate plus the second. Adding that number to the first gives the second minus the first. The other calculation interchanges the coordinates in this reasoning. The resulting operators satisfy the braid relation by Proposition 56.2.
-/

theorem sprRootOperators (p : SprPlane) :
    sprReflect p (1,0) = sprS p ∧
    sprReflect p (0,1) = sprT p := by
  constructor <;> apply Prod.ext <;>
    simp [sprReflect, sprForm, sprS, sprT] <;> omega

/-!

**Exercise 60.3 · Preserving the pairing.** Verify that simultaneous application of either reflection to the two arguments preserves their intersection number.

**Solution.** Substitute the two coordinate formulas. For the first reflection the first coefficient of the form changes sign. The new second coefficient cancels the extra term produced by subtracting the old first coordinate from the second in the reflected input. Expanding with the other coordinate changed gives the second identity.
-/

theorem sprIsometry (u v : SprPlane) :
    sprForm (sprS u) (sprS v) = sprForm u v ∧
    sprForm (sprT u) (sprT v) = sprForm u v := by
  simp only [sprForm, sprS, sprT]
  constructor <;> grind

/-!

**Exercise 60.4 · A denominator of three.** Find the kernel of the signed intersection matrix over the integers. Then determine which multiples of the first coordinate vector can be obtained as a column of intersection readings.

**Solution.** For the second reading to vanish the first coordinate must equal twice the second. The first reading then becomes minus three times the second coordinate. This gives every multiple of three and shows that zero readings force both coefficients to vanish. Compare the denominator two for one exceptional curve in Chapter 59.
-/

theorem sprIndex (z : Int) :
    ((∃ x y : Int, -2*x+y = z ∧ x-2*y = 0) ↔
      ∃ k : Int, z = 3*k) ∧
    (∀ x y : Int, -2*x+y = 0 → x-2*y = 0 → x = 0 ∧ y = 0) := by
  constructor
  · constructor
    · rintro ⟨x,y,h,e⟩
      exact ⟨-y,by omega⟩
    · rintro ⟨k,h⟩
      exact ⟨-2*k,-k,by omega,by omega⟩
  · intro x y h e
    omega

/-!
We have produced a reflection representation on the span of the curves and exhibited an explicit isomorphism with the standard representation in Chapter 56. The Springer correspondence identifies the top cohomology as a representation of this same isomorphism class. We have not needed an identification of each particular monodromy operator with a reflection in a preassigned geometric basis. That stronger comparison calls for a choice of paths and a comparison theorem. The calculation here explains why simply interchanging the two curves could never have recovered the representation.

The finite counting kernel, the lifted matrix on a flag and the convolution of cycles all use a common construction. Choose auxiliary subspaces, impose compatibility with an operator and project away the choices. Which information survives projection depends on whether we take a point count, a cohomology group or an intersection class. Keeping that distinction will be useful when the auxiliary spaces become subrepresentations of a quiver.
-/

/-!
# 61. When the arrow is the variable

A flag gives several subspaces of a fixed space. Record the inclusions as arrows and allow arbitrary linear maps in their place. The new parameter space is very simple, even when its orbit closures are singular. This is one reason quivers are effective in geometric representation theory.

**Figure 61 · A quiver morphism.** Changing bases at the two vertices gives a square. Commutativity relates the original matrix M to the new matrix F.

A quiver consists of vertices and directed arrows, each with a specified tail and head. A representation assigns a finite dimensional vector space to each vertex and a linear map to each arrow. A morphism consists of maps at the vertices making the arrow squares commute. Kernels and cokernels can be computed at each vertex. For example, the equation on a square makes the source kernel map into the target kernel, and the universal property of the resulting representation follows at each vertex. Exact sequences are therefore detected vertex by vertex.

## A single arrow

Use the quiver with one arrow from 1 to 2. Fix spaces U,V of dimensions m,n over a field k. The representation space is Hom(U,V). A pair of basis changes g,h acts by sending M to h M g⁻¹. Why an inverse? If a vector u is renamed gu and its old image Mu is renamed hMu, then the new arrow F must satisfy F(gu) = hMu. Test this at the inverse image of each input.

In the formal calculation below g and h can even be arbitrary functions whenever the specified inverse exists on the needed side.
-/

def qrTransport {U V : Type} (back : U → U) (h : V → V)
    (m : U → V) (x : U) := h (m (back x))

/-!

**Lemma 61.1 · The arrow behind a square.** Suppose g has a specified right inverse b. If f after g equals h after m at each input, then f is the transported map constructed using b.

**Proof.** Evaluate the commuting square at b(x). On the left the composite g after b disappears. The right side is the formula for the transported arrow.
-/

theorem qrSquare {U V : Type} (g b : U → U) (h : V → V)
    (m f : U → V) (e : ∀ x, g (b x) = x)
    (c : ∀ x, f (g x) = h (m x)) : f = qrTransport b h m := by
  funext x
  have p := c (b x)
  rw [e] at p
  exact p

/-!
## Three building blocks

Denote the simple at the first vertex by S and the simple at the second by T. Use P for the identity arrow between two lines. A rank r map is a direct sum of r copies of P, m−r copies of S and n−r copies of T. Choose a basis of its kernel and extend to a basis by preimages of a basis of the image. Complete the image basis in the target. The resulting matrix consists of the indicated identity block and zeros. Conversely the three multiplicities recover source dimension, target dimension and rank. Thus rank classifies orbits at fixed dimensions.

The objects S and T are indecomposable because they are simple. For P an endomorphism consists of two scalars forced equal by the identity arrow. Its only idempotents are zero and one. A nontrivial decomposition would supply a projection different from both. P is indecomposable, yet contains T with quotient S.

Record the multiplicities in the order S,P,T. The map below remembers dimensions at the vertices followed by rank.
-/

abbrev QrType := Nat × Nat × Nat

def qrData (x : QrType) := (x.1+x.2.1,x.2.1+x.2.2,x.2.1)

/-!

**Theorem 61.2 · Recovering the three counts.** For every r bounded by both dimensions the triple of multiplicities just given has the required data. It is the only such triple.

**Proof.** Adding r back to either truncated difference restores the relevant dimension by the bounds. Conversely the last entry forces the P count. Subtract it from the first two equations to recover the remaining entries.
-/

theorem qrCoordinates (m n r : Nat) (u : r ≤ m) (v : r ≤ n) :
    qrData (m-r,r,n-r) = (m,n,r) ∧
    ∀ x, qrData x = (m,n,r) → x = (m-r,r,n-r) := by
  constructor
  · simp [qrData, Nat.sub_add_cancel u, Nat.add_sub_of_le v]
  · rintro ⟨i,j,k⟩ h
    simp only [qrData, Prod.mk.injEq] at h ⊢
    omega

/-!

**Exercise 61.3 · A dimension vector forgets an extension.** Compare P with S plus T. Check that their first two data agree although their last entries differ. Why does a splitting of the displayed extension fail?

**Solution.** Both have dimension one at both vertices. Their arrows have ranks one and zero. A section from S would have to send the line at the first vertex identically into P, with zero map at the second vertex. The arrow square would then equate the identity to zero. The rank test detects the same impossibility numerically.
-/

theorem qrDifferent :
    qrData (0,1,0) = (1,1,1) ∧ qrData (1,0,1) = (1,1,0) := by
  decide

/-!

**Exercise 61.4 · The diagonal action of scalars.** Multiplying a vector by a scalar before applying a linear map agrees with multiplying its image afterward. For a one-dimensional arrow modeled by integer multiplication, show that the two scalar actions in the square agree. What does this say about the kernel of the change of basis action?

**Solution.** Commute the two integer coefficients and reassociate. Over a field every common nonzero scalar at the two vertices fixes every arrow, by precisely this linearity. A stabilizer computation must include that common scalar.
-/

theorem qrScalar (a m x : Int) : m*(a*x) = a*(m*x) := by
  ac_rfl

/-!
# 62. Orbit dimension without a quotient

Work over the complex numbers. A matrix of rank r has an invertible r by r submatrix. Permute rows and columns to put it first. Write the block matrix as A,B on the first row and C,D on the second. Multiplying by invertible block triangular matrices clears C and B. The bottom block becomes D − CA⁻¹B. The rank is r precisely when this block is zero.

## An open chart

In the chart where A is invertible choose A,B,C freely and set D = CA⁻¹B. This is regular on the chart, with regular inverse given by forgetting D. There are r squared choices of scalar coordinates for A in an open set, r(m−r) for B and (n−r)r for C. This proves the orbit is smooth of dimension r(m+n−r). Its codimension in the ambient affine space is (m−r)(n−r). The formula includes rank zero, when the only point is the zero matrix.

For an independent count choose the image plane in the Grassmannian of r-planes in V. Once chosen, the surjections onto that plane form an open subset of a space of dimension mr. The sum of these dimensions is the chart count. In the arithmetic below write u and v for the unused source and target dimensions.
-/

def qrOrbit (r u v : Nat) := r*r+r*u+v*r

/-!

**Proposition 62.1 · Two dimension counts.** The chart count equals the dimension of the space of surjections with specified image plus the dimension of the choice of image. Adding the unused rectangle recovers the ambient dimension.

**Proof.** Combine the first two terms as r times the source dimension. The third is the dimension of the Grassmannian. Distribute the product of the two total dimensions to obtain exactly the same three terms and the unused rectangle.
-/

theorem qrChart (r u v : Nat) :
    qrOrbit r u v = r*(r+u)+v*r ∧
    qrOrbit r u v+v*u = (r+v)*(r+u) := by
  constructor
  · simp [qrOrbit, Nat.mul_add]
  · simp only [qrOrbit, Nat.add_mul, Nat.mul_add]
    ac_rfl

/-!
## Taking the closure

The locus of rank at most r is closed, defined set-theoretically by the minors of order r+1. Every lower rank occurs in the closure of the rank r orbit. For a desired rank s take a diagonal matrix with s entries one followed by r−s entries equal to a parameter and set all other entries to zero. Away from parameter zero the rank is r. The special point has rank s. Stability of the closure under basis changes gives the whole orbit. Since the source group is irreducible, so are each orbit and its closure.

The scalar example below records the first loss of a pivot. It also shows why using division in a chart equation is safe only while the corresponding pivot is invertible.

**Exercise 62.2 · The chart with one pivot.** For the integer matrix with rows (1,b) and (c,d), prove that vanishing determinant is equivalent to d = cb. If d is chosen accordingly, verify that the second row is c times the first.

**Solution.** The determinant is d−bc. Move bc across the equality and commute b and c. The proposed row multiplication has entries c and cb, giving the desired equation.
-/

theorem qrPivot (b c d : Int) :
    (d-b*c = 0 ↔ d = c*b) ∧
    (d = c*b → (c,d) = (c*1,c*b)) := by
  rw [Int.mul_comm b c]
  simp [Int.sub_eq_zero]

/-!
## A singularity revisited

Take m=n=2 and r=1. The determinant is a single equation in four variables. It generates the vanishing ideal because the polynomial is irreducible. For instance view it as a linear polynomial in the last variable. The coefficient and constant term have no common nonconstant divisor, so a factorization would give a unit factor. At zero its differential vanishes. The tangent space there is the whole four-dimensional space, while the variety has dimension three. Every other point is smooth by the pivot charts. This is the cone encountered on the Schubert chart in Chapter 13.

**Lemma 62.3 · The missing linear term.** Under simultaneous scaling of the four entries by t the determinant scales by t squared.

**Proof.** Both signed products contain exactly two scaled entries. Reorder their scalar factors and distribute the common square over subtraction.
-/

theorem qrQuadratic (a b c d t : Int) :
    (t*a)*(t*d)-(t*b)*(t*c) = (t*t)*(a*d-b*c) := by
  rw [Int.mul_sub]
  congr 1 <;> ac_rfl

/-!

**Exercise 62.4 · A codimension jump.** When rank falls from r+1 to r, with m = r+1+u and n = r+1+v, find the increase in codimension.

**Solution.** The unused rectangle grows from v by u to v+1 by u+1. It gains a row, a column and the corner between them, giving u+v+1.
-/

theorem qrJump (u v : Nat) :
    (v+1)*(u+1) = v*u+(u+v+1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-!
# 63. Resolving a matrix by its image

Let Dᵣ be the variety of n by m matrices of rank at most r. The image of a rank r matrix is an r-plane. As the rank falls, its limiting image can vary. Instead of choosing one limit, retain every possible r-plane containing the image. This is the graph closure of a rational map to a Grassmannian.

## The two projections

Let Y consist of pairs (M,L) with L an r-plane in V and image M contained in L. The vanishing of the composite U → V → V/L is a closed condition on the product of the matrix space and Grassmannian. The projection to matrices is proper since the Grassmannian is projective. The other projection exhibits Y as the vector bundle with fiber Hom(U,L). Thus Y is smooth and irreducible of dimension r(n−r)+mr.

Over rank r there is only the actual image, which depends regularly on M by the charts of Chapter 62. This gives an isomorphism on an open dense set. In particular the graph there is dense in Y, justifying our description as its closure. Over rank s the choices are the (r−s)-planes in the quotient by the actual image. Write d = r−s, u = m−r and v = n−r. The quotient has dimension d+v, so the fiber dimension is dv.

The codimension of the rank s stratum in Dᵣ is (u+d)(v+d)−uv. Subtract twice the dimension of the fiber. The answer is d times u+d−v, with the subtraction understood in integers. This expression decides exactly when this resolution is small.
-/

def qrCodim (d u v : Nat) := d*(u+v+d)

/-!

**Lemma 63.1 · The dimension balance.** The total lower-rank rectangle has area uv plus the stratum codimension, and the stratum codimension splits into dv plus d(u+d).

**Proof.** Expand the rectangle of sides u+d and v+d. Group the three terms involving d. Regroup them once more by separating the term dv.
-/

theorem qrBalance (d u v : Nat) :
    (u+d)*(v+d) = u*v+qrCodim d u v ∧
    qrCodim d u v = d*v+d*(u+d) := by
  simp only [qrCodim, Nat.mul_add, Nat.add_mul]
  constructor <;> ac_rfl

/-!

**Theorem 63.2 · Smallness on the image side.** For a positive rank bound the strict dimension inequalities at all lower ranks hold precisely when m is at least n. In the variables above this means u is at least v.

**Proof.** When u is at least v and d is positive, the quantity u+d strictly exceeds v. Multiply by d and add dv. This is the desired strict inequality. Conversely use d=1, which occurs for a positive rank bound. Strictness there says v is smaller than u+1, hence at most u.
-/

theorem qrSmall (r u v : Nat) (hr : 0 < r) :
    (∀ d, 0 < d → d ≤ r → 2*(d*v) < qrCodim d u v) ↔
      v ≤ u := by
  constructor
  · intro h
    have e := h 1 (by decide) hr
    simp only [qrCodim, Nat.one_mul] at e
    omega
  · intro h d hd _
    have e := Nat.mul_lt_mul_of_pos_left
      (show v < u+d by omega) hd
    rw [(qrBalance d u v).2]
    omega

/-!
If m is smaller than n apply the same construction to the transpose. In the original coordinates this remembers a subspace of dimension m−r in the kernel. At least one of the two resolutions is small for every allowed size. This observation enables us to compute a local intersection cohomology polynomial by the ordinary cohomology of a Grassmannian using the small map theorem from Chapter 34.

For example take n = 4, m = 5 and r = 2. At rank one the fiber is a projective plane, since we are choosing one direction in a three-dimensional quotient. At zero it is Gr(2,4). In the variable z counting degree two, the cohomology polynomials before the common shift are respectively 1+z+z² and 1+z+2z²+z³+z⁴. The second follows by listing the six partitions in a two by two rectangle. The global shift is by the dimension of Dᵣ, here fourteen.

**Exercise 63.3 · A shift that can be checked.** Verify the dimension of Dᵣ for this example and translate all five distinct even cohomology degrees of the fiber over zero into stalk degrees.

**Solution.** The dimension is twenty minus the unused two by three rectangle. The shift moves degrees zero through eight in steps of two to the five values from minus fourteen through minus six. The multiplicity two is in degree minus ten.
-/

theorem qrExample :
    qrOrbit 2 3 2 = 14 ∧
    ([0,2,4,6,8] : List Int).map (fun n => n-14) =
      [-14,-12,-10,-8,-6] := by
  decide

/-!

**Exercise 63.4 · The borderline case.** Take v = u+1. Show that the comparison is equality at d=1 and strict at every d larger than one. What kind of map does the dimension criterion give?

**Solution.** When d is one the two terms of the codimension splitting are equal. For d larger than one the second term is strictly larger by multiplication of a strict inequality by d. Thus for positive r the map is semismall and fails the strict smallness test.
-/

theorem qrBorder (u : Nat) :
    qrCodim 1 u (u+1) = 2*(u+1) ∧
    ∀ d, 1 < d → 2*(d*(u+1)) < qrCodim d u (u+1) := by
  constructor
  · simp only [qrCodim, Nat.one_mul]
    omega
  · intro d h
    have k := Nat.mul_lt_mul_of_pos_left
      (show u+1 < u+d by omega) (show 0 < d by omega)
    rw [(qrBalance d u (u+1)).2]
    omega

/-!
# 64. Two arrows and a hidden intersection

Take a chain U → V → W with maps A and B. Write m,n,p for the dimensions, a,b for the ranks and c for the rank of BA. The ranks of the individual arrows no longer determine the orbit. Inside the middle space we must place image A relative to kernel B. The missing measurement is the dimension a−c of their intersection.

**Figure 64 · Two composable arrows.** Besides the two arrow ranks, record the rank of the composite. It measures how much of the first image survives the second arrow.

For a concrete example let U and W be lines and let V have basis x,y. Send one to x under A. If B reads the x coordinate, the composite is the identity. If B reads y, the composite vanishes. Both maps have rank one in both cases. A simultaneous change of basis at the middle vertex cancels out of the composite, so its rank distinguishes the orbits.

## Six intervals

For 1 ≤ i ≤ j ≤ 3, let the interval from i to j be one dimensional at those vertices and zero elsewhere, with identity arrows where both ends are supported. Every endomorphism of this representation is specified by one scalar on the whole interval. In particular the interval is indecomposable.

Begin a basis of V with vectors spanning image A intersected with kernel B. Extend these in image A and separately in kernel B. Together the two extensions are independent modulo the common part, because a dependence would give another vector in the intersection. Finally complete the basis in V. Lift the image basis to U and append a basis for kernel A. Use the B-images of the vectors outside the kernel as part of a basis in W. These choices exhibit the representation as a sum of intervals.

The numbers of intervals supported at a single vertex are m−a, n−a−b+c and p−b. Those on 12 and 23 have counts a−c and b−c. The full interval has count c. This proves the classification for the oriented chain of three vertices, including uniqueness because the ranks and dimensions are intrinsic.

Store the counts in order 1,2,3,12,23,123 and the data in order m,n,p,a,b,c. We avoid ambiguity in the middle subtraction by adding c before subtracting.
-/

abbrev QrSix := Nat × Nat × Nat × Nat × Nat × Nat

def qrRanks : QrSix → QrSix
  | (i,j,k,l,h,t) =>
    (i+l+t,j+l+h+t,k+h+t,l+t,h+t,t)

def qrIntervals : QrSix → QrSix
  | (m,n,p,i,j,k) =>
    (m-i,n+k-(i+j),p-j,i-k,j-k,k)

/-!

**Theorem 64.1 · Reading all six intervals.** Decoding the data of an interval list recovers the list, including all three one-vertex counts.

**Proof.** Subtracting the full count from the last two arrow counts isolates the adjacent intervals. Removing each arrow count from its end dimension gives the isolated end counts. The two arrow counts include the full interval twice, whereas the middle dimension includes it once. Adding one copy before subtraction corrects the discrepancy.
-/

theorem qrDecode (x : QrSix) : qrIntervals (qrRanks x) = x := by
  obtain ⟨i,j,k,l,h,r⟩ := x
  simp [qrIntervals, qrRanks]
  <;> omega

/-!

**Proposition 64.2 · Feasible rank data.** Suppose a ≤ m, b ≤ p, c is bounded by both a and b, and a+b ≤ n+c. The decoded list has precisely the proposed dimensions and ranks.

**Proof.** These are the five nonnegativity conditions for the differences defining the interval counts. Substitute them back into the sums. For the middle dimension remove the two extra appearances of c in the adjacent counts and add one full interval.
-/

theorem qrEncode (m n p a b c : Nat) (h : a ≤ m)
    (k : b ≤ p) (l : c ≤ a) (j : c ≤ b) (r : a+b ≤ n+c) :
    qrRanks (qrIntervals (m,n,p,a,b,c)) = (m,n,p,a,b,c) := by
  simp [qrIntervals, qrRanks]
  <;> omega

/-!

**Exercise 64.3 · Find the two decompositions.** Compute the interval counts for the two line-plane-line examples with different composite ranks.

**Solution.** With identity composite the whole chain occurs once and leaves one isolated middle vector. With zero composite the first image ends at the middle and an independent vector starts the second interval. Thus the two lists are 2 plus 123 and 12 plus 23.
-/

theorem qrPlaneList :
    qrIntervals (1,2,1,1,1,1) = (0,1,0,0,0,1) ∧
    qrIntervals (1,2,1,1,1,0) = (0,0,0,1,1,0) := by
  decide

/-!

**Exercise 64.4 · A forced composite.** Let both arrows have rank four and the middle dimension be five. Bound the rank of the composite, then produce examples attaining both endpoints with source and target dimension four.

**Solution.** The middle inequality gives c at least three, while either rank gives c at most four. At three the intervals are one each of 12 and 23 and three full intervals. At four take four full intervals and one isolated middle line.
-/

theorem qrForced :
    (∀ c : Nat, c ≤ 4 → 4+4 ≤ 5+c → 3 ≤ c) ∧
    qrRanks (0,0,0,1,1,3) = (4,5,4,4,4,3) ∧
    qrRanks (0,1,0,0,0,4) = (4,5,4,4,4,4) := by
  refine ⟨?_,rfl,rfl⟩
  omega

/-!
# 65. Extension spaces as a quotient

Return to a single arrow. Fix representations M and N with maps A and B. We want to classify short exact sequences with N as subobject and M as quotient. An equivalence of sequences fixes both ends. This is a finer question than asking only for the isomorphism type of the middle term.

Split both vector space sequences. With the N space first the middle arrow has block rows (B,C) and (0,A). The upper right block C goes from the source of M to the target of N. Any C works because a quiver with one arrow imposes no relations between successive arrows. A different splitting adds maps f and g from the two M spaces to the corresponding N spaces. In the new coordinates C becomes C+Bf−gA. To see the signs, lift a vector using f, apply the old matrix, and subtract the chosen lift g of its target image.

## The differential

Take the direct sum of the two spaces of vertex maps, and map (f,g) to Bf−gA. Its kernel is Hom(M,N), by the definition of a commuting square. Its cokernel classifies the extensions. Every choice of splittings changes the extension parameter by an image vector, and any isomorphism fixing subobject and quotient has just this triangular form at both vertices. The zero coset means a splitting can make C zero. Addition of extension classes agrees with vector addition of these blocks. Indeed take the direct sum of two extensions, pull back along the diagonal of M, and push out along addition on N. On a lifted vector the two off-diagonal entries become their sum.

The one-dimensional calculation makes the dependence on coordinates explicit.
-/

def qrShift (A B C f g : Int) := C+B*f-g*A

/-!

**Lemma 65.1 · Repeated changes of splitting.** Two changes are the single change obtained by adding the two pairs of vertex maps.

**Proof.** Expand the change twice. The old parameter occurs once, and each change adds a source term and subtracts a target term. Distribute over the two sums of coordinates.
-/

theorem qrSuccessive (A B C f g u v : Int) :
    qrShift A B (qrShift A B C f g) u v =
      qrShift A B C (f+u) (g+v) := by
  simp only [qrShift, Int.mul_add, Int.add_mul]
  omega

/-!

**Exercise 65.2 · Killing the extension block.** In scalar coordinates show how to kill C if B is one, and how to do it if A is one. If both are zero, what can a change accomplish?

**Solution.** For B equal to one choose f equal to minus C and g zero. For A equal to one take f zero and g equal to C. With both zero the parameter is fixed. This last case models the missing incoming and outgoing maps in an extension of S by T.
-/

theorem qrZeroClass (A B C f g : Int) :
    qrShift A 1 C (-C) 0 = 0 ∧ qrShift 1 B C 0 C = 0 ∧
    qrShift 0 0 C f g = C := by
  simp [qrShift]
  omega

/-!
## The Euler form sees orientation

Write the dimension vectors of M and N as (m,n) and (u,v). The space of vertex maps has dimension mu+nv, while the space of possible C has dimension mv. Subtracting the rank of the same differential from each gives

dim Hom(M,N) − dim Ext¹(M,N) = mu + nv − mv.

Call the right hand side the Euler form. The cross term involves the source of M and target of N in that order. In particular the value on S,T is minus one, and the value on T,S is zero. There are no maps between these distinct simples. Thus the extension space for S by T is a line and the reverse extension space vanishes. The middle terms for all nonzero parameters are isomorphic to P by rescaling. Keeping the two endpoints identified prevented that rescaling in the extension calculation.

**Proposition 65.3 · Cancellation of the differential rank.** If r is the common rank bounded by the two space dimensions, subtracting it from both dimensions leaves their difference unchanged. Express this as an equality of natural sums.

**Proof.** Add the original codomain dimension to the kernel dimension and the original domain dimension to the cokernel dimension. Each result is the sum of the original dimensions less the same admissible rank.
-/

theorem qrEuler (m n u v r : Nat)
    (a : r ≤ m*u+n*v) (b : r ≤ m*v) :
    (m*u+n*v-r)+m*v = (m*v-r)+(m*u+n*v) := by
  omega

/-!
-/

def qrForm (m n u v : Int) := m*u+n*v-m*v

/-!
The formula uses integers so that the orientation can give a negative value even on dimension vectors.

**Exercise 65.4 · Reversal and a quadratic form.** Add the two Euler forms obtained by interchanging the arguments, and evaluate the original form on a single vector twice. Check that twice this latter value is the sum of the squares of the two coordinates and the square of their difference.

**Solution.** The two cross terms in the sum are mv and un with negative signs. On the diagonal they coincide. Expanding the last square gives a second copy of each coordinate square and the required negative double product.
-/

theorem qrQuadraticForm (m n u v : Int) :
    qrForm m n u v + qrForm u v m n =
      2*(m*u+n*v)-m*v-u*n ∧
    2*qrForm m n m n = m*m+n*n+(m-n)*(m-n) := by
  unfold qrForm
  rw [Int.mul_comm u m, Int.mul_comm v n]
  constructor
  · omega
  · simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm n m]
    omega

/-!
# 66. Multiplication by counting subobjects

Change the ground field to a finite field with q elements. We can count subrepresentations without choosing bases in them. For representations M,N,L put g(M,N,L) equal to the number of subrepresentations U of L isomorphic to N for which the quotient is isomorphic to M. Each isomorphism of L transports subobjects bijectively, so the number depends only on the three isomorphism classes.

Write u(M) for the basis element belonging to M. Over the rational numbers multiply u(M) by u(N) by summing g(M,N,L)u(L) over L. The subobject is on the right. We use the untwisted Hall product unless we explicitly introduce a factor. Only dimension vector dim M plus dim N can occur. With fixed dimensions over a finite field there are finitely many matrices at the arrows, hence finitely many terms.

## Why parentheses disappear

Compute the coefficient of L in a product with successive factors M,N,P. When the first two are multiplied first, choose U in L of type P. In L/U choose a subobject of type N with quotient M. Pull that subobject back to V in L. We now have a flag U inside V inside L with successive factors P,N,M from bottom to top.

Conversely the flag gives the same choices by taking the image in L/U. If the last two factors are multiplied first, choose V in L with quotient M and U inside V of type P with quotient N. This is exactly the same set of flags. Partitioning it in the two ways proves associativity. The class of the zero object is a unit, since the only subobjects that can occur in the two products are the whole object and zero respectively.

To isolate the pullback step, use a surjection p from a type X to Y. A set downstairs gives the subset of X whose members map into it. Every fiber is either entirely in that subset or entirely outside. We formalize this with predicates rather than enumerating vector spaces.
-/

def qrSat {U V : Type} (p : U → V) (d : U → Prop) :=
  ∀ x y, p x = p y → d x → d y

def qrImage {U V : Type} (p : U → V) (d : U → Prop) (v : V) :=
  ∃ x, d x ∧ p x = v

/-!

**Theorem 66.1 · The two inverse operations.** The image of the inverse image of a predicate along a surjection is the original predicate. The inverse image of the image of a saturated predicate equals that predicate.

**Proof.** In the first direction a witness upstairs gives the desired downstairs property by substitution. To go back choose a preimage using surjectivity. In the second assertion an image witness has the same projection as the chosen point, hence gives membership by saturation. Conversely use the point itself as witness.
-/

theorem qrCorrespondence {U V : Type} (p : U → V)
    (onto : ∀ v, ∃ x, p x = v) (d : U → Prop) (k : V → Prop)
    (h : qrSat p d) :
    (∀ v, qrImage p (fun x => k (p x)) v ↔ k v) ∧
    (∀ x, qrImage p d (p x) ↔ d x) := by
  constructor
  · intro v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hv
      obtain ⟨x,e⟩ := onto v
      exact ⟨x,by change k (p x); rw [e]; exact hv,e⟩
  · intro x
    constructor
    · rintro ⟨y,hy,e⟩
      exact h y x e hy
    · exact fun hx => ⟨x,hx,rfl⟩

/-!
In the application to vector spaces any subspace containing the kernel is saturated because two lifts differ by a kernel vector. This applies vertex by vertex. Inverse images and images of subrepresentations are preserved by each arrow, using the defining commuting squares. Thus the set calculation really does give the bijection of subobject flags needed above.

**Exercise 66.2 · Isomorphism counts would overcount.** Suppose a subobject U is isomorphic to N and choose one isomorphism f from N to U. Show that composing f with distinct endomorphisms of N gives distinct maps. Explain how this affects a count by embeddings.

**Solution.** Cancel the chosen isomorphism on the left. Moreover every isomorphism to U is obtained by composing f with an automorphism, by applying its inverse. Embeddings with that fixed image are therefore counted once per automorphism of N.
-/

theorem qrCancelEmb {U V : Type} (f : U → V) (back : V → U)
    (h : ∀ x, back (f x) = x) (a b : U → U)
    (e : f ∘ a = f ∘ b) : a = b := by
  funext x
  have k := congrArg back (congrFun e x)
  simpa only [Function.comp_apply,h] using k

/-!
## The first two products

On the quiver with one arrow, the only possible middle terms of dimension (1,1) are the zero map and a nonzero map. Denote their classes by Z and P. In either representation the full target and zero source form a unique subrepresentation T, with quotient S. Conversely a subrepresentation S consisting of the full source and zero target exists only for the zero arrow. Consequently

u(S)u(T) = u(Z)+u(P),    u(T)u(S) = u(Z).

The commutator recovers the indecomposable arrow. In characteristic zero the same orbit distinction appeared in Chapter 65 as a single nonzero extension orbit together with its origin. Finite counting has turned it into a multiplication rule.

**Lemma 66.3 · The subobject test.** Encode the two possible arrow ranks by a bit. With a full source line and zero target, the arrow respects the chosen subspaces exactly when the rank bit is false. The opposite subspace choice is always allowed.

**Proof.** The arrow is required to vanish on the entire source in the first case. In the second case it is applied only to zero. Encode the sole forbidden configuration by the simultaneous presence of the source and the arrow and absence of the target.
-/

theorem qrSubtest (r : Bool) :
    let allowed := fun (x y : Bool) => !(x && r && !y)
    (allowed true false = true ↔ r = false) ∧
    allowed false true = true := by
  cases r <;> decide

/-!

**Exercise 66.4 · Recover a coefficient by subtraction.** In the free abelian group on Z and P take the two coefficient pairs just computed. Show that an arbitrary combination of the two products determines both coefficients of the combination.

**Solution.** The P coordinate gives the first coefficient. Subtract it from the Z coordinate to recover the second. In particular the two products form an integral basis in this degree.
-/

theorem qrHallBasis (a b : Int) :
    let read := (a+b,a)
    (read.2,read.1-read.2) = (a,b) := by
  simp
  omega

/-!
# 67. Counting a flag in two orders

There is an efficient calculation in dimension (2,1) that reveals the parameter of a quantum group. Continue to write S and T for the simples at the source and target of a single arrow. For this chapter abbreviate u(S) and u(T) by the same letters. In a product read the bottom subobject from the right. We will compare the three words SST, STS and TSS.

A nonzero map from a plane to a line has rank one and a kernel line. A zero map has the full plane as kernel. In the plane there are q+1 lines, since each of the q squared minus one nonzero vectors is on exactly one line and each line contributes q−1 such vectors. These observations supply every coefficient we need.

## Three kinds of flags

For SST the bottom T is forced. Once the entire target is included, any line at the source can be chosen next. Both arrow ranks therefore give q+1 flags.

For STS first choose a line in the kernel, then add the entire target, leaving a simple quotient at the source. The number is q+1 at rank zero and one at rank one.

For TSS both steps at the source must occur before the target is added. The entire plane must therefore lie in the kernel. Rank one contributes zero. At rank zero one may choose the intermediate source line freely.

Represent a coefficient vector in the order rank zero, rank one. Use integers to allow subtraction. The formulas make sense at general integer q even though the counting interpretation uses a finite field.
-/

def qrFirst (q : Int) := (q+1,q+1)
def qrMiddle (q : Int) := (q+1,(1:Int))
def qrLast (q : Int) := (q+1,(0:Int))

def qrCombination (q x y z : Int) : Int × Int :=
  let f := qrFirst q
  let g := qrMiddle q
  let h := qrLast q
  (x*f.1+y*g.1+z*h.1,x*f.2+y*g.2+z*h.2)

/-!

**Theorem 67.1 · The relation in degree (2,1).** The first word minus q+1 times the middle word plus q times the last word has both coefficients zero.

**Proof.** At rank zero the common factor q+1 multiplies 1−(q+1)+q. At rank one only the first two words contribute, and the q+1 flags are canceled by q+1 copies of the single flag.
-/

theorem qrSerre (q : Int) :
    qrCombination q 1 (-(q+1)) q = (0,0) := by
  simp only [qrCombination, qrFirst, qrMiddle, qrLast,
    Prod.mk.injEq, Int.neg_mul, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_zero]
  omega

/-!

**Exercise 67.2 · Is there another relation?** At positive integral q characterize the coefficients x,y,z of all vanishing combinations.

**Solution.** Rank one forces y to equal −x(q+1). Rank zero gives (x+y+z)(q+1) = 0. Cancel the positive factor and substitute the first equation to obtain z = xq. Thus every solution is an integer multiple of the relation just proved.
-/

theorem qrAllRelations (q x y z : Int) (h : 0 < q)
    (e : qrCombination q x y z = (0,0)) :
    y = -(x*(q+1)) ∧ z = x*q := by
  simp only [qrCombination, qrFirst, qrMiddle, qrLast,
    Prod.mk.injEq, Int.mul_one, Int.mul_zero] at e
  have k : (x+y+z)*(q+1) = 0 := by
    rw [Int.add_mul, Int.add_mul]
    exact e.1
  have a := Int.mul_eq_zero.mp k
  rw [Int.mul_add, Int.mul_one] at e ⊢
  omega

/-!
## The Euler twist

Adjoin a parameter v with v squared equal to q. Change the product on homogeneous factors of dimension vectors α and β by multiplying its old value by v raised to the Euler form of α,β in that order. Extend bilinearly. The exponent accumulated on any triple is the sum over its ordered pairs, independent of the parentheses. This follows by bilinearity, so the twist preserves associativity. The explicit two-vertex calculation follows.
-/

def qrTw (x y : Int × Int) := qrForm x.1 x.2 y.1 y.2
def qrSum (x y : Int × Int) := (x.1+y.1,x.2+y.2)

/-!

**Proposition 67.3 · Associativity of the twist.** The exponents on the two products of three dimension vectors agree.

**Proof.** Expand the sums of vectors in the Euler form. The three ordered cross terms occur once each and with the same signs on both sides.
-/

theorem qrTwistLaw (a b c : Int × Int) :
    qrTw a b + qrTw (qrSum a b) c =
      qrTw b c + qrTw a (qrSum b c) := by
  simp only [qrTw, qrForm, qrSum, Int.add_mul, Int.mul_add]
  omega

/-!

**Exercise 67.4 · The symmetric coefficient.** Compute the three exponents for SST, STS and TSS. Use them to write the twisted relation.

**Solution.** The S,S pair contributes one. Every S before T contributes minus one, and T before S contributes zero. Thus the exponents are minus one, zero and one. In twisted notation the three coefficients become v, −(q+1) and q divided by v. Divide by v and use q = v². The resulting relation has coefficients one, −(v+v⁻¹), one. This is the quantum Serre relation in this orientation.
-/

theorem qrThreePowers :
    let s : Int × Int := (1,0)
    let t : Int × Int := (0,1)
    let exponent := fun a b c => qrTw a b + qrTw (qrSum a b) c
    (exponent s s t,exponent s t s,exponent t s s) =
      (-1,0,1) := by
  decide

/-!
# 68. A basis ordered by extensions

Keep the untwisted Hall product over a fixed finite field. We will show directly that S and T generate the full algebra for the single-arrow quiver over rational coefficients. This result does not require a comparison theorem with quantum groups. It depends on a particularly convenient order in which successive extensions must split.

## Choosing the order

Use the product with all copies of T first, then P, then S. Reading from the right, one puts the source-only subobject at the bottom. An extension with such a subobject splits. Indeed choose a complement to the subspace at the source, and take the whole target in the complement representation. The arrow vanishes on the bottom space by the subobject condition. The chosen complement is automatically a subrepresentation because it has full target.

At the other end a quotient supported only at the target also splits. Take a complement to the subobject at the target and zero source. The image of the whole source already belongs to the subobject at the target. Finally an extension of an identity arrow by another identity arrow is an isomorphism, by solving the block triangular equations or applying the short five lemma at the vertices. Its type is a sum of P copies.

These arguments show every middle term for an ordered word is the direct sum indicated by its letters, provided the intermediate extensions within the two simple blocks split. The latter follows from ordinary vector space splitting. The coefficient of this direct sum is strictly positive because it has a coordinate flag in the requested order. Each basis element is a nonzero rational multiple of one such product. Chapter 66 already expresses P as the commutator of the two generators.

## How large is the positive coefficient?

Write a,b,c for the numbers of S,P,T summands. In the representation of this type, the bottom source-only subspace of dimension a is the entire kernel. A flag of its lines and higher subspaces contributes the number of complete flags in an a-dimensional space. In the quotient, the P block has all the remaining source and exactly its image at the target, so a flag there is determined by a complete flag in the b-dimensional source. The remaining target quotient contributes a flag in dimension c. The three choices are independent.

Let F(n) be the number of complete flags in dimension n. Choosing a line first and continuing in the quotient gives F(0)=1 and F(n+1) equal to F(n) times 1+q+⋯+qⁿ. We define that line count recursively to avoid division.
-/

def qrLines (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+q*qrLines q n

def qrFlags (q : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => qrLines q (n+1)*qrFlags q n

/-!

**Proposition 68.1 · The line polynomial.** For every natural n, q times the line count plus one equals the line count plus q to the power n.

**Proof.** At zero both sides give one. At a successor multiply the old identity by q, distribute the product and add one. The power becomes the next power and the other terms combine by the defining recurrence.
-/

theorem qrGeometric (q n : Nat) :
    q*qrLines q n+1 = qrLines q n+q^n := by
  induction n with
  | zero => simp [qrLines]
  | succ n ih =>
    have k := congrArg (fun a => q*a) ih
    simp only [Nat.mul_add, Nat.mul_one] at k
    rw [qrLines, Nat.pow_succ, Nat.mul_comm (q^n)]
    simp only [Nat.mul_add, Nat.mul_one]
    omega

/-!

**Lemma 68.2 · Safe division.** Each flag count is strictly positive at every natural q, hence so is the coefficient obtained by multiplying three of them.

**Proof.** Induct on the dimension. The next factor is one plus a nonnegative number and the base case is one. Use positivity of products three times, including the product in the inductive step.
-/

theorem qrCoefficient (q a b c : Nat) :
    0 < qrFlags q a * qrFlags q b * qrFlags q c := by
  have pos : ∀ n, 0 < qrFlags q n := by
    intro n
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      rw [qrFlags, qrLines]
      exact Nat.mul_pos (by omega) ih
  exact Nat.mul_pos (Nat.mul_pos (pos a) (pos b)) (pos c)

/-!

**Exercise 68.3 · A factor that counts more than one flag.** Compute the ordered word coefficient for two copies of each of S,P,T over the field with two elements. Explain why using a basis rather than a flag in a two-dimensional space would change the count.

**Solution.** There are three choices of a line in each plane. The product is twenty-seven. An ordered basis would require choosing a nonzero vector and a second vector outside its span. There are six such bases. Each line therefore occurs twice if one records a basis.
-/

theorem qrTwentySeven :
    qrFlags 2 2 * qrFlags 2 2 * qrFlags 2 2 = 27 ∧
    (4-1)*(4-2) = 2*qrFlags 2 2 := by
  decide

/-!

**Exercise 68.4 · Specialize to one.** Formally put q equal to one in the line recurrence. Show the line polynomial becomes n. What does this do to the ordered word coefficient?

**Solution.** Each step now adds one and the starting value is zero. The flag recurrence thus multiplies successively by the ordinary positive integers. The coefficient specializes to a factorial for each of the three blocks, multiplied together. This is a polynomial specialization, with no field of size one assumed.
-/

theorem qrAtOne (n : Nat) : qrLines 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qrLines, ih, Nat.one_mul, Nat.add_comm]

/-!
# 69. The reverse arrow in the cotangent space

The cotangent space of Hom(U,V) is identified by the trace pairing with Hom(V,U). Thus even if the quiver has only one arrow, its cotangent bundle naturally carries an arrow in the other direction. Denote the pair by A from U to V and B from V to U. Use the pairing of B with a variation D given by the trace of BD on U.

The infinitesimal variations in the orbit of A are YA−AX, for endomorphisms X of U and Y of V. Differentiate the action from Chapter 61. Pairing with B gives the trace of ABY on V minus the trace of BAX on U, using the rectangular trace identity. Consequently the cotangent moment map in the convention of evaluation on the infinitesimal action is

(A,B) ↦ (−BA,AB).

The zero equations are BA=0 and AB=0. They say exactly that the image of each arrow lies in the kernel of the other. Over each rank orbit this describes its conormal bundle, since it is precisely annihilation of the tangent space computed above. The total zero fiber as a set is the union of these conormal bundles, hence also the union of their closures.

## The smallest crossing of components

For two lines the equations collapse to ab=0. The zero fiber is the union of the two coordinate axes. Over a nonzero forward arrow the reverse arrow must vanish. At zero every reverse arrow is allowed. Both components are lines and neither contains the other. In the next check integer scalars serve to test the zero product argument.
-/

def qrMoment (a b : Int) := (-(b*a),a*b)

/-!

**Proposition 69.1 · The two axes.** The scalar moment pair vanishes precisely on the union of the two coordinate axes.

**Proof.** The second component gives a product equal to zero, forcing a factor to vanish over the integers. Conversely either vanishing factor kills both products.
-/

theorem qrAxes (a b : Int) :
    qrMoment a b = (0,0) ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    exact Int.mul_eq_zero.mp (congrArg Prod.snd h)
  · rintro (rfl | rfl) <;> simp [qrMoment]

/-!

**Exercise 69.2 · Why characteristic is a distraction here.** Test the zero-product implication on the nonzero residue two modulo four. What algebraic assumption breaks?

**Solution.** Two squared is zero modulo four. The implication uses absence of zero divisors, a property of fields even in positive characteristic. The residue ring here is not a field.
-/

theorem qrResidue :
    (2 : Nat) % 4 ≠ 0 ∧ 2*2 % 4 = 0 := by
  decide

/-!
## The fiber over a fixed arrow

For A of rank r, the reverse arrow must kill its image and take values in its kernel. Thus it factors uniquely from the quotient of V by image A to kernel A. Every such map works. The fiber dimension is (n−r)(m−r), and adding the orbit dimension gives mn. Each conormal bundle is irreducible because its base is an irreducible orbit and it is a vector bundle over that orbit. Its closure has that same dimension. Two such closures are distinct because the closures of their projections to the forward space have different maximum ranks. Consequently these are all irreducible components of the reduced zero fiber.

**Lemma 69.3 · The reverse rank constraint.** For fixed nonnegative dimensions m,n and forward rank r, a number s is at most both remaining dimensions exactly when r+s fits into each space, assuming r fits.

**Proof.** Add r to the two inequalities. Conversely remove r using the bounds on the original rank. In the geometric problem a map from the quotient to the kernel of any such rank exists by choosing bases.
-/

theorem qrReverseRank (m n r s : Nat) (a : r ≤ m) (b : r ≤ n) :
    (s ≤ m-r ∧ s ≤ n-r) ↔ (r+s ≤ m ∧ r+s ≤ n) := by
  omega

/-!

**Exercise 69.4 · Dimension of a component.** Use the previous orbit formula to prove that adding the reverse fiber dimension gives the ambient dimension of the forward arrow space, independent of rank.

**Solution.** The four terms of the rectangular product count the three orbit chart blocks and the reverse fiber. Chapter 62 already proved that numerical identity. What was once the missing block of the ambient space has reappeared as the freedom in the conormal direction.
-/

theorem qrConormal (r u v : Nat) :
    qrOrbit r u v + u*v = (r+v)*(r+u) := by
  rw [Nat.mul_comm u v]
  exact (qrChart r u v).2

/-!
# 70. One loop and two kinds of counting

Give one vertex a loop. A representation is a finite dimensional space with an endomorphism. Restrict to nilpotent endomorphisms. A subobject is an invariant subspace, and the nilpotence condition passes to subobjects and quotients. It also passes to extensions. If the quotient is killed by the bth power, that power sends every vector into the subobject. Applying a further a powers kills the result whenever the ath power kills the subobject. The Hall product stays within this category.

Let J(r) be one nilpotent Jordan block of size r. Its invariant subspaces form a chain. To see this, identify the block with the module of polynomials over k in t modulo the ideal generated by t to the power r. A submodule lifts to an ideal containing that power, and its monic generator must divide that power. Thus each dimension between zero and r occurs once.

## A flag as a chain of simple quotients

A complete invariant flag in a nilpotent space has all simple quotients J(1). On a one-dimensional quotient the induced nilpotent endomorphism vanishes, so the flag is also lowered by the endomorphism. Conversely lowering implies invariance. The coefficient of a nilpotent type in the nth power of u(J(1)) is therefore the point count of its Springer fiber over the finite field. This ties the order of subobjects in Chapter 66 to the flags of Chapter 48.

In dimension two the two Jordan types contribute respectively one flag for a single block and q+1 for the zero operator. The second answer counts the entire projective line. In dimension three the type (2,1) is the more interesting case. A flag consists of a line D and a plane H. Put L equal to the image and K equal to the kernel, so L lies in K. Every admissible flag has either H = K or D = L. The two families are projective lines meeting in exactly one flag. There are 2q+1 rational flags. Over the complex numbers the same decomposition gives one point and two affine lines as a paving. The coefficient two in top degree agrees with the number of standard tableaux.

**Proposition 70.1 · A line counted twice.** Summing the two family sizes counts the common flag twice. Removing one copy yields 2q+1. The three-dimensional full flag count factors as the number of possible first lines times q+1.

**Proof.** The first equality adds the two projective line counts and removes one. For the second use the recursion for complete flags twice and simplify the first two line factors.
-/

theorem qrLoopCount (q : Nat) :
    (q+1)+(q+1)-1 = 2*q+1 ∧
    qrFlags q 3 = qrLines q 3*(q+1) := by
  constructor
  · omega
  · simp [qrFlags, qrLines, Nat.add_comm]

/-!

**Exercise 70.2 · Locate the restriction of a power.** Abstract the argument on an extension. If an iterate carries every point into a subset and a second iterate kills every member of that subset, show that the combined operation is constant at the chosen zero.

**Solution.** Apply the second assertion to the image of each point using the first assertion as the membership certificate. In the endomorphism example the composite is the sum-of-exponents power.
-/

theorem qrKill {U : Type} (f g : U → U) (s : U → Prop) (z : U)
    (a : ∀ x, s (f x)) (b : ∀ y, s y → g y = z) (x : U) :
    (g ∘ f) x = z := by
  exact b (f x) (a x)

/-!
## Two readings of an affine paving

Suppose a variety is partitioned by a filtration into affine cells of dimensions d. If the filtration and the isomorphisms with the affine spaces are defined over the finite field, each cell contributes q to the power d to the point count. If the complex variety has the same list of cell dimensions, the compactly supported cohomology has a generator in degree twice d for each cell. Indeed the long exact sequence for the filtration splits into short exact sequences of vector spaces in even degrees, by induction and the compact cohomology of affine space. Odd groups vanish. For a proper variety this also computes ordinary cohomology. A numerical point count alone does not supply that filtration.

**Lemma 70.3 · Fibers of the same shape.** For positive q, the three counts in dimension three, namely one, 2q+1 and the full flag count, are strictly increasing.

**Proof.** The first comparison is immediate. The last number expands to q cubed plus twice q squared plus twice q plus one. The extra terms are positive. Use the fact that q squared is strictly positive to obtain the strict step.
-/

theorem qrLoopOrder (q : Nat) (h : 0 < q) :
    1 < 2*q+1 ∧ 2*q+1 < qrFlags q 3 := by
  have p := Nat.mul_pos h h
  simp only [qrFlags, qrLines, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one, Nat.mul_add, Nat.add_mul]
  omega

/-!

**Exercise 70.4 · Specialization at zero and one.** Substitute zero and one into the three polynomials. What is measured by the second specialization for these paved proper examples?

**Solution.** They all give one at zero. At one they give one, three and six respectively. Evaluating the even-degree cell polynomial at one sums the cell multiplicities and gives the Euler characteristic. Only the single-block fiber consists of just its constant cell.
-/

theorem qrLoopSpecial :
    (1,2*0+1,qrFlags 0 3) = (1,1,1) ∧
    (1,2*1+1,qrFlags 1 3) = (1,3,6) := by
  decide

/-!
# 71. Lattices in a space of Laurent series

Let O be the ring of complex formal power series in t, and let K be its field of fractions. A nonzero Laurent series has a least exponent, its valuation. Dividing by that power of t leaves a series with nonzero constant term. Such a series is invertible by solving for the coefficients of its inverse one degree at a time. Every nonzero ideal of O therefore consists of the multiples of some power of t. Choose an element of least valuation and use its invertible factor to remove all higher terms.

In this chapter a lattice in K to the power n is a free O-submodule of rank n spanning that space over K. Write L₀ for the standard lattice with all n coordinates in O. A basis matrix of a lattice belongs to GL(n,K). Changing that basis multiplies it on the right by GL(n,O). Thus lattices are the complex points of the affine Grassmannian of GL(n), expressed as a quotient by the integral matrix group.

## A finite window

Every lattice is contained in t to the power −N times L₀ for some N. Read the least exponents of its finitely many basis entries. Applying the same argument to the inverse basis matrix gives the other containment, t to the power N times L₀ inside the lattice, after enlarging N. These two bounds replace an infinite set of coefficients by a finite dimensional problem.

Modulo the smaller endpoint, the larger endpoint is a vector space of dimension 2Nn over the complex numbers. Multiplication by t is nilpotent with n Jordan blocks of length 2N when N is positive. A lattice in the window gives an invariant subspace. Conversely take the inverse image of an invariant subspace. Stability under t gives stability under every power series, since only finitely many terms act in the quotient. The inverse image spans and is free of rank n by the submodule theorem over a principal ideal domain. The invariant-subspace condition is closed in each Grassmannian, as is seen by mapping the tautological subspace to the quotient after applying t.

This describes the reduced finite stages needed here. Widening the window embeds a stage as a closed subvariety in the next one. Requiring containment of the old lower endpoint and inclusion in the old upper endpoint gives the closed equations. The increasing union with these embeddings is the ind-variety used below. The one-loop example of Chapter 70 has reappeared in every window.

The following calculation keeps the two endpoints explicit. In each single coordinate an integer s denotes the lattice generated by t to the power s. Larger exponents give smaller lattices.
-/

def saInside (s l u : Int) := l ≤ s ∧ s ≤ u

def saWindow (s u : Int) := u-s

/-!

**Lemma 71.1 · Length in a window.** For exponents l ≤ s ≤ u, the quotient of the lattice at s by the one at u has nonnegative length u−s. Its complement in the length of the full window is s−l.

**Proof.** Use the monomials of degrees s through u−1 as a basis of the first quotient. Those of degrees l through s−1 account for the missing length. Adding the two differences cancels the intermediate endpoint.
-/

theorem saSplit (s l u : Int) (h : saInside s l u) :
    0 ≤ saWindow s u ∧ 0 ≤ saWindow l s ∧
    saWindow s u + saWindow l s = saWindow l u := by
  unfold saInside at h
  unfold saWindow
  omega

/-!

**Exercise 71.2 · Enlarging the window.** Move each endpoint one unit outward, keeping s fixed. Show the length occupied by the lattice increases by one and the ambient length increases by two.

**Solution.** Only the lower lattice endpoint in the quotient, with exponent u, affects the occupied length. Its new exponent is u+1. For the ambient length the other exponent also drops by one. Subtract as indicated.
-/

theorem saEnlarge (s l u : Int) :
    saWindow s (u+1) = saWindow s u+1 ∧
    saWindow (l-1) (u+1) = saWindow l u+2 := by
  unfold saWindow
  omega

/-!
## An integer independent of the window

For a diagonal lattice with exponents a and b the determinant valuation is a+b. A general basis change on the right by GL(2,O) does not change it, since such a determinant is a unit. In a symmetric window the dimension occupied by the diagonal lattice is 2N−a−b. The defect from the standard lattice dimension is exactly the determinant valuation. The next chapter will put every lattice into diagonal form using integral changes on both sides.

**Proposition 71.3 · The defect is stable.** For a pair of exponents the defect computed in any symmetric window has the same value a+b.

**Proof.** Compute the two occupied lengths separately and subtract their sum from twice the positive endpoint. The endpoint terms disappear. The algebraic identity holds even outside a window, although the length interpretation there would be lost.
-/

theorem saIndex (a b n : Int) :
    2*n-(saWindow a n+saWindow b n) = a+b := by
  unfold saWindow
  omega

/-!

**Exercise 71.4 · What multiplication by t loses.** In rank n, shifting every exponent up by one raises the determinant valuation by n. Prove the sum identity for an arbitrary finite list of integer exponents.

**Solution.** There is no contribution from an empty list. At a new entry the extra one accounts for the increase in the length of the list. Apply the identity already obtained for the tail.
-/

theorem saUniform (xs : List Int) :
    (xs.map (fun x => x+1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs h =>
    simp only [List.map, List.sum_cons, List.length_cons,
      Int.natCast_add, Int.natCast_one, h]
    omega

/-!
# 72. Two integers for a lattice orbit

We study the left action of GL(2,O) on lattices. It changes ambient coordinates while preserving L₀. The diagonal lattice with basis t to the power a times the first coordinate vector and t to the power b times the second is denoted L(a,b). We use a ≥ b for the orbit representative. For individual fixed points we will also allow the other order.

## Diagonalization with two pivots

Choose an entry of smallest valuation in an invertible Laurent matrix. Interchange rows and columns to put it in the first position. Divide by its unit factor. Every other entry is an integral multiple of this pivot because the ratios have nonnegative valuation. Integral column and row operations clear the first row and column away from the pivot. The remaining entry is nonzero and still divisible by the pivot in the valuation sense. Remove its unit factor and interchange the two coordinates if needed.

All operations used belong to the integral groups on the left and the right. The smallest entry valuation is unchanged under them. Indeed any new entry is an integral linear combination of old ones, and the same inequality in reverse follows by applying the inverse operations. The sum of the diagonal exponents is the determinant valuation. These two invariants recover both exponents and prove uniqueness.

**Theorem 72.1 · The two invariants suffice.** For ordered integer pairs, equality of the smaller entries and of the sums forces equality of the two pairs.

**Proof.** The order identifies each minimum as the second coordinate. Subtract the equal second coordinates from the equal sums to obtain equality of the first coordinates.
-/

theorem saTwoInvariants (a b c d : Int) (p : b ≤ a) (q : d ≤ c)
    (h : min a b = min c d) (k : a+b = c+d) :
    (a,b) = (c,d) := by
  apply Prod.ext <;> dsimp <;> omega

/-!
## Dimension of the orbit

Multiplying all coordinates by a common power of t commutes with the left action. It suffices to study L(d,0) for d = a−b. If d is zero the orbit is a point. For d positive these lattices are kernels of surjections from L₀ to O modulo t to the power d. The quotient of L(d,0) has that form, and conversely diagonalization shows a cyclic quotient of length d has precisely the required exponents.

A surjection is specified by two elements of this truncated ring, at least one a unit. Two such maps have the same kernel precisely when they differ by multiplication by a unit of the quotient ring. Both induce isomorphisms from the common quotient, whose ratio is a module automorphism. On the open locus with first entry a unit normalize to (1,u). The d coefficients of u give affine coordinates. Where the second is a unit normalize to (u,1). The transition on the overlap is inversion, a regular operation on units. Thus the orbit is smooth of complex dimension d. It is irreducible since the two affine charts intersect in a dense open subset of each.

Over the field of q elements the first chart contributes q to the power d points. What remains in the second chart has first coordinate divisible by t, giving q to the power d−1 more. This is already different from the point count of a single affine cell.

-/

def saShell (q n : Nat) := q^(n+1)+q^n

/-!
Here n is one less than the orbit dimension.

**Exercise 72.2 · The first three shells.** For q = 3 compute the point counts at d equal to one, two and three. Show that the positive shells grow by the factor q.

**Solution.** Their sizes are four, twelve and thirty-six. Increasing d by one multiplies each term of the sum by q, as long as the original d is positive. We index by d−1 so the point orbit is excluded from the formula.
-/

theorem saShellSizes (q n : Nat) :
    (saShell 3 0,saShell 3 1,saShell 3 2) = (4,12,36) ∧
    saShell q (n+1) = saShell q n*q := by
  constructor
  · decide
  · unfold saShell
    rw [Nat.add_mul, ← Nat.pow_succ, ← Nat.pow_succ]

/-!
## The order of degeneration

The determinant valuation stays fixed in a component of a finite window. The smaller exponent can increase in a limit, since the condition that every entry have valuation at least a specified value is closed. Equivalently the lattice is contained in a fixed power of the standard lattice. This gives a necessary order on orbit closures.

It is also sufficient. For a−b at least two take the family of matrices with diagonal entries t to the powers a−1 and b+1, upper right entry z times t to the power b and lower left entry zero. Its determinant valuation is fixed. At nonzero z the minimum valuation is b, and at zero it becomes b+1. These matrices define an algebraic family of lattices. In a common window their columns and finitely many multiples by t span the corresponding subspaces with constant dimension. Iterating the specialization reaches every allowed pair.

**Proposition 72.3 · One inward step.** For an ordered gap at least two, transferring a unit from first coordinate to second preserves the sum and the order and decreases the dimension by two.

**Proof.** The two coordinate changes cancel in the sum and reinforce each other in the difference. The assumed lower bound ensures the difference remains nonnegative.
-/

theorem saInward (a b : Int) (h : 2 ≤ a-b) :
    a-1+(b+1) = a+b ∧ b+1 ≤ a-1 ∧
    a-1-(b+1) = a-b-2 := by
  omega

/-!

**Exercise 72.4 · No missing step.** Suppose a ≥ b, c ≥ d, the sums agree and d ≥ b. Show that the target is reached by exactly d−b transfers. Verify that each intermediate positive step is allowed.

**Solution.** Put k = d−b. The sum condition gives c = a−k. Before a step numbered i+1 with i smaller than k the gap equals the final gap plus at least two. The prescribed sequence therefore never swaps the order.
-/

theorem saReach (a b c d : Int) (p : d ≤ c)
    (h : a+b = c+d) (k : b ≤ d) :
    0 ≤ d-b ∧ c = a-(d-b) ∧
    ∀ i : Int, 0 ≤ i → i < d-b → 2 ≤ (a-i)-(b+i) := by
  refine ⟨by omega,by omega,?_⟩
  intro i u v
  omega

/-!
# 73. Convolving two elementary modifications

An elementary modification of L₀ is a sublattice L₁ with quotient of length one. It contains tL₀. The choices are lines in the plane L₀ modulo tL₀, so this orbit is a projective line. Repeat the operation starting at L₁. The space of chains L₀ containing L₁ containing L₂ maps to its endpoint L₂. This map is the geometric operation behind a tensor square.

**Figure 73 · An intermediate lattice.** A two-step modification retains an intermediate lattice. Forgetting it produces the total modification, while forgetting the last lattice recovers the first step.

## The geometry of the total space

Over L₁ the second step is a line in L₁ modulo tL₁. These two-dimensional quotient spaces form a vector bundle. For instance in the chart where L₁ modulo tL₀ is generated by the class of (1,z), use the O-basis (1,z),(0,t). The analogous basis on the other chart changes by an integral invertible matrix, and reducing the transition modulo t gives the desired bundle. Its projectivization is a smooth projective surface Y. The endpoint map is proper, since the target is separated.

The quotient L₀/L₂ has length two. Either it is cyclic of length two, giving exponents (2,0), or t kills it, giving (1,1). In the first case the only intermediate line is the image of t in the cyclic quotient. In the second case L₂ is tL₀ and every line in the quotient works. Both types occur. Thus the endpoint map resolves the closure of the two-dimensional orbit and has a single exceptional projective line. The inverse over the open orbit recovers L₁ as L₂+tL₀, a regular operation there since the dimension is constant.

## The finite coefficient

This calculation works over a finite field. For a fixed endpoint of the first type there is one chain. For the second type there are q+1. Counting all chains gives (q+1)². The open orbit has q²+q points, consistent with Chapter 72. These are the coefficients of a convolution of characteristic functions. In the next chapter we will ask why the corresponding multiplicity of the special point in a perverse direct image is one.
-/

def saWays (q : Nat) (cyclic : Bool) :=
  if cyclic then 1 else q+1

/-!

**Proposition 73.1 · Double count the chains.** The total from the two endpoint types equals the product of the numbers of choices at the two successive steps.

**Proof.** Multiply the open orbit count by one and add q+1 for the special endpoint. Expanding the square gives the same sum.
-/

theorem saTotal (q : Nat) :
    saShell q 1 * saWays q true + saWays q false =
      (q+1)*(q+1) := by
  simp only [saShell, saWays, Nat.pow_succ, Nat.pow_zero,
    Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  <;> simp <;> omega

/-!

**Exercise 73.2 · Check the smallest field.** Over the field of two elements compare the numbers of chains ending at cyclic and noncyclic quotients. Identify the set from the first five chapters that occurs twice.

**Solution.** There are six open endpoints with unique intermediate choices and three chains over the special endpoint. The first step ranges over the three lines of a binary plane. At the special endpoint the same set of lines appears as the entire fiber.
-/

theorem saBinary :
    saShell 2 1 = 6 ∧ saWays 2 false = 3 ∧
    saShell 2 1 + saWays 2 false = 9 := by
  decide

/-!
## Why there is only one invariant line

In the cyclic quotient choose a basis e,f in which t sends f to e and e to zero. Any invariant line must support a nilpotent operator, hence the zero operator. It therefore lies in the kernel, the line spanned by e. The next computation identifies that kernel in coordinates. In the zero operator case all three binary lines are allowed.

**Lemma 73.3 · The cyclic kernel.** The vector with coordinates a,b in the binary model belongs to the kernel exactly when b is zero.

**Proof.** Applying t gives the pair b,0. This equals zero exactly when its first coordinate vanishes. The original first coordinate never enters the test.
-/

theorem saJordan (p : Bool × Bool) :
    (p.2,false) = (false,false) ↔ p.2 = false := by
  simp

/-!

**Exercise 73.4 · A codimension test.** Check the semismall inequality on both strata using their dimensions and fiber dimensions. Does the strict boundary condition for a small resolution hold?

**Solution.** The open stratum has dimension two with point fibers. The special point has dimension zero and a one-dimensional fiber. Both sums of stratum dimension and twice fiber dimension equal two, so the map is semismall with a second relevant stratum.
-/

theorem saRelevant :
    let dim := fun b : Bool => if b then 2 else 0
    let fiber := fun b : Bool => if b then 0 else 1
    (∀ b, dim b + 2*fiber b = 2) ∧
    ¬ 2*fiber false < 2 := by
  decide
/-!
# 74. Where did the other class go?

A line over the special lattice contributes two ordinary cohomology classes. Yet only one copy of the simple perverse sheaf supported at that point occurs. This difference is the key to reading geometry as a tensor product.

## Separate a summand from a stalk

Write f for the endpoint map, X for the orbit closure, o for the endpoint tL₀ and P for the derived direct image of the rational constant sheaf on Y shifted by two. We use the semismall decomposition theorem of the earlier chapters. Both strata are relevant. Over the smooth open orbit the local system has rank one and is trivial by the isomorphism there. Over o the top homology of the fiber is one-dimensional with basis the fundamental class. The local system on a point carries no monodromy. Thus P is a direct sum of IC on X and one skyscraper sheaf at o in degree zero. The splitting is taken over the rationals.

Proper base change identifies the stalk of P at o with the shifted cohomology of the projective line. Its two classes occur in degrees −2 and zero. The skyscraper term exhausts degree zero. The remaining stalk of IC consists of one class in degree −2. This subtraction used a theorem. Stalk dimensions alone would give no reason to split the object.
-/

def saAtOrigin (i : Int) :=
  (if i = -2 then 1 else 0 : Nat) + (if i = 0 then 1 else 0)

/-!

**Lemma 74.1 · Remove the point contribution.** If a graded dimension function d together with one point in degree zero realizes the computed stalk, then d is the indicator of degree −2.

**Proof.** In every integer degree subtract the same finite dimension from the two sides. Natural addition admits cancellation, so there is no ambiguity even when the remainder is zero.
-/

theorem saSubtract (d : Int → Nat)
    (h : ∀ i, d i + (if i = 0 then 1 else 0) = saAtOrigin i) :
    ∀ i, d i = if i = -2 then 1 else 0 := by
  intro i
  exact Nat.add_right_cancel (h i)

/-!
## A global computation

Use the projective bundle formula on Y. The pullback of the base point class gives a degree two generator and the first Chern class of the relative hyperplane line bundle gives a second one. Together with the unit and the product of the two degree two generators they form an additive basis. This argument needs no trivialization of the projective bundle over the whole base. The twisted relation in the ring can change the square of the relative class.

Hypercohomology of P therefore has dimensions one, two, one in degrees −2, zero, two. Removing the point summand gives one, one, one. Retaining the grading lets us distinguish what happens at the middle weight of the prospective tensor product.
-/

def saSquareSeries (z : Nat) := (1+z)*(1+z)
def saWideSeries (z : Nat) := 1+z+z*z

/-!

**Proposition 74.2 · A graded splitting.** In the variable that counts ordinary degree two before shifting, the product series is the sum of the three-term series and one copy of the middle monomial.

**Proof.** Multiply the two factors of 1+z. There are two ways to choose precisely one z. Keep one of these copies in the long series and separate the other.
-/

theorem saSeries (z : Nat) :
    saSquareSeries z = saWideSeries z + z := by
  simp only [saSquareSeries, saWideSeries, Nat.add_mul,
    Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-!

**Exercise 74.3 · A misleading evaluation.** Evaluate both sides of the splitting at z equal to one. Give a different decomposition with the same total dimensions three and one. How does the grading distinguish them?

**Solution.** The total dimension is four. One could assign the unit to the isolated piece and the remaining two middle classes and the top class to the larger piece. At z equal to two the proposed larger piece would have value eight. The actual value is seven. Moreover a point summand of a perverse sheaf must be concentrated in degree zero in the shifted convention.
-/

theorem saWrongSeries :
    saSquareSeries 1 = 4 ∧ saWideSeries 1 = 3 ∧
    2*1 + 1*1 = 3 ∧ saWideSeries 2 ≠ 2*2 + 2*2 := by
  decide

/-!
## The symmetric and alternating pieces

For a two-dimensional vector space V the invariant tensors under transposition span the two pure squares and the symmetric mixed term. The alternating subspace is generated by the difference of the mixed tensors and carries the determinant. We will identify the two geometric summands with these representations via Satake. A numerical coincidence of dimensions alone cannot identify the symmetry constraint. Even the ordinary commutativity of cohomology introduces a sign when both degrees are odd.

**Exercise 74.4 · A factor of two.** In the mixed two-dimensional space take the sum and the difference of the two coordinates. Compute the effect of applying this change again and explain why the calculation warns us about characteristic two.

**Solution.** The second change gives twice each original coordinate. In a field where two is invertible we recover both coordinates. In characteristic two the sum and difference agree and the change has a nontrivial kernel. The rank-one subspace generated by the alternating vector can then lie in the symmetric subspace.
-/

theorem saMixed (x y : Int) :
    (x+y)+(x-y) = 2*x ∧ (x+y)-(x-y) = 2*y := by
  omega

/-!
# 75. Longer chains and two-row tableaux

Take n successive modifications of length one starting at L₀. Record the final lattice L. Its quotient has a nilpotent operator given by multiplication by t. We have encountered its flags before, even though the space on which we started is infinite-dimensional.

## A finite fiber

All chains contain t to the power n times L₀. They therefore live in a finite window. The iterated projective bundle construction makes the chain space smooth of dimension n and the endpoint map proper. Fix L of exponents (a,b) with a+b=n and a at least b. Reverse the intermediate quotients by L. These give a complete flag in L₀/L. Stability means that t sends every term into itself. Since each successive quotient has dimension one and t acts nilpotently, the image actually falls in the preceding term. Conversely inverse images in L₀ recover all intermediate lattices. Both constructions are regular on the corresponding flag varieties.

This identifies the fiber with the type A Springer fiber of Jordan type (a,b), suppressing the zero part when b vanishes. The column lengths of this partition are two repeated b times followed by a−b ones. The type A dimension formula gives b. The corresponding orbit has dimension a−b, so twice the fiber dimension fills its codimension exactly. Existence of a stable flag also proves surjectivity onto every such orbit.
-/

def saOrbitDim (a b : Nat) := a-b

/-!

**Theorem 75.1 · Every two-row stratum is relevant.** For a at least b, the sum of the orbit dimension a−b and twice the fiber dimension b equals the length of the chain.

**Proof.** Separate the b columns of length two. The remaining a−b boxes each contribute one to the orbit dimension. Counting boxes proves the equality.
-/

theorem saAllRelevant (a b : Nat) (h : b ≤ a) :
    saOrbitDim a b + 2*b = a+b := by
  unfold saOrbitDim
  omega

/-!
## Which local systems occur?

The group acting on the window is the group of invertible matrices over the truncated polynomial ring. A stabilizer in a diagonal basis is the open set of invertible elements in a linear subspace of endomorphisms preserving L. Indeed inclusion of the subspace represented by L implies equality for an invertible endomorphism. This open set contains the identity and is irreducible over the complex numbers. Its action on the finite set of components is trivial. Transport by the orbit action now gives constant top homology systems. Equivalently the orbit map admits local analytic sections and their overlaps act trivially on the indicated basis.

By semismall decomposition the multiplicities are the numbers of top components. The type A component theorem counts these by standard tableaux. To compute them independently, read the row numbers of 1 through n. Each initial segment has at least as many first-row letters as second-row letters. Conversely any word with that condition reconstructs a tableau by appending each entry at the end of its indicated row.
-/

def saPaths : Nat → Nat → Nat
  | 0, h => if h = 0 then 1 else 0
  | n+1, 0 => saPaths n 1
  | n+1, h+1 => saPaths n h + saPaths n (h+2)

/-!

**Lemma 75.2 · Last step at the wall.** A nonnegative path of positive length ending at zero must have ended its previous step at height one. A path ending at positive height h+1 has two possible predecessor heights.

**Proof.** Give the first row increment one and the second row increment minus one. Delete the last letter. At zero the predecessor minus one is forbidden. Else either possible predecessor is legal and restoring the specified last letter is unique. These bijections justify the two clauses of the recurrence.
-/

theorem saRecursion (n h : Nat) :
    saPaths (n+1) 0 = saPaths n 1 ∧
    saPaths (n+1) (h+1) = saPaths n h + saPaths n (h+2) := by
  exact ⟨rfl,rfl⟩

/-!

**Exercise 75.3 · Four changes.** Determine the multiplicities at the three possible endpoints for length four. Identify the two tableaux contributing at height zero.

**Solution.** Heights four, two and zero have multiplicities one, three and two. At height zero the row words are 1122 and 1212. Starting with 2 violates the prefix condition, as does the prefix 122. There are no other choices.
-/

theorem saFourth :
    (saPaths 4 4,saPaths 4 2,saPaths 4 0) = (1,3,2) := by
  decide

/-!

**Exercise 75.4 · An impossible endpoint.** Show that the recurrence assigns zero to any final height larger than the length even if the parity agrees.

**Solution.** A path gains at most one unit at each step. Induct on the number of steps. If the endpoint is too high then even its lower predecessor is too high for the shorter path.
-/

theorem saTooHigh (n h : Nat) (hh : n < h) : saPaths n h = 0 := by
  induction n generalizing h with
  | zero => simp [saPaths,Nat.ne_of_gt hh]
  | succ n ih =>
    cases h with
    | zero => omega
    | succ k =>
      rw [saPaths, ih k (by omega), ih (k+2) (by omega)]
/-!
# 76. The character calculation

Assign variables x and y to the two diagonal entries of a torus element in GL₂. The character of the standard representation V is x+y. For integers a at least b at least zero write S(a,b) for the character of the symmetric power of degree a−b twisted by determinant to the power b. It is the sum of the monomials x to the power a−j times y to the power b+j for j from zero through a−b.

## A calculation with two ends

Multiply S(a,b) by x+y. The x part begins at the new highest term. The y part ends at its opposite. In between each term occurs twice. Taking out one full string leaves exactly the inner string S(a,b+1) if a exceeds b. When a equals b there is no inner string. The full string is S(a+1,b). This proves precisely the walk rule of Chapter 75.

For a proof at the level of representations take multiplication from V tensor Symᵈ V onto Symᵈ⁺¹ V. It is surjective by the monomial basis. For d positive send the tensor of u wedge v and a polynomial f of degree d−1 to u tensor vf minus v tensor uf. This alternating expression defines an equivariant map into the kernel. In a basis u,v its first coordinate is vf, so the map is injective. The kernel has dimension d, exactly that of Symᵈ⁻¹ V. Over characteristic zero polarization splits multiplication by sending a pure power to its first factor tensored with the remaining power and extending by the normalized sum over the possible first factors. Tensor the whole sequence by the determinant power b.
-/

def saString (x y : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => x^(d+1) + y * saString x y d

/-!

**Proposition 76.1 · The two strings.** For positive degree d+1, multiplying the symmetric character by the standard character gives the next symmetric character plus xy times the character of degree d.

**Proof.** Use the recursion that removes the pure x term. The y multiple of the old character already occurs on both sides. Expanding the x multiple leaves the next pure power and xy times the shorter character.
-/

theorem saPieri (x y d : Nat) :
    (x+y)*saString x y (d+1) =
    saString x y (d+2) + x*y*saString x y d := by
  change (x+y)*(x^(d+1) + y*saString x y d) =
    x^(d+2) + y*(x^(d+1) + y*saString x y d) +
      x*y*saString x y d
  rw [Nat.add_mul, Nat.mul_add x, Nat.pow_succ x (d+1)]
  rw [Nat.mul_comm x (x^(d+1)), ← Nat.mul_assoc]
  ac_rfl

/-!

**Exercise 76.2 · The determinant wall.** Verify the degree zero boundary of the multiplication rule. Explain why blindly using a second copy at this wall would spoil the next step of the walk.

**Solution.** Degree zero has character one. Its product with the standard character is exactly the degree one string. A fictitious reflected path would enter height one twice from height zero and the total dimension at the first step would already be four.
-/

theorem saPieriBoundary (x y : Nat) :
    (x+y)*saString x y 0 = saString x y 1 := by
  simp [saString]

/-!
## Count a weight, then subtract

In V to the tensor power n, the weight (n−b,b) has dimension the binomial coefficient for choosing b positions among n. Take b at most half of n. Every string of total degree n that reaches this weight contributes once. All except the string starting here also reach the previous weight (n−b+1,b−1). Subtraction gives the multiplicity of the string starting here as the difference of the two binomial coefficients, interpreting the previous coefficient as zero for b zero.

There is a path proof. Among all words with b down steps, reflect the portion up to and including the first visit to −1 for every offending word. The resulting word has b−1 down steps. It ends at positive height, so reflecting the portion through its first visit to one inverts the operation. This argument works on the wall as well.

**Lemma 76.3 · Subtraction at a weight.** Suppose the outer strings contributing to a weight have total multiplicity m. If the full dimension is u and each new string contributes once, the new multiplicity is u−m.

**Proof.** The dimension counts the disjoint contributions of previously present and new strings. Cancel m using the given sum, which also guarantees the natural subtraction is exact.
-/

theorem saNewStrings (m u fresh : Nat) (h : u = m+fresh) :
    u-m = fresh := by
  omega

/-!

**Exercise 76.4 · A dimension audit.** Compute the four multiplicities for six changes. Verify the total dimension after weighting by the length of each string.

**Solution.** The weight dimensions are 1,6,15,20 on the dominant half. Consecutive differences give 1,5,9,5. The string dimensions are 7,5,3,1. Their weighted sum is 64. The two contributions of size five belong to different highest weights.
-/

theorem saSixth :
    (saPaths 6 6,saPaths 6 4,saPaths 6 2,saPaths 6 0) =
      (1,5,9,5) ∧
    1*7 + 5*5 + 9*3 + 5*1 = 2^6 := by
  decide

/-!
# 77. What geometric Satake asserts

The calculation with two modifications suggests a dictionary. The orbit of (1,0) supplies the standard representation. Its convolution square splits into the objects of (2,0) and (1,1). To make this assertion meaningful we need a category with a tensor product, a symmetry and a choice of which group acts.

## The two categories

Let G be a connected complex reductive group and choose a maximal torus and a Borel subgroup. Write Gr for the quotient of the Laurent series group by the power series group. Work with rational perverse sheaves equivariant for the power series group and supported on finite unions of orbit closures. Finite-dimensional approximations make sense of equivariance and of the proper maps on supports. Orbits are indexed by dominant cocharacters. The simple objects are intersection complexes of their closures, normalized to be perverse.

The characteristic zero geometric Satake theorem of Mirković and Vilonen, building on earlier work, identifies this category under convolution with finite-dimensional rational algebraic representations of the split dual group over the coefficient field. The identification as a symmetric tensor category uses the fusion commutativity constraint with the appropriate parity correction. It sends a simple object to the irreducible of corresponding highest weight. Total cohomology, with its grading forgotten, is identified with the underlying vector space functor. These are inputs to the following deductions. Our lattice calculations verify their consequences in small examples.

The dual root datum exchanges the character and cocharacter lattices and exchanges roots and coroots. This exchange explains how an orbit index becomes a highest weight. In GL₂ the two coordinate lattices look alike. In Chapter 79 we will see how this accident can conceal a distinction.
-/

def saPair (w c : Int × Int) := w.1*c.1+w.2*c.2

/-!

**Lemma 77.1 · Exchange of coordinates.** In dual coordinate bases of rank two, reversing the roles of a character and a cocharacter leaves their integer pairing unchanged.

**Proof.** The pairing evaluates a Laurent monomial on the one-parameter subgroup. Its exponent is the sum of the products of corresponding coordinates. Commute each integer product.
-/

theorem saDualPair (w c : Int × Int) :
    saPair w c = saPair c w := by
  unfold saPair
  rw [Int.mul_comm w.1,Int.mul_comm w.2]

/-!
## Why convolution is a product

An element in the convolution diagram is a modification together with a second modification measured in a frame after the first. Changing that frame acts on the second factor through the power series group. Equivariance allows the external tensor product to descend to this twisted product. Push it forward by the endpoint map, using the perverse normalization on descent. The theorem includes preservation of perversity. Iterated modifications give a common diagram for the two bracketings of a triple, with composition of proper direct images supplying associativity.

For lattices of type (r,r), multiplication by t to the power r is central. Such a modification has one choice and translates every endpoint. Convolution by its skyscraper translates the two exponents by r. The inverse modification has exponent −r in both slots. Thus the determinant and its inverse are visible geometrically, including those components of Gr missing if one only allows sublattices.
-/

def saShift (r : Int) (p : Int × Int) := (p.1+r,p.2+r)

/-!

**Proposition 77.2 · Forestalling a loss of duals.** Translation by a central modification is invertible on pairs of exponents and preserves their difference.

**Proof.** Add r in both slots. Subtracting the new second coordinate from the first cancels r. Adding −r to both recovers the initial pair.
-/

theorem saCentral (r : Int) (p : Int × Int) :
    saShift (-r) (saShift r p) = p ∧
    (saShift r p).1 - (saShift r p).2 = p.1-p.2 := by
  rcases p with ⟨x,y⟩
  simp only [saShift, Prod.mk.injEq]
  omega

/-!

**Exercise 77.3 · Locate the dual.** The highest weight of the dual of the standard GL₂ representation is (0,−1). Realize this by a central translation. Verify that the translated weight remains dominant.

**Solution.** Translate (1,0) by −1. The difference of the entries remains one. This gives the familiar identification of the dual with the standard representation tensored by inverse determinant, constructed by the exterior pairing.
-/

theorem saStdDual :
    saShift (-1) (1,0) = (0,-1) ∧
    (saShift (-1) (1,0)).2 ≤ (saShift (-1) (1,0)).1 := by
  decide

/-!
## Symmetry requires more geometry

At two distinct points of a curve modifications can be exchanged because their supports are disjoint. A family in which the points collide relates this exchange to convolution at one point. Controlling specialization is a real theorem in the fusion construction. Even after it, the graded symmetry on cohomology introduces the Koszul sign. On the single-step projective line both shifted degrees are odd. To identify the ordinary symmetry on the underlying vector spaces one must compensate this sign. Forgetting degrees without considering the symmetry would interchange symmetric and alternating tests.

**Exercise 77.4 · Two odd factors.** On the four pairs of homogeneous basis vectors of the one-step cohomology compute the graded exchange sign, then the result after the parity correction.

**Solution.** Every pair has two odd degrees. Each sign is −1, including on the two diagonal tensors. Multiplication by the component correction −1 restores the unsigned flip on all four.
-/

theorem saOddExchange :
    let deg := fun b : Bool => if b then (1 : Int) else -1
    ∀ i j : Bool, (deg i * deg j) % 2 = 1 ∧
      (-1 : Int) * (-1) = 1 := by
  decide
/-!
# 78. A weight functor under a microscope

The dimension of total cohomology does not remember which torus character should act on a class. In a two-dimensional example we can recover the labels by intersecting the support with orbits of a much larger unipotent group.

## Two intersections

Use the upper triangular Borel. Write N for its unipotent radical. For a pair μ of integers let S(μ) be the orbit of the diagonal lattice of exponents μ under N with Laurent series entries. Unlike the power series group orbit, this orbit remembers the order of the two integers. Its intersection with a bounded support is the locus of interest.

Take the first modification sphere. Over the complex numbers this is a projective line. Its points are the lines in the reduction of L₀ modulo t. The lattice for (1,0) gives the second coordinate line. Upper unipotent matrices with power series entry move this to every line except the first coordinate line. A Laurent entry with a pole sends the generator e₂ outside L₀. Thus the intersection for (1,0) is exactly the affine line. For (0,1) the first generator e₁ remains fixed. Whenever the second generator te₂ is moved inside L₀ its new first coordinate is integral and can be subtracted. The intersection is a point.

There are no other intersections on this support. The determinant exponent must be one, and containment in L₀ implies both exponents are nonnegative from the first generator and the second coordinate of the second generator. The paired roots calculation below explains the different cohomological degrees.
-/

def saWeightDegree (a b : Int) := a-b

/-!

**Lemma 78.1 · Exhaustion of the weights.** Two nonnegative integral exponents of sum one have just two orders. Their pairings with the sum of positive roots have opposite signs.

**Proof.** The first exponent is zero or one and determines the second. The sole positive root is the first coordinate minus the second.
-/

theorem saFirstWeights (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a+b = 1) :
    (a = 1 ∧ b = 0 ∧ saWeightDegree a b = 1) ∨
    (a = 0 ∧ b = 1 ∧ saWeightDegree a b = -1) := by
  unfold saWeightDegree
  omega

/-!
## Compact supports matter

On this support the intersection complex is the constant sheaf shifted by one. Compactly supported cohomology on the affine line has its only class in degree two before shifting. For instance compactify by a point and use relative cohomology of the sphere modulo that point. The point has its only class in degree zero. Thus the two answers occur in degrees one and −1. Ordinary cohomology on the open cell would put both classes in the same degree.

In the weight functor theorem the relevant degree for μ is the pairing of the sum of positive roots with μ. For a spherical perverse sheaf the compactly supported cohomology on S(μ) vanishes outside this degree and the surviving groups give the weight spaces of the total cohomology functor. Our convention takes the positive unipotent and the lattice t raised to μ. Reversing either choice requires checking the sign again.

**Proposition 78.2 · Degrees in a paved example.** Suppose a cell has complex dimension j and carries a constant sheaf shifted by d. If twice j equals d plus the prescribed weight degree k, its compactly supported class is in the prescribed degree.

**Proof.** The compactly supported generator of a complex affine space is in degree twice its complex dimension by orientation. The shift decreases that degree by d.
-/

theorem saCompact (j d k : Int) (h : 2*j = d+k) :
    2*j-d = k := by
  omega

/-!

**Exercise 78.3 · Can the degree identify the weight?** In a fixed determinant component of GL₂ show that equal prescribed degrees force equal weights. Give an example of different weights with the same degree in different components.

**Solution.** Knowing both sum and difference gives twice each coordinate and hence determines both integers. A central translation preserves the difference. In particular the weights (1,0) and (2,1) have degree one but lie in components one and three.
-/

theorem saComponent (a b c d : Int)
    (h : a+b = c+d) (g : saWeightDegree a b = saWeightDegree c d) :
    a = c ∧ b = d := by
  unfold saWeightDegree at g
  omega

/-!

**Exercise 78.4 · Failure in rank two of the root system.** For GL₃ the sum of positive roots has coordinates (2,0,−2). Find two distinct dominant triples with the same sum and the same degree.

**Solution.** Take (4,1,1) and (3,3,0). Each sums to six and the outer coordinates differ by three. The two linear measurements leave a free direction. A total degree by itself cannot replace the geometric weight functors.
-/

theorem saCollision :
    (4 : Int)+1+1 = 3+3+0 ∧ 2*(4-1 : Int) = 2*(3-0) ∧
    ((4,1,1) : Nat × Nat × Nat) ≠ (3,3,0) := by
  decide

/-!
# 79. Which rank one group?

The Lie algebra of type A₁ determines a root system. It does not distinguish the two isogeny types that will exchange roles in Satake. We recover the distinction from the integral lattices and then from a pair of Schubert varieties.

## A root of size two

In SL₂ use the torus with entries z and its inverse. Let χ read z and let λ be the same one-parameter subgroup as a cocharacter. They pair to one. Conjugation on the upper off-diagonal entry multiplies by z squared. Thus the root is 2χ while the coroot is λ.

In PGL₂ use the ratio of the two entries as the character generator ψ. A dual generator ν sends z to the class of the diagonal matrix with entries z and one. The root is now ψ. The SL₂ coroot descends to 2ν, since dividing both entries by the lower entry does not change the class. In both cases the root and coroot pair to two. Interchanging the lattices of one datum yields exactly the other datum.
-/

def saRootSize (sc : Bool) : Nat := if sc then 2 else 1
def saCorootSize (sc : Bool) : Nat := if sc then 1 else 2

/-!

**Proposition 79.1 · A pairing with two realizations.** For either choice of group the root times the coroot coordinate gives two, and swapping the group exchanges the two sizes.

**Proof.** In the simply connected case multiply two by one. In the adjoint case multiply one by two. The size in the character lattice of either is the size in the cocharacter lattice of the other.
-/

theorem saTwoData (sc : Bool) :
    saRootSize sc * saCorootSize sc = 2 ∧
    saRootSize sc = saCorootSize (!sc) := by
  cases sc <;> decide

/-!
## Two first positive orbits

A point of the PGL₂ Grassmannian is a homothety class of lattices. Scaling shifts both exponents by the same integer. The first positive cocharacter ν is represented by (1,0). The orbit is a projective line, since each class of this type has a unique representative of determinant exponent one. Its cohomology has dimension two. The predicted representation belongs to the dual SL₂, which has a standard two-dimensional representation.

For SL₂ take determinant lattice equal to that of L₀. Given a basis with unit determinant one may divide a basis vector by that unit, so these are exactly the lattices represented by determinant-one matrices. The first positive exponent pair is (1,−1). A GL₂ power series change taking one such lattice to another can be adjusted to determinant one using a diagonal stabilizer in suitable coordinates. Thus the orbit description survives with the determinant fixed. Translating by t identifies its closure with the (2,0) closure. Chapter 74 gives intersection cohomology dimension three. The dual PGL₂ has its three-dimensional adjoint representation here.

**Exercise 79.2 · Detect a component.** Show that determinant exponent modulo two is well defined on a homothety class. Is the standard PGL₂ modification in the component of the identity?

**Solution.** Scaling by a Laurent series of valuation r adds 2r to the exponent. The identity has even parity. The modification represented by (1,0) has odd parity. Parity is locally constant by the determinant component description, so these cannot lie in the same connected component.
-/

theorem saParity (a b r : Int) :
    (a+r+(b+r)) % 2 = (a+b) % 2 ∧
    (1+0 : Int) % 2 ≠ (0+0 : Int) % 2 := by
  omega

/-!

**Lemma 79.3 · Descending a symmetric power.** On a symmetric power of degree d of the standard SL₂ representation the scalar negative identity acts trivially exactly when d is even.

**Proof.** On a pure degree d monomial the scalar acts by the d-th power of −1. This value alternates with parity. Monomials span, so descent across the central quotient requires and suffices for this scalar to be one.
-/

theorem saDescend (d : Nat) :
    (-1 : Int)^d = 1 ↔ d % 2 = 0 := by
  suffices h : (-1 : Int)^d =
      if d % 2 = 0 then 1 else -1 by
    rw [h]
    split <;> omega
  induction d with
  | zero => decide
  | succ d ih =>
    rw [Int.pow_succ, ih]
    split <;> split <;> omega

/-!

**Exercise 79.4 · Use the wrong dual on purpose.** Try to send the first positive PGL₂ cocharacter to a PGL₂ representation by treating it as the highest weight of an SL₂ module of degree one and then descending. Where does the attempt fail?

**Solution.** A degree one module has the expected dimension two, but the central element acts by −1. Changing to degree two would allow descent and give dimension three, conflicting with the projective line. Both the dimension and the integral datum therefore test the identification.
-/

theorem saFirstObstruction :
    (-1 : Int)^1 ≠ 1 ∧ (-1 : Int)^2 = 1 ∧
    saString 1 1 1 = 2 ∧ saString 1 1 2 = 3 := by
  decide
/-!
# 80. Read a multiplicity from the leading term

Here is a finite field problem with a geometric answer. Take a fixed endpoint of type (a,b). Let H(a,b) count complete modification chains over that endpoint. Can we recover the multiplicity of its simple perverse sheaf in convolution without first computing the cohomology of a resolution?

## Slice by the last hyperplane

As in Chapter 75 count stable complete flags in the quotient. A stable hyperplane contains t times the quotient, since the induced operator on the remaining line is nilpotent. Conversely any hyperplane containing this image is stable. If b is zero there is a single choice at every stage, including the unique empty flag at zero.

For a greater than b positive write u and v for the generators of the long and short cyclic summands. Modulo the image of t these give a plane. Exactly one of its lines is generated by v. Its preimage has generators tu and v, of lengths a−1 and b. The other q lines have generator u+cv. The change from u to u+cv is an automorphism commuting with t because the added vector is killed by the a-th power. The preimage has type (a,b−1). Therefore

H(a,b) = H(a−1,b) + q H(a,b−1).

When a equals b, changing generators by an invertible constant matrix commutes with t and carries any line to any other. Each of the q+1 hyperplanes has type (a,a−1). This is the place in the recurrence where using an unordered pair of allowed moves without analyzing the wall would give a wrong answer.
-/

def saOffWall (q left right : Nat) := left+q*right
def saOnWall (q right : Nat) := (q+1)*right

/-!

**Proposition 80.1 · One short block.** With short length one and positive long length a, the count is one plus aq. In particular the formula is consistent with both the wall initial condition and the off-wall step.

**Proof.** At the wall all q+1 choices leave the cyclic module. Increasing the long length by one adds q times the count for a cyclic module, hence adds q. This proves the formula by induction.
-/

theorem saShort (q a : Nat) :
    saOnWall q 1 = 1+1*q ∧
    saOffWall q (1+a*q) 1 = 1+(a+1)*q := by
  simp only [saOnWall, saOffWall, Nat.add_mul,
    Nat.one_mul,Nat.mul_one]
  omega

/-!
## Interpret the coefficient

Induct on the number of boxes. The cyclic count has degree zero and leading coefficient one. Off the wall the two terms have degree b by induction and positive leading coefficients. They cannot cancel. At the wall multiplication by q+1 raises the degree from b−1 to b and preserves the leading coefficient. Thus H is a polynomial of degree b with leading coefficient satisfying precisely the recurrence for removing a corner of a standard tableau. This identifies the coefficient with the multiplicity in Chapter 75.

This argument never inferred the cohomology of a complex variety merely from its rational point count. Two independent descriptions of a positive integer agreed by the same recurrence. To identify lower coefficients with Betti numbers one needs more, for example a common affine paving with the prescribed dimensions on the two sides.

**Exercise 80.2 · A square partition.** Find H(2,2) explicitly. Test it at q equal to two and compare with the projection of each of the two components to the last hyperplane.

**Solution.** There are q+1 hyperplanes and each leaves type (2,1) with count 1+2q. Their product is 1+3q+2q², giving fifteen at two. Inside each hyperplane the two projective lines of Chapter 49 meet in one point. Their two descriptions, by image and kernel of the restricted operator, are intrinsic and vary as projective line bundles over the base of hyperplanes. Their intersection is a section. Thus both component families project onto the base.
-/

theorem saTwoSquare (q : Nat) :
    saOnWall q (1+2*q) = 1+3*q+2*(q*q) ∧
    saOnWall 2 (1+2*2) = 15 := by
  constructor
  · simp only [saOnWall,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one]
    rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
    omega
  · decide

/-!

**Lemma 80.3 · The next coefficient.** At type (3,2) the polynomial has coefficients one, four and five in ascending order. In particular the leading coefficient recovers the five standard tableaux.

**Proof.** Use H(2,2) and add q times H(3,1). The degree one term increases by one and the degree two term increases by three. The two top contributions count the tableaux distinguished by the corner containing the final entry.
-/

theorem saLeading (q : Nat) :
    saOffWall q (1+3*q+2*(q*q)) (1+3*q) =
      1+4*q+5*(q*q) ∧ saPaths 5 1 = 5 := by
  constructor
  · unfold saOffWall
    rw [Nat.mul_add q, Nat.mul_one, ← Nat.mul_assoc q,
      Nat.mul_comm q 3, Nat.mul_assoc 3 q q]
    omega
  · decide

/-!

**Exercise 80.4 · Why leading terms need normalization.** For the split length-two fiber compare H(1,1) with the constant multiplicity one. For which positive integers q is H itself equal to that multiplicity? Show that dividing by the largest power returns a ratio approaching one.

**Solution.** No positive q works since H equals q+1. Dividing by q leaves the excess 1/q. For any positive integer m the excess is smaller than 1/m as soon as q exceeds m. The integer comparison below clears both denominators.
-/

theorem saAsymptotic (q m : Nat) (h : m < q) :
    1 < saOnWall q 1 ∧ m*saOnWall q 1 < m*q+q := by
  simp only [saOnWall, Nat.mul_one, Nat.mul_add]
  omega

/-!
# 81. The commutant of four modifications

Consider the perverse direct image of four successive modifications. An endomorphism may act on the spaces of repeated summands. Which part of its dimension could we have predicted just by drawing diagrams in a disk?

## Two halves of a path

For an object that is the direct sum of mutually nonisomorphic simple objects with scalar endomorphisms, write m for the multiplicity of one simple. The block of endomorphisms for it is a full m by m matrix algebra. Between distinct simples any nonzero map would be an isomorphism by simplicity. In our example scalar endomorphisms follow by restriction to the dense orbit and uniqueness of intermediate extension. There are three blocks of sizes one, three and two. The endomorphism algebra has dimension fourteen.

A basis for a matrix block is indexed by ordered pairs of paths reaching the same height. Follow the first path and reverse the second, changing up to down and down to up. This gives a nonnegative walk of length eight from zero back to zero. Cutting at step four and reversing the tail recovers the pair. The same argument for any number n of modifications shows that the sum of the squares of all multiplicities is the number of balanced nonnegative walks of length twice n.
-/

def saBlocks (x y z : Nat) := x*x+y*y+z*z

/-!

**Proposition 81.1 · A fourfold commutant.** The dimension computed from the three multiplicities equals the count of length eight returns to zero.

**Proof.** There is one ordered pair reaching height four. There are nine reaching height two and four reaching zero. Concatenation partitions the returns according to these middle heights.
-/

theorem saFourBlocks :
    saBlocks (saPaths 4 4) (saPaths 4 2) (saPaths 4 0) =
      saPaths 8 0 ∧ saPaths 8 0 = 14 := by
  decide

/-!
## From walks to diagrams

Mark eight points around a disk with a starting point and a fixed cyclic order. Use a stack of unpaired marks. An up step places the current mark on the stack. A down step joins the current mark to the most recently added unpaired one. The prefix condition permits every operation and the final height guarantees that all marks have partners. The resulting chords can be drawn disjointly in the interior, because two pairs are either separated or nested. Conversely read the first endpoint of every chord as a push. A chord closing across an intervening unclosed mark would force an intersection, so the stack procedure is forced. Thus these diagrams count the same dimension.

We have identified index sets for bases after choosing coordinates in multiplicity spaces. Multiplication of matrix units uses a matching middle path. Multiplying planar diagrams by stacking, with each internal loop replaced by a scalar, is a separate prescription. A bijection of index sets alone cannot identify those two multiplications.

-/

def saMatch (i j : Nat) := if i = j then 1 else 0

/-!
For a single matrix unit squared, the multiplicative coefficient is the indicator that its row equals its column.

**Exercise 81.2 · Separate two kinds of multiplication.** In a two by two matrix block choose an off-diagonal unit. Compare its square with the square of a cup followed by a cap under diagram stacking when the loop value is two.

**Solution.** An off-diagonal unit has nonmatching inner indices when multiplied by itself. Its square is zero. Stacking the cup and cap creates one closed loop and leaves the original diagram. Its square is twice itself. A proposed basis identification taking the first element to the second would fail.
-/

theorem saNoMatch (i j : Nat) (h : i ≠ j) :
    saMatch i j = 0 ∧ saMatch i j ≠ 2 := by
  simp [saMatch,h]

/-!
## A local operator that does stack

On V tensor V let τ interchange the factors, in characteristic zero. Put e equal to the identity minus τ. Its image is the alternating line, and on that line it acts by two. Hence e squared is twice e. On the tensor cube let s and t exchange the first or last adjacent pair respectively. The difference between (1−s)(1−t)(1−s) and (1−s) is the signed sum over all permutations of three letters. To see this expand and use s squared equal to one. This signed sum acts by zero, since every basis word in two letters repeats a letter and the terms cancel in pairs. Interchanging the two ends gives the other triple relation. Operators on disjoint pairs commute.

Thus the operators satisfy the Temperley–Lieb relations with loop parameter two. These are genuine equivariant maps because the permutations commute with the diagonal GL₂ action. The symmetric tensor equivalence transports them to geometric endomorphisms. Showing a particular spanning family is independent would still require a separate argument.
-/

def saAltOp (x y : Int) := (x-y,y-x)

/-!

**Lemma 81.3 · A loop operator on the mixed weight.** In coordinates on the two mixed words, applying the difference of identity and interchange twice gives twice the first result.

**Proof.** The first result has opposite coordinates. Interchange negates it. Subtracting the negation doubles both entries.
-/

theorem saLoop (x y : Int) :
    let p := saAltOp x y
    saAltOp p.1 p.2 = (2*p.1,2*p.2) := by
  simp only [saAltOp, Prod.mk.injEq]
  omega

/-!

**Exercise 81.4 · The six terms.** Write the alternating sum for a triple of binary symbols applied to an arbitrary integer-valued function of a word. Check it vanishes on all words. Why does this suffice for the linear operator identity?

**Solution.** Use the three cyclic rotations with plus signs and the three rotations of the reversed word with minus signs. On a binary word the two lists are permutations of one another. For each output basis coefficient use the function extracting that coefficient. Since the inputs are a basis, equality on these words implies equality of linear operators.
-/

theorem saAltThree (f : Bool → Bool → Bool → Int)
    (i j k : Bool) :
    f i j k + f j k i + f k i j =
    f k j i + f j i k + f i k j := by
  cases i <;> cases j <;> cases k <;> omega

/-!
# 82. Reading guide and subject index

A useful second pass through the book is to keep three records for each correspondence. Draw its maps with the direction of pullback and pushforward. Name the category where composition takes place. Finally, compute the unit. The unit can be a diagonal function, a complex on a closed orbit, a fundamental cycle or a skyscraper supported at a lattice. A shift or scalar missing from a formula is often easiest to detect on this test.

## Sources for flags and sheaves

Michel Brion, [Lectures on the geometry of flag varieties](https://arxiv.org/abs/math/0410240), gives a broader setting for Chapters 6–14. After working through the intersection tables, read about Schubert and opposite Schubert varieties. Write the rank inequality for each choice of reference flag before comparing closure orders.

Geordie Williamson, [Parity sheaves and the Hecke category](https://arxiv.org/abs/1801.00896), is a guide to Chapters 21–23 and 38–42. Compare the quadratic relation for a single generator before comparing the variable v. Keep track of how the normalization makes a self-dual object and which coefficient ring is in use. In positive characteristic the passage from parity complexes to a basis requires its own theory.

For the derived constructions in Chapters 24–33, consult the [Stacks Project chapter on cohomology of sheaves](https://stacks.math.columbia.edu/tag/01DZ). For perverse sheaves a foundational reference is Faisceaux pervers by Beilinson, Bernstein and Deligne in Astérisque 100. The version of a statement over a finite field with Frobenius structure involves data additional to a complex constructible sheaf.

Mark de Cataldo and Luca Migliorini, [The decomposition theorem and the topology of algebraic maps](https://arxiv.org/abs/0712.0349), places the support and splitting statements of Chapters 32–37 in context. Read their [work on semismall maps](https://arxiv.org/abs/math/0006187) alongside the intersection form in Chapters 37 and 59. General decomposition, base change and duality theorems are inputs to the examples throughout the book.

## From Springer theory to tensor products

Zhiwei Yun, [Lectures on Springer theories and orbital integrals](https://arxiv.org/abs/1602.01451), provides a route from Chapters 43–56 to the wider theory of Springer fibers. Compute the regular and zero fibers before considering the general correspondence. The two extreme representations will calibrate a sign.

Pramod Achar, Anthony Henderson, Daniel Juteau and Simon Riche, [Weyl group actions on the Springer sheaf](https://arxiv.org/abs/1304.2642), compare constructions of the action. J. Matthew Douglass and Gerhard Röhrle, [The homology of the Steinberg variety and Weyl group coinvariants](https://arxiv.org/abs/0704.1717), develop the graded algebra that goes beyond the top-dimensional cycles in Chapters 57–60.

Olivier Schiffmann, [Lectures on Hall algebras](https://arxiv.org/abs/math/0611617), develops the general theory surrounding Chapters 61–70. Before translating the Serre relation, fix the side occupied by the subobject, the powers in a twist and the normalization of divided powers. The three small flag counts survive a change of notation even when their displayed coefficients change.

Ivan Mirković and Kari Vilonen, [Geometric Langlands duality and representations of algebraic groups over commutative rings](https://arxiv.org/abs/math/0401222), is the source for the weight functors and Satake equivalence used in Chapters 77–81. Read the concentration statement of Theorem 3.5 with the two intersections of Chapter 78 in hand. Our application takes rational coefficients. Moving to integral coefficients requires a careful choice of tensor product and attention to flatness.

## A seminar problem

For a nilpotent with two equal blocks of length three, construct the strata of stable flags by iterating the choices of Chapter 80. The first hyperplane is parameterized by a projective line. Cover it by a point and an affine line. On each piece choose generators varying regularly and normalize the short generator of the next quotient. Repeat until no choice remains. Keep the dimensions of the resulting affine spaces.

A test of the answer is the polynomial (q+1)(1+4q+5q²). Its leading coefficient is five and its evaluation at one is twenty. The first integer counts standard tableaux of shape (3,3). The second counts choices of three positions among six, corresponding to interleavings of two ordered Jordan chains. To deduce Betti numbers from your pieces, show that they can be ordered into a filtration by closed subvarieties. Pull back the closed piece of the hyperplane decomposition first, filter its inverse image, then use the analogous filtration relative to the open complement. At each step the new closed set in the complement becomes closed in the total space upon adjoining the previous closed part. This is the extra argument that turns a count into a paving.

## Subject index by chapter

**A–C.** Affine Grassmannian 71–79. Affine paving 10, 14, 50–51, 80. Bar involution 22–23. Borel subgroup 6–11, 77–78. Braid relation 17, 21, 39. Bruhat order 9–11. Compact supports 27–31, 78. Conormal spaces 57, 69. Convolution 3, 15–19, 29, 38–39, 58, 73–77. Coroot 79. Costalk 28, 30, 32.

**D–H.** Decomposition theorem 35–37, 52, 74–75. Determinantal variety 13, 36, 61–63. Dual group 77–79. Equivariance 39, 55, 75. Flag variety 6–14, 38, 46–49. Frobenius traces 31. Galleries 17–18. Hall multiplication 66–70, 80. Hecke algebra 16–23, 39–42.

**I–P.** Intermediate extension 33, 35, 55. Intersection complex 33–42, 74. Intersection form 37, 59–60. Jordan type 43–45, 50, 75. Kazhdan–Lusztig basis 23, 40–42. Lattice 71–73. Local system 25, 35, 53–55. Moment map 46–48. Nilpotent cone 43–56. Perverse sheaf 32–42, 74–78.

**Q–Z.** Quiver 61–70. Relative position 1–11, 72. Satake equivalence 77–81. Schubert variety 10–14, 41. Semismallness 34–37, 52, 73–75. Serre relation 67. Springer action 53–56. Springer fiber 48–52, 70, 75. Steinberg representation 20. Steinberg variety 57–60. Tableau 51, 56, 75, 80. Temperley–Lieb relation 81. Verdier duality 30. Weight functor 78.
-/

end A12
