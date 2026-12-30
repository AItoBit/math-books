import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace ATG

/-!
# Arithmetic Tensor Geometry

How much does it cost to copy the same index into several factors of a tensor? An exact answer for a line can become misleading on a triangle. Even a helpful approximation may conceal a very large integer. We will learn to measure both effects.

## One number and two tests

At three locations place three lamps, each with two states. The output we want has value one when all three states agree and zero otherwise. For each partition with a single lamp on one side, its array becomes a matrix of rank two. A bit shared by the other two lamps alone is useless across that particular partition. This gives three tests of any proposed construction. Passing the tests individually leaves a more difficult question. Do they count the price of one and the same construction?

A second difficulty appears when comparing integer tables. If the table changes by a multiple of a large power of two, ordinary distance can be enormous while divisibility remains perfect. If it changes by a small fraction, ordinary distance can be tiny while divisibility disappears. In the central problem we allow both kinds of change at once. A successful lower bound has to use the two promises on the same array.

## Scope and source

This independent research companion studies the mathematical framework in OpenAI’s preprint [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026). The rank estimate, the planar spectral theorem and the arithmetic transfer problems discussed here come from that work. We derive the rank estimate and explore when it already controls a sum of networks. The full planar theorem and the deeper arithmetic results are cited inputs. The last chapter identifies what to read in the source for their proofs.

Begin with multilinear algebra, matrix rank, the determinant and singular values. For the later chapters it is useful to know the field trace and the difference between real and nonarchimedean absolute values. The plane in this book is the Euclidean plane. The distance between locations is part of the data. The word geometry refers first to how a set of shared indices sits at those locations.

## Four routes through the book

**From sharing to geometry.** Chapters 1–8 pass from a tensor to its flattenings and then to an average over lines. Work out the three distances of the right triangle in Chapter 6. In Chapter 8 check which summand wins at each of its three cuts. This is the example to keep nearby when testing a proposed improvement.

**A determinant argument.** Chapters 9–17 follow a small error and a divisible correction through the same minor. The steps have different jobs. An average locates a block, a kernel forces many directions to be carried by the correction, and divisibility restricts the size of a nonzero determinant. Chapter 16 turns the resulting logarithmic inequality into integer decisions.

**The spectral question.** Chapters 18–26 explain the value of a system compatible with moving and merging stations throughout the plane. We make explicit the price of summing many presentations and the order of the supremum and logarithm. To see what this adds to the elementary argument, compare Chapter 24 with Chapter 35.

**Arithmetic transfer.** Chapters 27–34 track integer coordinates through a field trace. Distinguish the number of embeddings from the number of terms in an interpolation and the output denominator from the size of an intermediate coefficient. Chapters 35–36 return to the triangle for a research seminar.

## Conventions

All information quantities use logarithms to base two. A cut separates nonempty groups of stations unless the trivial case is mentioned. The label size d is a dimension, so that one shared bit means d equal to two. Costs multiply a length by a bit count. A power of a tensor always groups equal stations together unless explicitly specified.

The English proofs show how each estimate enters the argument. The adjoining Lean statements specify the part checked mechanically, often after clearing denominators or replacing a geometric step by its exact numerical consequences. In particular Lean is not asked to infer analytic continuity, construct the asymptotic spectrum, or prove the cited planar theorem. Natural subtraction in code returns zero when the subtrahend is larger. Watch for the hypothesis that prevents this truncation whenever ordinary subtraction is intended.
-/

/-!
# 1. What is being shared?

A station receives a pair of switches. Another station receives one switch. A third receives one. Someone has promised that the first switch at the first station agrees with the switch at the second, and the second switch at the first station agrees with the switch at the third. There are four legal settings of the whole system. How can we tell which promises were made by looking only at the array of legal settings?

**Figure 1 · Independent labels.** A station shared by two wires must retain a pair of labels. The two ends each need only one.

Let a switch take the values zero and one. Use the two standard basis vectors of a complex plane to record them. At each station take the tensor product of the spaces of its switches in a specified order. To a legal setting associate the pure tensor of the selected local basis vectors. Sum these tensors, once per legal setting. The coefficient of the result is one on the four legal settings and zero on the other twelve. A laboratory measurement need not preserve this convenient choice of coordinates. Later we will allow arbitrary linear changes separately at the stations.

For the moment send one switch to each station. Write a tensor by giving the function that returns each coefficient. A single bit shared at three stations gives the sum of the all-zero and all-one basis tensors. Its support consists of the triples with all entries equal. With one independent bit at each station, every triple is allowed and the resulting tensor factors as a product of three vectors.
-/

def idxTriple (i j k : Bool) : Nat :=
  if i = j ∧ j = k then 1 else 0

def idxEdge (i j : Bool) : Nat :=
  if i = j then 1 else 0

/-!

**Proposition 1.1 · Local equality tests.** The coefficient for one bit shared by three stations equals the product of the tests on the first two and the last two. Omitting the middle comparison and comparing the first bit separately with each of the others works as well.

**Proof.** A product of two zero-one tests equals one exactly when both tests hold. Either pair of equalities is equivalent by transitivity and symmetry to equality of all three labels. Every other triple gives zero on both sides.
-/

theorem idxTwoTests (i j k : Bool) :
    idxTriple i j k = idxEdge i j * idxEdge j k ∧
    idxTriple i j k = idxEdge i j * idxEdge i k := by
  cases i <;> cases j <;> cases k <;> decide

/-!

**Exercise 1.2 · What is lost on forgetting a switch?** Sum the triple coefficient over the last bit. Identify the resulting matrix. Then sum over the middle bit instead.

**Solution.** Two equal retained bits leave exactly one permissible value for the missing bit, namely their common value. Different retained bits leave none. Thus both sums give the equality matrix. Summation here is contraction against the functional with values one on both basis vectors.
-/

theorem idxForget (i j : Bool) :
    idxTriple i j false + idxTriple i j true = idxEdge i j ∧
    idxTriple i false j + idxTriple i true j = idxEdge i j := by
  cases i <;> cases j <;> decide

/-!
## Independent indices

For a nonempty set I of stations, let D(I,d) be the sum over j from 1 to d of one basis vector eⱼ at every station of I, combined by tensor product. Use the scalar unit at each station outside I. Take d positive. When I has two members we call the resource a wire of dimension d. The word wire specifies how an index is shared. It does not assert that the two spaces carry a preferred physical connection.

Form Y as the tensor product of finitely many such diagonals. Each factor introduces an independent summation index, even when two factors have the same set of stations. Regroup the factors by station. The basis at a station is now indexed by a tuple. The first switch problem therefore has the local dimensions four, two and two. A wire shared by one pair and a wire shared by the other pair agree on the name of the first station, yet their summation indices are independent.
-/

def idxFork (p : Bool × Bool) (j k : Bool) : Nat :=
  idxEdge p.1 j * idxEdge p.2 k

/-!

**Lemma 1.3 · Reading the fork.** Regard the local tuple at the first station as a row and the two remote switches together as a column. The resulting coefficient is one on equal tuples and zero elsewhere.

**Proof.** The first test enforces equality of the first coordinates and the second does the same for the second coordinates. Coordinatewise equality is equality of pairs.
-/

theorem idxForkPair (p q : Bool × Bool) :
    idxFork p q.1 q.2 = if p = q then 1 else 0 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-!

**Exercise 1.4 · Tying the two switches together.** At the first station keep only tuples having equal coordinates, replacing such a tuple by its common bit. Compute the image coefficient and compare the number of surviving basis terms with the original number.

**Solution.** A prescribed new bit i has only the preimage (i,i) among the surviving tuples. Substitution forces both remote bits to equal i. There are now two terms, one for each common bit. The other two terms of the fork have been sent to zero by this local linear map.
-/

theorem idxTie (i j k : Bool) :
    idxFork (i,i) j k = idxTriple i j k := by
  exact (idxTwoTests i j k).2.symm

/-!
## A first norm

The squared Frobenius norm of an array is the sum of the squared absolute values of its coefficients in the declared product basis. For Y it is the product of its index dimensions. Indeed every assignment gives a distinct basis term because each index occurs somewhere, and every selected term has coefficient one. In the fork this gives squared norm four. The number of entries, including zero coefficients, is sixteen. Later estimates will use both numbers for different reasons.

# 2. What a local map is allowed to do

Collect all spaces at the same station before specifying a map. At a station with two switches the linear map may couple the two entries arbitrarily. It could perform the diagonal selection of Chapter 1, exchange the switches or multiply the coefficient of the state 11 by a phase. A map connecting two different stations is a different resource. Keeping this distinction explicit will let us charge for sharing without charging for a change of basis.

**Figure 2 · Regrouping.** First act locally at two stations and then combine the outputs, or start with the combined input and apply the tensor product map.

## Restrictions

Fix a finite station set S and finite dimensional complex spaces V(x), W(x). A restriction takes an input tensor to the image under the tensor product of linear maps f(x) from V(x) to W(x). The maps may have kernels. For the composition of two restrictions take the composites at each station, as is seen on pure tensors and extended by linearity. The identity at each station supplies reflexivity. Thus the relation is a preorder. An invertible change at each station gives restrictions in both directions.

Consider a bipartition of the stations. The product of all maps on the first side gives a single map A, and the second side gives B. If M is the input coefficient matrix with row on the first side, the output has coefficient matrix A M B transposed on the B factor, written A M Bᵀ. The transpose is ordinary. A coefficient here is complex multilinear in the input vectors. Conjugating a matrix entry would change the operation.

Test the formula in dimension two. To keep the computation exact we use integer coefficients. They are sufficient to distinguish the order and orientation of the two maps.
-/

abbrev IdxMat := Bool → Bool → Int

def idxMul (A B : IdxMat) (i j : Bool) :=
  A i false * B false j + A i true * B true j

def idxTranspose (B : IdxMat) (i j : Bool) := B j i

def idxLocal (A B M : IdxMat) := idxMul (idxMul A M) (idxTranspose B)

/-!

**Lemma 2.1 · The four input terms.** The coefficient in row i and column j after the two local maps is the sum over input pairs of the corresponding input coefficient times the selected entries of the two maps.

**Proof.** The entry of the transpose in row k and column j is the entry of B in row j and column k. Expand the product against the two columns of the intermediate matrix. Distributing the final two multiplications produces four contributions grouped by input column.
-/

theorem idxFour (A B M : IdxMat) (i j : Bool) :
    idxLocal A B M i j =
      (A i false * M false false * B j false +
       A i true * M true false * B j false) +
      (A i false * M false true * B j true +
       A i true * M true true * B j true) := by
  simp only [idxLocal, idxMul, idxTranspose, Int.add_mul]

/-!

**Proposition 2.2 · No hidden communication in a composite.** The two by two matrix multiplication used here is associative, and transposition reverses a product.

**Proof.** For associativity expand each of the two entries of a dot product. Each pair of internal labels occurs once on either side. Regroup the four terms using distributivity and associativity of multiplication. Transposition reverses the two factors in each scalar product, which is harmless over the integers.
-/

theorem idxMatrixLaws (A B C : IdxMat) :
    idxMul (idxMul A B) C = idxMul A (idxMul B C) ∧
    idxTranspose (idxMul A B) =
      idxMul (idxTranspose B) (idxTranspose A) := by
  constructor
  · funext i j
    simp only [idxMul, Int.mul_add, Int.add_mul, Int.mul_assoc]
    ac_rfl
  · funext i j
    simp only [idxTranspose, idxMul, Int.mul_comm]

/-!

**Exercise 2.3 · Check the order twice.** Apply A and B first, then C and D. Express the composite as one pair of local maps.

**Solution.** C acts on the output of A, hence the new left map is CA. On the right the matrix ends with the transpose of B followed by the transpose of D. This is the transpose of DB. Both sides have the same chronological order at the level of local maps.
-/

theorem idxCompose (A B C D M : IdxMat) :
    idxLocal C D (idxLocal A B M) =
      idxLocal (idxMul C A) (idxMul D B) M := by
  unfold idxLocal
  rw [(idxMatrixLaws D B M).2]
  simp only [(idxMatrixLaws _ _ _).1]

/-!
## Sums, blocks and unused factors

An ordinary sum Z of restricted tensors takes place in a common output space. The restrictions can start in different spaces. Form the direct sum of their inputs by making the local spaces direct sums at every station and keeping only the tensor blocks in which all summand labels agree. On each local block use the specified map into the common output space. The result is the ordinary sum. No cross term occurs because there was none in the block input.

Selecting a single block instead of summing gives a restriction back to any one input. At a single station, a direct sum of nonzero vectors is just another nonzero vector up to restriction in both directions. At two or more stations the common block label can carry a shared index. This difference explains the care taken over normalization of spectral quantities later.

**Exercise 2.4 · Selection and erasure.** A vector supported on two blocks has coordinates a and b. Adding the coordinates after selecting each block separately recovers the sum. Show that the assignment from the pair to the sum cannot also remember which block was occupied.

**Solution.** Both coordinate basis vectors map to one under addition, despite having different first coordinates. A putative recovery of the first coordinate would therefore give conflicting outputs on one. This shows why the passage from a direct sum to an ordinary sum need not be reversible.
-/

theorem idxLostBlock :
    (∀ a b : Int, (a + 0) + (0 + b) = a+b) ∧
    ¬ ∃ f : Int → Int, ∀ a b : Int, f (a+b) = a := by
  constructor
  · intros
    omega
  · rintro ⟨f,h⟩
    have p := h 1 0
    have q := h 0 1
    simp at p q
    omega

/-!
# 3. An identity matrix inside a tensor

A cut partitions S into two nonempty sets L and R. The flattening of a tensor at this cut is the coefficient matrix obtained by combining all indices at L into the row and those at R into the column. Choose any orders within those sets. Changing either order permutes a basis and leaves the rank unchanged. At the two trivial cuts we assign rank one to a nonzero tensor.

**Figure 3 · A repeated label.** A consistent assignment on one side of a cut pairs with exactly one assignment of crossing labels on the other. Each solid box represents a constant nonzero block.

For a product Y of shared indices classify each index as left internal, right internal or crossing. The first two classes contribute products of dimensions a and b. Let r be the product of the dimensions of the crossing indices. Use value one for an empty product. We will show that the nonzero part of the matrix has a particularly rigid arrangement.

## Discarding inconsistent tuples

An index may occur more than once on the same side. If two occurrences there disagree, the entire corresponding row or column is zero. Delete these inconsistent tuples. A remaining row is specified by its left internal assignment and its crossing assignment. A remaining column similarly has a right internal assignment and a crossing assignment. Their entry is one exactly when the crossing assignments agree.

Order the rows in groups of r with fixed internal assignment, and do the same for columns. Every one of the ab blocks is the identity of size r. In particular all the blocks are disjoint as sets of entries even though two blocks in a row group share rows. This distinction will be needed when estimating a squared error.

One can also read the rank without using a formula for tensor products of matrices. Choose one internal assignment on each side and look at the resulting minor. It is the identity, so the rank is at least r. There are at most r different nonzero columns since a column only remembers the crossing assignment. The rank is therefore exactly r.

For the formal model let U and V label internal assignments. Let C label the ordered list of crossing values regarded as one tuple. Equality on C suffices for the coefficient test.
-/

def idxBlock {U V C : Type} [DecidableEq C]
    (x : U × C) (y : V × C) : Nat :=
  if x.2 = y.2 then 1 else 0

/-!

**Proposition 3.1 · The minor survives.** For any fixed pair of internal labels, restriction to those labels gives the identity coefficients on C.

**Proof.** Both entries supplied to the test drop their first coordinate. The decision that remains compares precisely the indicated row and column in C.
-/

theorem idxMinor {U V C : Type} [DecidableEq C]
    (u : U) (v : V) (i j : C) :
    idxBlock (u,i) (v,j) = if i = j then 1 else 0 := by
  rfl

/-!

**Exercise 3.2 · Identical and distinct columns.** Fix an available left label. Show that two columns, as functions on all rows, are equal exactly when their crossing labels agree.

**Solution.** For necessity use the row with the crossing label of the first column and the chosen internal label. The first entry is one, forcing the second entry also to be one. Conversely, agreement of crossing labels makes every row test the same.
-/

theorem idxColumns {U V C : Type} [DecidableEq C]
    (u : U) (x y : V × C) :
    (∀ p : U × C, idxBlock p x = idxBlock p y) ↔ x.2 = y.2 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro e
    have k := h (u,x.2)
    simp [idxBlock,e] at k
  · intro h p
    simp [idxBlock,h]

/-!
## Singular values and the total norm

For each crossing value take the indicator vector of its a matching rows. These vectors are mutually orthogonal, all with norm the square root of a. The analogous column vectors are orthogonal with norm the square root of b. Our matrix is the sum of the outer products of corresponding vectors. Dividing each vector by its norm gives a singular value decomposition with r identical nonzero singular values, each the square root of ab. This also recovers the squared Frobenius norm abr.

On taking n copies of Y the crossing index is an n-tuple, so the rank at the same cut becomes r to the power n. The logarithm of rank is additive on these products and grows linearly under powers. We will always use logarithms to base two. If r equals one the logarithm vanishes. That cut detects no information shared between its two sides.

**Lemma 3.3 · Counting visible entries.** With a and b internal choices and r crossing choices on each side, the rectangular array after deletion has ab times r squared entries. Of these, abr are occupied, leaving ab times r times the predecessor of r empty.

**Proof.** There are ar rows and br columns. Each of the ab blocks has r nonzero diagonal entries, and each row of that block has r minus one empty entries. In natural numbers the displayed identity remains true for r equal to zero by vanishing of both products.
-/

theorem idxEntries (a b r : Nat) :
    (a*r)*(b*r) = a*b*r + a*b*r*(r-1) := by
  cases r with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one]
    calc
      _ = a*b*(n+1)*(n+1) := by ac_rfl
      _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]

/-!

**Exercise 3.4 · An asymmetric test.** A left internal index has three choices, a right internal one has two, and a crossing index has four. Determine the size of the reduced array, its number of occupied entries and the fraction of the squared norm in one block.

**Solution.** There are twelve rows and eight columns. Six identity blocks each carry four units of squared norm, for a total of twenty-four. A single block carries one sixth. A bound on the total error gives a good block by averaging, though it need not favor a block chosen in advance.
-/

theorem idxRectangle :
    (3*4 : Nat) = 12 ∧ 2*4 = 8 ∧ (3*2)*4 = 24 ∧
    12*8 - 24 = 6*(4*3) := by
  decide

/-!
# 4. The price of crossing a cut

A map applied on the left of a matrix sends its column space to an image of that space. A map applied on the right takes linear combinations of columns. Neither operation can increase matrix rank. Chapter 2 therefore gives a lower bound for building a tensor by restriction, for each cut separately.

**Figure 4 · Two wires cross.** The dashed line isolates the left station. The right edge stays on one side and contributes no factor to this flattening rank.

Let a wire network W be a product of two-station diagonals. Locations with no incident wire are assigned a one-dimensional factor. We allow several wires between two locations. A wire of dimension d crossing a fixed cut adds log₂ d to the logarithm of the flattening rank. Call the sum of these contributions the load at that cut. The analogous definition for a product of general shared indices counts each separated index once.

## A three-terminal calculation

Put stations at A, B and C. For now give the three pairs nonnegative integral capacities x,y,z in bits, on AB, BC and AC respectively. Capacity x means dimension two to the power x. The isolated-A cut reads x+z. Isolating B reads x+y, and isolating C reads y+z. A bit shared by all three contributes one to each reading. To generate n independent copies by one restriction we need all three readings at least n.
-/

def idxLoads (x y z : Nat) := (x+z,x+y,y+z)

/-!

**Theorem 4.1 · A half unit per terminal.** If every isolated terminal sees at least n bits, twice the total edge capacity is at least three times n. Equality forces every reading to equal n and all three edge capacities to coincide.

**Proof.** Add the three constraints. Each edge is counted at its two ends. If the sum is tight, no individual inequality can have slack. Subtract pairs of the tight equations to identify the three capacities.
-/

theorem idxTriangleBound (x y z n : Nat)
    (a : n ≤ x+z) (b : n ≤ x+y) (c : n ≤ y+z) :
    3*n ≤ 2*(x+y+z) ∧
    (3*n = 2*(x+y+z) →
      idxLoads x y z = (n,n,n) ∧ x = y ∧ y = z) := by
  simp only [idxLoads, Prod.mk.injEq]
  omega

/-!

**Exercise 4.2 · Integral rounding.** For n odd determine the smallest total integer capacity satisfying the three cut inequalities. Produce a feasible choice attaining it.

**Solution.** Write n = 2m+1. The lower bound gives at least 3m+2 by integrality. Place m+1 on each of two edges and m on the remaining edge. Two readings are 2m+1 and one is 2m+2, so this is feasible. This proves sharpness of the system of inequalities. A tensor restriction realizing those capacities would be an additional construction.
-/

theorem idxRound (x y z m : Nat) (a : 2*m+1 ≤ x+z)
    (b : 2*m+1 ≤ x+y) (c : 2*m+1 ≤ y+z) :
    3*m+2 ≤ x+y+z ∧
    idxLoads (m+1) (m+1) m = (2*m+1,2*m+2,2*m+1) ∧
    (m+1)+(m+1)+m = 3*m+2 := by
  simp only [idxLoads, Prod.mk.injEq]
  omega

/-!
## An inverse problem on three points

Given three readings a,b,c, what capacities could have produced them? Adding the first two and subtracting the third gives twice x. Rotating this formula recovers y and z. Nonnegativity is equivalent to the triangle inequalities on the readings. Integral capacities require even total sum. Indeed the three signed expressions differ from that total by even numbers. This parity condition belongs to the choice of integer bit capacities.

**Proposition 4.3 · Feasibility certificate.** A triple of natural numbers occurs as the three loads of an integral network exactly when it satisfies the three triangle inequalities and has even sum.

**Proof.** Expand the three loads of any network. Each triangle inequality leaves twice one of the capacities, and the total is twice their sum. Conversely take half the total as a new number h. Each of a,b,c is at most h by its triangle inequality. The capacities h minus c, h minus a and h minus b are therefore nonnegative, and each pair adds back to its required reading.
-/

theorem idxFeasible (a b c : Nat) :
    (∃ x y z, idxLoads x y z = (a,b,c)) ↔
    a ≤ b+c ∧ b ≤ a+c ∧ c ≤ a+b ∧
      ∃ h : Nat, a+b+c = 2*h := by
  constructor
  · rintro ⟨x,y,z,e⟩
    simp only [idxLoads, Prod.mk.injEq] at e
    refine ⟨?_,?_,?_,x+y+z,?_⟩ <;> omega
  · rintro ⟨_,_,_,h,e⟩
    refine ⟨h-c,h-a,h-b,?_⟩
    simp only [idxLoads, Prod.mk.injEq]
    omega

/-!

**Exercise 4.4 · A missing network.** The shared bit has readings (1,1,1). Show that no network of integral edge capacities has exactly those readings. Give a network with exactly the readings of two independent shared bits.

**Solution.** Three is odd, so the inverse criterion fails. For two bits put one on each edge. All readings equal two. Equal ranks across all cuts still leave open the question of whether there is a simultaneous local conversion.
-/

theorem idxTwice :
    (¬ ∃ x y z, idxLoads x y z = (1,1,1)) ∧
    idxLoads 1 1 1 = (2,2,2) := by
  rw [idxFeasible]
  constructor
  · rintro ⟨_,_,_,h,e⟩
    omega
  · rfl

/-!
# 5. Reading the geometry of a line

Place the stations at distinct real coordinates t₁ through tₘ in increasing order. A threshold between two adjacent coordinates separates an initial segment of stations from the rest. Multiply the load of this cut by the length of that gap, then sum over gaps. The result has the units of length times bits.

**Figure 5 · Consecutive gaps.** Sorted positions partition the nontrivial thresholds into gaps of lengths two, three and one. Each gap has its own crossing load.

Consider a single shared index used at a nonempty subset of the stations. Moving the threshold from left to right, the index first becomes separated at its leftmost occurrence. It ceases to be separated at its rightmost occurrence. Its contribution to the sum is therefore the distance between those extremes times the logarithm of its dimension. Interior occurrences do not affect this number. The endpoints of gaps can be assigned to either neighboring interval without changing any length.

## Coordinates without integration

Start with nonnegative integer coordinates. The threshold at k tests whether an interval with endpoints a,b contains the unit step from k to k+1. Write its indicator as one if a ≤ k and k is strictly smaller than b. A partial sum through n steps counts the visible portion of the interval.
-/

def idxVisible (a b k : Nat) :=
  if a ≤ k ∧ k < b then 1 else 0

def idxRun (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => idxRun a b n + idxVisible a b n

/-!

**Theorem 5.1 · The moving threshold.** The sum through n unit steps is the smaller of b and n minus a, truncated at zero.

**Proof.** Before the first step the visible length is zero. Increasing n by one increases the proposed quantity by one exactly when n has reached a but is still below b. These are precisely the steps counted by the indicator. Induct on the number of steps.
-/

theorem idxRunFormula (a b n : Nat) :
    idxRun a b n = min b n - a := by
  induction n with
  | zero => simp [idxRun]
  | succ n h =>
    rw [idxRun, h]
    unfold idxVisible
    split <;> omega

/-!

**Exercise 5.2 · A station inserted in a wire.** For a ≤ b ≤ c compare a bit crossing from a to c with two separate bits, one shared between a,b and the other between b,c. Determine every threshold reading.

**Solution.** Below b the second short interval is inactive. From b onward the first is inactive. The two half-open intervals partition the long one, even when one has length zero. Thus each reading, and hence every weighted total, agrees. The middle station nevertheless receives different local spaces in the two constructions.
-/

theorem idxSplitGap (a b c k : Nat) (p : a ≤ b) (q : b ≤ c) :
    idxVisible a c k = idxVisible a b k + idxVisible b c k := by
  unfold idxVisible
  split <;> split <;> split <;> omega

/-!
## Sharpness on a line

Join consecutive stations of a single shared index by wires of its dimension d, ignoring all other stations. At each interior station send a pair of basis vectors with the same label j to the output basis vector j and send unequal labels to zero. Take the identity at the endpoints. Each surviving term carries a single common value along the whole chain, and each value occurs once. For a singleton set use a map from the scalar line taking one to the required vector. For independent indices tensor the constructions and regroup at each station.

This builds the prescribed product Y at total weighted wire length equal to its integrated cut value. Conversely, if Y is a restriction of one wire network, every cut load of Y is bounded above by that of the network. Multiplication by nonnegative gap lengths and summation give the opposite inequality on cost. Thus the least such cost on the line is known exactly, even before taking powers.

**Lemma 5.3 · Consistency through a chain.** If a stream of labels has equal neighbors at every step strictly before n, then every label through position n equals the first.

**Proof.** For a position k at most n, induct on k. At a successor the last step is among the permitted ones, so the new value equals its predecessor. Apply the induction hypothesis to that predecessor.
-/

theorem idxAlong {C : Type} (f : Nat → C) (n : Nat)
    (h : ∀ k, k < n → f k = f (k+1)) (i : Nat) (p : i ≤ n) :
    f i = f 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (h i (by omega)).symm.trans (ih (by omega))

/-!

**Exercise 5.4 · Put a price on each gap.** Two consecutive gaps have lengths u and v. A network meets demand a on the first and b on the second. Show that increasing either capacity cannot lower its weighted cost. When can extra capacity be free?

**Solution.** Multiply each capacity comparison by its nonnegative gap length, then add. The extra cost is the length times the extra capacity. For a positive extra amount this vanishes exactly on a zero length gap, as can happen for projected coordinates.
-/

theorem idxGapOrder (u v a b x y z : Nat)
    (h : a ≤ x) (j : b ≤ y) (hz : 0 < z) :
    u*a+v*b ≤ u*x+v*y ∧ (u*z = 0 ↔ u = 0) := by
  refine ⟨Nat.add_le_add (Nat.mul_le_mul_left u h)
    (Nat.mul_le_mul_left v j), ?_⟩
  simp [Nat.mul_eq_zero, Nat.ne_of_gt hz]

/-!
# 6. From a projection to half a perimeter

The line argument suggests projecting a planar problem to many lines. An individual projection forgets all distances orthogonal to its direction. The correct normalization of the average is fixed by one segment. We derive it first for a polygon and then for an arbitrary product of shared indices.

**Figure 6 · Three distances.** The extremes of the horizontal projection are three units apart. The perpendicular width is four. The integrated width with the factor one half is six.

For angle θ between zero and π, write u for the unit vector with coordinates cos θ and sin θ. For a finite nonempty set I in the plane let wᵤ(I) be the largest minus the smallest value of the dot product with u. Extrema over the convex hull give the same numbers, since projecting a convex combination gives the same convex combination of projections. Translating every point adds a common scalar to both extremes and leaves their difference unchanged.

Define Δ(I) to be one half the integral of wᵤ(I) over these angles, using radians. For a segment with displacement z and length L, the width is L times the absolute value of the cosine of the angle between z and u. The absolute cosine has period π and integrates to two over a period. Thus Δ equals L. A single point gives zero.

## The polygon calculation

Traverse a convex polygon once in boundary order. Except for the finite set of edge-normal directions the projection has a unique maximum and minimum vertex. The two boundary arcs connecting them are monotone in projection. Indeed a line of constant intermediate projection intersects a convex polygon in a segment, so it can cross the boundary at most twice unless it contains an edge. A reversal on either arc would give an intermediate line with more intersections. The total variation of the projected boundary is therefore twice the width.

On the other hand each edge contributes the absolute projection of its displacement to this variation. Integrate the identity over a half-turn. The segment computation gives twice the length of each edge on the right and twice the integral of the width on the left. Consequently Δ is half the perimeter. The exceptional directions have measure zero, and continuity also gives the variation identity there by taking limits.

For three projected coordinates it is possible to prove the variation identity with no convexity argument. The next lemma uses natural coordinates, which suffice for any three integer coordinates after translation.
-/

def idxRange (a b c : Nat) :=
  max a (max b c) - min a (min b c)

def idxDistance (a b : Nat) := (a-b)+(b-a)

/-!

**Proposition 6.1 · Three projected points.** Twice their range equals the sum of the three pair distances.

**Proof.** In increasing order the outer distance is the sum of the two successive gaps. The three pair distances therefore add to twice the outer distance. Ties simply make a gap zero. The definitions by minima and maxima permit direct checking of every order.
-/

theorem idxVariation (a b c : Nat) :
    2*idxRange a b c =
      idxDistance a b + idxDistance b c + idxDistance c a := by
  unfold idxRange idxDistance
  omega

/-!

**Exercise 6.2 · Why boundary order matters.** A path visits projected coordinates 0,3,1,4 and then returns to 0. Compare its variation with twice its range. Explain why summing the edges of an arbitrary tour would give a wrong cost.

**Solution.** The four changes have sizes three, two, three and four, adding to twelve. Twice the range is eight. The tour crosses back over levels already visited. Width only records the extremes.
-/

theorem idxBadOrder :
    idxDistance 0 3 + idxDistance 3 1 +
      idxDistance 1 4 + idxDistance 4 0 = 12 ∧
    2*(4-0 : Nat) < 12 := by
  decide

/-!
## A triangle with unequal sides

Place the terminals at (0,0), (3,0) and (0,4). The pair distances are three, four and five. A bit at all three has cost six. Sharing it first across the longest edge costs five. Insisting on also having it at the opposite vertex increases the lower bound by one. Routing through that vertex along the two legs costs seven. The gap between six and seven raises a question that has no counterpart on a line. A lower bound from averaging all directions need not itself describe a route in the original plane.

**Lemma 6.3 · The detour charge.** If a triangle has integer side lengths a,b,c and integer half-perimeter p, then twice the increase from edge c to the whole triangle equals a plus b minus c. The increase vanishes exactly in the degenerate case c = a+b, assuming the corresponding triangle inequality.

**Proof.** Replace twice p by the sum of the sides, then subtract twice c. The inequality makes the differences nonnegative. A zero difference forces equality in the triangle inequality.
-/

theorem idxDetour (a b c p : Nat) (h : 2*p = a+b+c)
    (t : c ≤ a+b) :
    2*(p-c) = a+b-c ∧ (p = c ↔ c = a+b) := by
  omega

/-!

**Exercise 6.4 · Independent copies.** Take m independent shared bits on the triangle of side lengths three, four and five. Compute twice the total half-perimeter charge and compare the cost of routing every bit separately along the legs.

**Solution.** The first number is twelve times m. Each separate route costs seven instead of six, leaving total excess m. This is an upper bound from an explicit restriction and a lower bound from cuts, with room between them.
-/

theorem idxLegs (m : Nat) :
    (3+4+5)*m = 2*(6*m) ∧ (3+4)*m - 6*m = m := by
  omega

/-!
# 7. A planar lower bound from ranks

Fix the station set S in the plane. A direction and a real threshold determine a cut by putting the stations with projection at most the threshold on one side. Outside the projected range the cut is trivial. For any nonzero complex tensor T define C(T) by integrating the logarithm of its flattening rank over thresholds, then over the half-turn of directions, with a factor one half as in Chapter 6.

**Figure 7 · From local ranks to weight.** Take a logarithm before integrating. A shared label contributes its bit length throughout the interval of thresholds that split its stations.

## Why the integral is elementary

The rank as a function of the cut takes only finitely many values. Over a region of directions where the projection order is unchanged, the threshold integral is a finite sum over adjacent gaps. Each summand is a projection length times the logarithm of a fixed rank. There are only finitely many ties to consider since each pair of distinct stations ties at one direction modulo π. The range is bounded by the diameter. Consequently these integrals exist, and the order of a finite sum and the integrals may be exchanged.

For a product of diagonals Y the logarithm of the rank is the sum of the contributions from its crossing indices by Chapter 3. At fixed direction, each index contributes through the projected width of its supporting set. Integrating in direction gives

C(Y) = w(Y) = Σ Δ(I) log₂ d,

where the sum runs over all index factors D(I,d) with repetitions. For a product W of wires this becomes the weighted length of its edges. Monotonicity of every rank under local maps now proves w(Y) ≤ w(W) whenever a restriction of W equals Y. No restriction on the sizes of the coefficients of the maps is needed.

A useful finite form of the proof works with any nonnegative measure on cuts. List the tested cuts, replace each by its weight and its two readings, then accumulate. For natural weights this calculation can be performed without numerical integration.
-/

def idxPairSum : List (Nat × Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (w,x,y) :: tail =>
    let p := idxPairSum tail
    (w*x+p.1,w*y+p.2)

/-!

**Theorem 7.1 · A finite cut certificate.** If every listed first reading is bounded by the second, the first accumulated value is at most the second accumulated value.

**Proof.** On an empty list the two totals vanish. For a nonempty list apply the induction hypothesis to the tail. Multiply the first constraint by the head weight and add the estimate for the tail.
-/

theorem idxFiniteTest (xs : List (Nat × Nat × Nat))
    (h : ∀ p ∈ xs, p.2.1 ≤ p.2.2) :
    (idxPairSum xs).1 ≤ (idxPairSum xs).2 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons p xs ih =>
    obtain ⟨w,x,y⟩ := p
    have e := h (w,x,y) (by simp)
    have f := ih (fun p hp => h p (by simp [hp]))
    exact Nat.add_le_add (Nat.mul_le_mul_left w e) f

/-!
## Localizing equality

If a selected cut has strictly positive weight, equality of totals forces equality of the two readings there. For the angular integral the same reasoning applies on a set of positive measure. Any cut strictly separated by a line remains separated after sufficiently small perturbations of both the normal direction and the threshold, because the least distance of the finite station set from the separating line is positive. Thus equality of the integrated bound forces equality at every strictly linearly separable cut.

A cut need not have that property. Put four points at the corners of a square. The two pairs of opposite corners have intersecting convex hulls. A strict separating linear functional would take one value at their common midpoint by averaging the first pair and a strictly larger one by averaging the second. This is impossible. The corresponding cut contributes no positive measure to our integral.

**Lemma 7.2 · Positive mass detects slack.** Suppose one tested pair has readings x strictly below y and has positive weight w. If the remaining totals satisfy a ≤ b, then the full totals are strictly ordered.

**Proof.** Positive multiplication preserves the strict inequality. Adding the ordered remaining totals preserves strictness in the resulting sum.
-/

theorem idxSlack (w x y a b : Nat) (hw : 0 < w)
    (h : x < y) (k : a ≤ b) : w*x+a < w*y+b := by
  have e := Nat.mul_lt_mul_of_pos_left h hw
  omega

/-!

**Exercise 7.3 · An invisible cut.** Model a projected parallelogram by integers a,b,c,d in cyclic order with a+c = b+d. Show that the first and third projections cannot both be strictly below each of the other two.

**Solution.** The first projection would be below the second, and the third below the fourth. Addition would make a+c smaller than b+d. This argument also works with real coordinates.
-/

theorem idxNoSeparation (a b c d : Int) (h : a+c = b+d) :
    ¬ (a < b ∧ a < d ∧ c < b ∧ c < d) := by
  omega

/-!
## Explicit coefficients for a triangle

For three stations at side lengths u on AB, v on BC and w on AC, let the masses of the three singleton cuts be a,b,c, with orientations identified. One bit on AB is seen by exactly the first two cuts, so a+b = u. Similarly b+c = v and a+c = w. The solution gives twice a as u+w−v and similarly for the other masses. Triangle inequalities are precisely what makes all the masses nonnegative. Their sum is the half-perimeter.

**Exercise 7.4 · A cost in three readings.** With AB of length three, BC of length five and AC of length four, find the masses and show that their weighted evaluation on arbitrary edge capacities gives precisely the network length.

**Solution.** The equations give a = 1, b = 2, c = 3. Multiply the three terminal readings by these numbers and collect the coefficient of each edge capacity. The coefficients are the corresponding edge lengths.
-/

theorem idxWeighted (x y z : Nat) :
    (x+z)+2*(x+y)+3*(y+z) = 3*x+5*y+4*z := by
  omega

/-!
# 8. A sum of networks can change the best cut

Suppose Z is the sum of m restrictions of wire products, with m positive. We can bound its rank at any cut by the sum of the ranks at that cut of the m inputs. The column space of a sum lies in the sum of the column spaces. Consequently the logarithmic rank is bounded by the largest of the input loads there plus log₂ m, whenever Z is nonzero.

**Figure 8 · A changing winner.** The first two rows give the loads of the individual networks. Taking a maximum in each column can select a different network at different cuts.

To integrate this inequality we need to know which network witnesses the largest load. If the winner depends on the cut, taking the integral of the pointwise maximum may lose a linear amount in the number of copies. An exact example exposes the problem even without approximation.

## Two blocks, two locations for a bit

Take an equilateral triangle of side one. In the first tensor put a wire of dimension d on AB and a trivial factor at C. In the second put a wire of dimension d on BC and a trivial factor at A. Take the direct sum at every station. Each block embeds into the common space by its own local inclusion. The direct sum is therefore a sum of two restrictions.

At the cut separating A the flattening is a block matrix with ranks d and one. The rank of the direct sum is d+1. At B both ranks are d, giving 2d. At C the rank is again d+1. These rank additions hold because a nontrivial cut retains separate block labels on both sides. By the calculation in Chapter 7 each of the three cuts has weight one half.

Put d equal to two to the power n. The largest single wire cost is n. The integrated logarithm of rank of the output equals log₂(d+1) plus one half of n+1, hence is greater than three halves of n. Even a constant number of summands can produce a growing gap for C. This output is a direct sum. It has not been shown to be a product of independent shared indices. There is no contradiction with the special lower bound we will study for such products.

**Proposition 8.1 · The envelope is expensive.** In units of twice the integrated weight, the load triples (n,n,0) and (0,n,n) each cost 2n. Their pointwise maximum costs 3n.

**Proof.** The first terminal selects the first triple, the last selects the second, and the middle terminal is indifferent. Adding the readings gives the asserted three totals.
-/

theorem idxEnvelope (n : Nat) :
    n+n+0 = 2*n ∧ 0+n+n = 2*n ∧
    max n 0 + max n n + max 0 n = 3*n := by
  omega

def idxCandidate (n : Nat) (k : Bool) (x : Option Bool) :=
  if x = some k then 0 else n

/-!

**Exercise 8.2 · Quantifiers in the wrong order.** Find, for every positive n, two lists of three readings for which every coordinate has a witness reaching n but neither list reaches n at every coordinate.

**Solution.** Use the two lists just displayed. Label the first station false, the last true and the middle by the extra element of an option type. The first list misses the last station, and the second misses the first.
-/

theorem idxOrder (n : Nat) (h : n > 0) :
    (∀ x, ∃ k, idxCandidate n k x = n) ∧
    ¬ ∃ k, ∀ x, idxCandidate n k x = n := by
  constructor
  · intro x
    cases x with
    | none => exact ⟨true,rfl⟩
    | some b =>
      cases b <;> first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
  · rintro ⟨k,f⟩
    have e := f (some k)
    simp [idxCandidate] at e
    omega

/-!
## When the elementary method does suffice

Suppose there is a single network W among the inputs whose load is within η of the maximum at every cut encountered by projection. We can now integrate with the same witness everywhere. The additive overhead η + log₂ m is charged on the set of nontrivial thresholds. That set has mass Δ(S), since for each direction its length is the projected width of all stations. This proves

C(Z) ≤ w(W) + Δ(S)(η + log₂ m).

For instance, use the same wiring diagram in all summands, changing only the local maps. Then η can be zero. More generally one can compare edge capacities on the same set of stations. If all networks use at most a total of η extra bits compared with W after keeping only positive differences of capacities, the same bound holds. Crossing a cut uses only a subset of the edges.

**Lemma 8.3 · Bounding the excess.** For three edge capacities a,b,c and comparison values x,y,z, the excess across the isolated first terminal is at most the sum of all three positive edge excesses. Use natural subtraction for positive parts.

**Proof.** Separate the difference of sums into the two signed differences and replace each by its positive part. The unused term is nonnegative.
-/

theorem idxExcess (a b c x y z : Nat) :
    (a+c)-(x+z) ≤ (a-x)+(b-y)+(c-z) := by
  omega

/-!

**Exercise 8.4 · Make the loss explicit.** Let the loads for two choices be (5,2,4) and (4,4,3). The cut weights are one, two and three. Compute both weighted totals, the weighted maximum profile and the smallest uniform slack for using the first choice everywhere.

**Solution.** The totals are 21 and 21. The maximum profile (5,4,4) costs 25. The first choice misses by two at the middle cut and nowhere else. Thus the uniform slack is two, although charging two on every cut overestimates the loss. These are abstract readings used to test the inequality.
-/

theorem idxThreeCosts :
    (5+2*2+3*4 : Nat) = 21 ∧ 4+2*4+3*3 = 21 ∧
    5+2*4+3*4 = 25 ∧ max (5-5) (max (4-2) (4-4)) = 2 := by
  decide

/-!
# 9. Keeping the two errors separate

Let Y be a specified product of independent diagonals with coefficients zero or one. We want to recognize a good approximation even when the visible entries have been changed by large multiples of an integer. The basic equation throughout this book is

**Figure 9 · Two error scales.** Each large lattice site is the center of a small norm window. The norm constraint applies to the remainder after choosing the site.

Y = Z + G + E.

All entries of Z are integer multiples of two to the power −b, with b a nonnegative integer. All entries of G are integers divisible by two to the power q, with q a positive integer. The relative error ε is the Frobenius norm of E divided by that of Y. We keep the product basis fixed. Allowing arbitrary changes of output coordinates after measuring these errors would change both conditions.

One should imagine that Z admits a useful description by restricted wire products. The local maps in that description may have arbitrary complex entries. The arithmetic requirement is on their final sum. An attempt to impose it on each factor or even on each summand would answer a more restrictive question. Likewise there is no a priori upper bound on the norm of G.

## A scalar microscope

At target value one take q = 3 and b = 2. With G equal to 80 and E equal to one quarter, the entry of Z is −79 and one quarter. The ordinary distance from one is large, yet the residual after the allowed correction is small. Clearing denominators turns the target into 4, the approximate entry into −317 and the divisible correction into 320. The final unit of discrepancy is the small error in the scaled coordinates.

**Example 9.1 · A family of large corrections.** For every integer k, the scaled target four is the sum of the approximate entry 3−32k, the correction 32k and a residual one. The correction is divisible by 32. The distance from the scaled target has no fixed upper bound as k grows.

**Proof.** Cancel the two opposite multiples of 32 in the sum and exhibit k as quotient. For any natural bound n choose k equal to n+1, making the signed difference from the approximation to the target exceed n.
-/

theorem idxLargeError :
    (∀ k : Int, (3-32*k)+32*k+1 = 4 ∧ 32 ∣ 32*k) ∧
    ∀ n : Nat, ∃ k : Int, (n:Int) < 4-(3-32*k) := by
  constructor
  · intro k
    exact ⟨by omega, k, rfl⟩
  · intro n
    exact ⟨(n:Int)+1, by omega⟩

/-!

**Exercise 9.2 · Uniqueness in a narrow window.** After clearing denominators suppose two decompositions of the same integer discrepancy use corrections divisible by 32 and residuals strictly between −16 and 16. Prove both parts agree. What happens at the endpoints?

**Solution.** The difference of the residuals is a multiple of 32 strictly between −32 and 32, hence zero. The two corrections must then agree. On the closed window, 16 can be written as zero plus 16 or as 32 minus 16.
-/

theorem idxWindow (a b r s : Int) (e : 32*a+r = 32*b+s)
    (p : -16 < r ∧ r < 16) (q : -16 < s ∧ s < 16) :
    (a = b ∧ r = s) ∧ (0: Int)+16 = 32+(-16) := by
  omega

/-!
## When a norm estimate gives an exact statement

The residual E is automatically dyadic with the same denominator bound as Z. A nonzero entry therefore has absolute value at least two to the power −b. If the entire Frobenius norm is strictly below that threshold the residual vanishes. This forces a strong exact conclusion for a fixed target. For a growing tensor power, the hypothesis may be far too strong. Even a relative error tending to zero can have growing absolute norm.

To quantify this, every nonzero residual contributes at least two to the power −2b to the squared norm. Thus at most 2 raised to 2b times the squared norm of E entries can be nonzero. A support estimate can still be weak if the exceptional entries are scattered across many rows. The next part will replace counting rows by a bound on a kernel dimension.

-/

def idxNonzero : List Nat → Nat
  | [] => 0
  | a :: xs => (if a = 0 then 0 else 1) + idxNonzero xs

/-!

**Lemma 9.3 · An integer support bound.** For a list of nonnegative squared magnitudes in scaled integer units, the count of nonzero entries is at most the sum of the magnitudes.

**Proof.** Remove the first entry. If it is zero neither quantity changes. Otherwise the count increases by one while the total increases by at least one. Apply induction.
-/

theorem idxSupport (xs : List Nat) : idxNonzero xs ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    rw [idxNonzero, List.sum_cons]
    split <;> omega

/-!

**Exercise 9.4 · A drifting scale.** For a product with squared norm four per copy, let n = 2m. An error has squared norm 4 to the power m. Express the squared relative error as a reciprocal power and show that the absolute squared error grows at least linearly in m.

**Solution.** The target squared norm is 4 to the power 2m, the square of 4 to the power m. Division leaves the reciprocal of 4 to the power m. For the lower bound start at one and note that multiplication by four raises every positive integer by at least one. The reciprocal therefore tends to zero even though the absolute squared error grows.
-/

theorem idxDrift (m : Nat) :
    4^(2*m) = (4^m:Nat)*(4^m) ∧ m+1 ≤ 4^m := by
  constructor
  · rw [Nat.two_mul, Nat.pow_add]
  · induction m with
    | zero => decide
    | succ m h => rw [Nat.pow_succ]; omega

/-!
# 10. What each error can do alone

Fix a cut of the stations. Write r for the rank of the target flattening and R for the rank of the flattening of Z, both over the complex numbers. Throughout Chapters 10–17 the tensors have the shapes and basis of Chapter 9. We use Y = Z + G + E with exponents b ≥ 0 and q ≥ 1, and allow any upper bound ε less than one for the relative Frobenius error. We will derive the cut estimate of Section 2 of the preprint Arithmetic tensor geometry by OpenAI. The point of the proof is that a single matrix must pass two quite different tests.

## If the divisible part vanishes

Recall the r equal nonzero singular values from Chapter 3. Call their common value σ. The target matrix acts on the span of its r right singular vectors by an isometry times σ. Restrict Z to this subspace. Its rank is at most R, so when R ≤ r its kernel in the subspace has dimension at least r−R. Choose that many orthonormal vectors in the kernel. On each such vector E equals Y because G is zero. Each test contributes σ² to the squared Frobenius norm of E, by extending the vectors to an orthonormal basis. Chapter 12 will give the norm argument in detail. Consequently

(r−R)σ² ≤ ε² r σ².

Thus R ≥ (1−ε²)r, a bound that also holds for R greater than r. It is sharp at the discrete values obtained by retaining any R of the r orthogonal summands. In the original coordinates these summands are zero-one rectangles with disjoint supports, so retaining them even respects the entry grid. This single-error argument does not need the grid condition.

To see the exact rounding, let ε² be bounded above by a rational number h/d. The inequality with integer quantities is d(r−R) ≤ hr when R ≤ r. Equivalently dR ≥ (d−h)r. This last form works even for larger R.
-/

def arBudget (h d r R : Nat) := d*r ≤ d*R + h*r

/-!

**Lemma 10.1 · Moving the loss.** If h is at most d, the budget inequality is equivalent to the lower bound (d−h)r ≤ dR.

**Proof.** Distribute the product by r over d−h. The difference is not truncated since hr is at most dr. Move the hr term to the other side.
-/

theorem arRetained (h d r R : Nat) (u : h ≤ d) :
    arBudget h d r R ↔ (d-h)*r ≤ d*R := by
  unfold arBudget
  rw [Nat.sub_mul]
  have k := Nat.mul_le_mul_right r u
  omega

/-!

**Exercise 10.2 · A cutoff between integers.** For rank seventeen and relative error at most one third, how many of the seventeen singular directions must the approximant retain in the sense of rank? Check that losing one direction actually fits the budget.

**Solution.** Squaring one third gives one ninth. The permitted loss is at most seventeen ninths, strictly less than two. Rank at least sixteen is therefore necessary. Deleting one orthogonal rectangle consumes one seventeenth of the squared total and meets the bound.
-/

theorem arRound (R : Nat) :
    arBudget 1 9 17 R ↔ 16 ≤ R := by
  unfold arBudget
  omega

/-!
## If the norm error vanishes

Now put E equal to zero and let G be arbitrarily large subject to its divisibility. Choose any of the identity blocks in Chapter 3. The restriction of Z is the identity matrix minus an integer matrix with all entries even. Its determinant is odd. Indeed the identity permutation term in the determinant expansion is a product of odd diagonal entries, and each nonidentity permutation uses an even off-diagonal entry. This proves R ≥ r without any loss and regardless of the purported denominator budget. Here Z is automatically integral since Y and G are.

For a two by two example write the divisible correction as twice a matrix with rows (a,b) and (c,d). The determinant of the corrected block expands as one plus twice an integer.
-/

def arDet (a b c d : Int) := a*d-b*c

/-!

**Proposition 10.3 · An odd minor.** Subtracting any twice-integral two by two matrix from the identity leaves a nonzero determinant.

**Proof.** The expansion is 1 + 2(2ad−a−d−2bc). The parenthesized number is integral. Its double cannot equal minus one.
-/

theorem arOdd (a b c d : Int) :
    arDet (1-2*a) (-2*b) (-2*c) (1-2*d) ≠ 0 := by
  have h : arDet (1-2*a) (-2*b) (-2*c) (1-2*d) =
      1 + 2*(2*(a*d)-a-d-2*(b*c)) := by
    simp only [arDet, Int.sub_mul, Int.mul_sub, Int.one_mul,
      Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [show 2*a*(2*d) = 2*(2*(a*d)) by ac_rfl,
      show 2*b*(2*c) = 2*(2*(b*c)) by ac_rfl]
    omega
  rw [h]
  omega

/-!
## A first failure of combining the conclusions

Take the identity of size two. Let M = 2^q and use b = q. Choose Z with rows (1,−M) and (−1/M,1). The second row is minus the first divided by M, so Z has rank one. Add G with the single entry M at position (1,2) and E with the single entry 1/M at position (2,1). This gives exactly the target. The squared relative error is 1 divided by 2M² and tends to zero. Neither single-error rank conclusion holds for this family with two errors. The number of denominator bits has grown just as fast as the number of congruence bits.

**Exercise 10.4 · Remove the denominators.** Multiply Z in this example by M. Verify the zero determinant and the dependence of its rows using integer arithmetic.

**Solution.** The rows become (M,−M²) and (−1,M). Adding M times the second row to the first gives zero. Equivalently the two diagonal products in the determinant are both M². For the intended positive M the second row guarantees positive rank.
-/

theorem arCollapse (m : Int) :
    arDet m (-(m*m)) (-1) m = 0 ∧
    m+m*(-1) = 0 ∧ -(m*m)+m*m = 0 := by
  simp [arDet]
  omega

/-!
# 11. Find one accurate block

A flattening can be very rectangular. A determinant requires a square matrix. One might try to average columns or form a Gram matrix. Both options change the numbers on which the divisibility hypothesis depends. We will instead select actual entries. The relative error condition alone will tell us where to look.

**Figure 11 · A sequence of restrictions.** First choose a block with favorable relative error. Inside it, project to a kernel and find a minor of the correction.

For our fixed cut, let A count consistent assignments of all labels internal to the row side and C the corresponding number on the column side. Each pair of internal assignments specifies an r by r block of the target. Recall that every block is an identity matrix after using a common order on the crossing assignments. The blocks are disjoint as sets of entries, even though they may share row indices or column indices. All other target entries vanish because some label already disagrees with itself on one side.

## Spend squared error only once

Set N = AC. It is positive, even in the absence of internal labels, since an empty list has one assignment. The target has exactly Nr nonzero entries, all ones. Associate to block j the number e(j) obtained by adding the squared absolute values of E on its r² entries. Then

Σ e(j) ≤ ‖E‖² ≤ ε² Nr.

The norm here and throughout these chapters is the Frobenius norm. The first inequality can be strict if some error is on inconsistent rows or columns. If every block had e(j) greater than ε²r, summing those strict inequalities would violate the display. Choose one block with e(j) at most ε²r and write Z₀,G₀,E₀ for the corresponding restrictions.

Because every residual entry is an integer multiple of 2 raised to −b, multiplying e(j) by 2 raised to 2b gives a natural number. We may therefore study the averaging argument on lists of integers. To avoid assuming any rational form for ε, first compare with the actual average using the list length.
-/

def arSmall (xs : List Nat) (a : Nat) := xs.length * a ≤ xs.sum

/-!

**Lemma 11.1 · A list minimum.** Every nonempty list of natural numbers contains an entry no larger than every other entry.

**Proof.** A singleton supplies its unique entry. If the tail is nonempty, obtain its least entry by induction and compare it with the head. Keep the smaller. It occurs in the list and bounds both the head and the tail from below.
-/

theorem arLeast (xs : List Nat) (h : xs ≠ []) :
    ∃ a ∈ xs, ∀ y ∈ xs, a ≤ y := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons x xs ih =>
    by_cases e : xs = []
    · subst xs
      exact ⟨x,by simp,by simp⟩
    obtain ⟨a,p,k⟩ := ih e
    by_cases t : x ≤ a
    · refine ⟨x,by simp,?_⟩
      intro y w
      rcases List.mem_cons.mp w with rfl | w
      · exact Nat.le_refl _
      · exact Nat.le_trans t (k y w)
    · refine ⟨a,List.mem_cons_of_mem x p,?_⟩
      intro y w
      rcases List.mem_cons.mp w with rfl | w
      · omega
      · exact k y w

/-!

**Proposition 11.2 · Paying for every block.** If a is at most every entry of a finite list, the number of entries times a is at most their sum.

**Proof.** The empty sum gives zero on both sides. Remove the first entry. It contributes at least a, and each remaining entry satisfies the same hypothesis. Add the estimate for the remaining list.
-/

theorem arCharge (xs : List Nat) (a : Nat)
    (h : ∀ y ∈ xs, a ≤ y) : arSmall xs a := by
  unfold arSmall
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have k := ih (fun y p => h y (List.mem_cons_of_mem x p))
    have u := h x (by simp)
    rw [List.length_cons, Nat.add_mul, Nat.one_mul, List.sum_cons]
    omega

/-!

**Theorem 11.3 · Select a representative.** Given a nonempty list of squared errors in common units, some entry times the number of blocks is at most the sum of all entries.

**Proof.** Take the minimum and apply the charge estimate to the entire list. Dividing by the common scale and the positive block count gives the desired average inequality in ordinary real units.
-/

theorem arBlock (xs : List Nat) (h : xs ≠ []) :
    ∃ a ∈ xs, arSmall xs a := by
  obtain ⟨a,p,k⟩ := arLeast xs h
  exact ⟨a,p,arCharge xs a k⟩

/-!
## What the selected block inherits

A submatrix is obtained by restricting the domain to a coordinate subspace and projecting the range. Neither operation can increase rank. Thus the rank of Z₀ is at most R. Restriction also preserves both entry grids. Define B = Z₀ + G₀. The crucial identity is B = I − E₀ in size r. Only B is known to be close to the identity, and only Z₀ is known to have rank bounded by R. Confusing the two matrices would rule out the example of Chapter 10.

**Exercise 11.4 · A risky fixed choice.** Three blocks have squared errors 10, 1 and 1 in common units. The proposed budget per block is four. Check that the first block fails while the average criterion succeeds. Could a fourth block of squared error five be added without changing this budget?

**Solution.** The total twelve meets the budget exactly. The first contribution exceeds four, but either small entry passes the average test. A fourth contribution of five raises the total to seventeen, exceeding the enlarged allowance of sixteen. Nothing in the argument selects the first block in advance.
-/

theorem arRisk :
    ¬ arSmall [10,1,1] 10 ∧ arSmall [10,1,1] 1 ∧
    [10,1,1,5].sum > (4*4 : Nat) := by
  unfold arSmall
  decide

/-!
# 12. The kernel must be paid for

We have a square matrix B = I − E₀ of size r. The squared Frobenius norm of E₀ is at most ε²r. Set s equal to the rank of B. How many directions of the identity could this perturbation have erased? This is a problem in ordinary Euclidean geometry, and it admits a sharp answer independent of the entry grids.

## Why an orthonormal basis is allowed

For any matrix M with r columns and any orthonormal basis u₁ through uᵣ of its domain, the sum of the squared norms of Muᵢ is the squared Frobenius norm. Indeed take the unitary matrix U with columns uᵢ. The sum in question is the trace of U† M† M U, where the dagger denotes conjugate transpose. By cyclicity it is the trace of M† M since U U† is the identity. The diagonal of M† M consists of squared column norms. This verifies the claim. Cyclicity itself follows by summing the products of entries with interchanged indices.

There is a subtle distinction here. We are free to change the basis for the purpose of evaluating a norm. We must keep the original coordinates for the divisibility test of Chapter 13. Applying a general unitary matrix to G₀ would destroy the information that its entries are integral multiples of a given integer.

Choose an orthonormal basis of the kernel of B and extend it to one of the domain. On every kernel vector u we have E₀u = u. Thus each of the first r−s basis vectors contributes exactly one to the total. The remaining contributions are nonnegative. This proves

r−s ≤ ‖E₀‖² ≤ ε²r,     hence     s ≥ (1−ε²)r.

In particular s is positive because r is positive and ε is strictly smaller than one. If equality holds in the first inequality, E₀ must vanish on the orthogonal complement of the kernel. It is then the orthogonal projection onto that kernel. Deleting a chosen set of coordinate directions gives examples with equality.

## The equivalent singular value statement

The nonnegative singular values of a complex matrix are the square roots of the eigenvalues of M†M counted with multiplicity. The kernel of this positive semidefinite matrix equals that of M, by the identity giving the squared norm of Mu as the inner product of u with M†Mu. Diagonalizing M†M by the spectral theorem shows that the sum of the squared singular values is precisely the same trace. In this language B has s nonzero singular values and E₀ must spend at least one unit of squared norm on each of the r−s lost directions. The kernel argument never requires B to be normal.

To see the invariance of the error budget in rational coordinates, rotate a row with entries x,y by the orthogonal matrix whose first row is (3,−4)/5 and second row (4,3)/5. The following calculation uses the two new coordinates before dividing by five.
-/

def arRotX (x y : Int) := 3*x-4*y
def arRotY (x y : Int) := 4*x+3*y

/-!

**Lemma 12.1 · A rotation with a denominator.** The sum of the squares of the transformed numerators equals twenty-five times the original sum of squares.

**Proof.** The mixed terms have opposite coefficients, minus twenty-four and plus twenty-four. Each square has coefficient nine plus sixteen. Collect the terms using commutativity of integer multiplication.
-/

theorem arRotate (x y : Int) :
    arRotX x y * arRotX x y + arRotY x y * arRotY x y =
      25*(x*x+y*y) := by
  simp only [arRotX, arRotY, Int.sub_mul, Int.mul_sub,
    Int.add_mul, Int.mul_add, Int.mul_assoc]
  simp only [Int.mul_left_comm x (3:Int),
    Int.mul_left_comm x (4:Int),
    Int.mul_left_comm y (3:Int), Int.mul_left_comm y (4:Int),
    Int.mul_comm y x]
  omega

/-!

**Exercise 12.2 · What did the rotation lose?** Rotate the pair (2,0). Show that its first new coordinate is not an integer although its former entries were both even. Check the equality of squared norms after clearing denominators.

**Solution.** The two numerators are six and eight. Five does not divide six. Yet thirty-six plus sixty-four is one hundred, which becomes four upon division by twenty-five. Thus keeping the norm gives no guarantee about the grid.
-/

theorem arRotGrid :
    ¬ (5 : Int) ∣ arRotX 2 0 ∧
    arRotX 2 0 * arRotX 2 0 + arRotY 2 0 * arRotY 2 0 = 100 := by
  decide

/-!

**Proposition 12.3 · Strict positivity in a rational budget.** Let h/d be a squared error allowance strictly below one with natural h,d. For positive r the cleared inequality dr ≤ ds+hr forces positive s.

**Proof.** If s were zero this would give dr at most hr, contradicting h less than d after multiplying by positive r.
-/

theorem arLive (r s h d : Nat) (hr : 0 < r) (hd : h < d)
    (e : arBudget h d r s) : 0 < s := by
  have k := Nat.mul_lt_mul_of_pos_right hd hr
  unfold arBudget at e
  by_cases z : s = 0
  · rw [z, Nat.mul_zero] at e
    omega
  · omega

/-!

**Exercise 12.4 · How many directions at half error?** For relative error one half and a block of size 101, determine the least rank allowed by the kernel estimate.

**Solution.** The squared loss bound is 101/4. At most twenty-five directions can vanish, leaving at least seventy-six. A diagonal matrix with twenty-five zeros and seventy-six ones attains this rank and differs from the identity on precisely the lost directions.
-/

theorem arHalf (s : Nat) : arBudget 1 4 101 s ↔ 76 ≤ s := by
  unfold arBudget
  omega

/-!
# 13. How much of a minor comes from divisible rows?

We need to separate Z₀ from G₀ in B. The norm argument gave a lower bound for s, the rank of their sum. The rank R of Z on the whole cut might be much smaller, at least in principle. For the interesting case assume R ≤ s. The other case already gives R greater than (1−ε²)r or equal to a larger integer.

**Figure 13 · Rows of a minor.** Each selected divisible row supplies a common factor to every determinant term. Extract the product before comparing absolute sizes.

Choose a nonzero s by s minor of B and call its determinant D. Such a minor exists by Gaussian elimination. More explicitly choose s independent columns. Their matrix has row rank s so choose s independent rows there. The resulting square submatrix is invertible. There is no reason for the sets of chosen rows and columns to coincide.

## Clear once, before expansion

Put m = 2 raised to b and M = 2 raised to the sum b+q. Multiplying the chosen matrix by m multiplies its determinant by m to the power s. The chosen portion of mZ₀ is integral and has rank at most R. The chosen portion of mG₀ is entrywise divisible by M. Denote these two integral matrices by A and C.

Expand det(A+C) by multilinearity in the rows. In a term using j rows from A, the other s−j rows come from C. Any term with j greater than R vanishes. Indeed those j selected rows of A alone are linearly dependent, and the same dependence, with zero coefficients for rows coming from C, holds in the mixed matrix. Every other term contains the factor M to the power s−j by extracting M separately from each C row. The residual determinant is an integer. Since j is at most R, every surviving term is therefore divisible by M to the power s−R.

The whole determinant is a nonzero integer divisible by that common power. Its absolute value is at least the power itself. Dividing by m to the power s gives

|D| ≥ 2 raised to the exponent q(s−R) − bR.

The exponent need not be positive. Working with the cleared determinant until the last division avoids the ambiguous idea of divisibility by a negative power of two.

## A two-row expansion

In a two by two minor suppose A has rank at most one and C equals M times a matrix with entries u,v,w,z. Write the two rows of A as (a,b) and (c,d). The pure A contribution vanishes and every remaining term contains M.
-/

def arMixedRows (a b c d u v w z m : Int) :=
  arDet (a+m*u) (b+m*v) (c+m*w) (d+m*z)

/-!

**Proposition 13.1 · The first forced factor.** If ad−bc vanishes, the two-row mixed determinant is divisible by m for all integer entries and m.

**Proof.** Expand the two products and cancel ad−bc. The two mixed determinants contribute m times az+ud−bw−vc. The remaining determinant contributes m squared times uz−vw. Their sum has the required factor.
-/

theorem arMixedFactor (a b c d u v w z m : Int)
    (h : arDet a b c d = 0) :
    m ∣ arMixedRows a b c d u v w z m := by
  refine ⟨a*z+u*d-b*w-v*c+m*(u*z-v*w),?_⟩
  unfold arDet at h
  simp only [arMixedRows, arDet, Int.add_mul, Int.mul_add,
    Int.mul_sub, Int.mul_assoc]
  rw [Int.mul_left_comm a m z, Int.mul_left_comm b m w,
    Int.mul_left_comm u m z, Int.mul_left_comm v m w]
  omega

/-!

**Lemma 13.2 · A common exponent.** Let j ≤ R ≤ s be natural. The power M to the exponent s−R divides the power M to the exponent s−j over the integers.

**Proof.** Split s−j as (s−R)+(R−j). The power with exponent R−j is the additional integer factor. No division by M is needed.
-/

theorem arUniform (M : Int) (j R s : Nat) (h : j ≤ R)
    (k : R ≤ s) : M^(s-R) ∣ M^(s-j) := by
  refine ⟨M^(R-j),?_⟩
  rw [← Int.pow_add, show s-R+(R-j) = s-j by omega]

/-!

**Exercise 13.3 · Cancellation cannot remove the common factor.** Given a list of signed determinant contributions, each divisible by a fixed integer, prove the same divisibility for their sum.

**Solution.** The empty sum is zero. For a nonempty list obtain integral quotients for the first term and the tail sum using induction. Add those two quotients and distribute the common factor to recover the original sum.
-/

theorem arSumFactor (M : Int) (xs : List Int)
    (h : ∀ x ∈ xs, M ∣ x) : M ∣ xs.sum := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,e⟩ := h x (by simp)
    obtain ⟨b,f⟩ := ih (fun t p => h t (List.mem_cons_of_mem x p))
    exact ⟨a+b,by rw [List.sum_cons,e,f,Int.mul_add]⟩

/-!

**Exercise 13.4 · Audit the denominator tax.** Compare the cleared exponent (q+b)(s−R) with the exponent bs paid to return to the original determinant. Simplify the net exponent in signed arithmetic.

**Solution.** The contributions bs cancel. What remains is q times the number of forced divisible rows minus b times the number of possible dyadic rows. For s = 5, R = 3, q = 2 and b = 3 it is minus five. Replacing that negative exponent by zero would impose a false bound.
-/

theorem arTax (q b s R : Int) :
    (q+b)*(s-R)-b*s = q*(s-R)-b*R ∧
    (2+3)*(5-3)-3*5 = (-5 : Int) := by
  rw [Int.add_mul, Int.mul_sub b]
  omega

/-!
# 14. How large can the same minor be?

Let J be the submatrix of the identity picked by the row and column lists of Chapter 13. It is a partial permutation matrix. Every row contains at most one nonzero entry and the columns containing these entries are distinct. If k indices are common to the two lists then its squared Frobenius norm is k, at most s. Write F for the corresponding submatrix of E₀. Deleting entries cannot increase the squared norm, a sum of nonnegative terms, so ‖F‖ ≤ ε√r. The selected determinant D is that of J−F.

The triangle inequality for the Euclidean norm on all s² entries gives

‖J−F‖ ≤ √k + ε√r ≤ √s + ε√r.

The error estimate only controls the cost of the entire r by r block. Replacing √r in the second term by √s would presume that the energy is uniformly distributed among its rows. All that energy could have been placed inside the minor.

## Volume from row lengths

Let a square matrix A have rows of lengths t₁ through tₛ. Hadamard's inequality bounds the absolute value of its determinant by the product of these lengths. If the rows are dependent the determinant vanishes. Otherwise subtract from each successive row its orthogonal projection on the span of previous rows. These row additions leave the determinant unchanged. The resulting rows are orthogonal, with lengths at most the original lengths by the Pythagorean identity. The product of the new matrix with its conjugate transpose is diagonal with the squared new lengths on its diagonal. Taking determinants and square roots proves the inequality.

By the arithmetic-geometric mean inequality on the squared lengths, the product of row lengths is at most (‖A‖/√s) raised to s. One proof for positive squared lengths divides them by their mean and applies the inequality ln x ≤ x−1 to the ratios. The sum of the right sides is zero. Exponentiating shows the product of the ratios is at most one. A zero length gives the result immediately. Combining this estimate with the preceding norm bound gives

|D| ≤ (1 + ε√(r/s)) raised to s.

Alternatively use the singular values of A instead of its row lengths. Their product is the absolute determinant by taking the determinant of A†A. Their sum of squares is ‖A‖². The same arithmetic-geometric mean argument gives exactly the bound just used. The row proof shows that a full singular value decomposition is unnecessary.

## Seeing both inequalities in dimension two

For two real rows the difference between the squared product of lengths and the squared determinant is the square of their dot product. The arithmetic-geometric mean step contributes a second square, the squared difference of the row energies after clearing a factor four.
-/

def arEnergy (a b : Int) := a*a+b*b

/-!

**Theorem 14.1 · The orthogonality defect.** For integer coordinates a,b,c,d, the squared determinant plus the squared dot product is the product of the two row energies.

**Proof.** In the determinant square the mixed terms are both minus abcd. In the dot product square both mixed terms are plus abcd. Cancel those terms. The four remaining terms are the choices of one squared entry in each row.
-/

theorem arArea (a b c d : Int) :
    arDet a b c d * arDet a b c d + (a*c+b*d)*(a*c+b*d) =
      arEnergy a b * arEnergy c d := by
  simp only [arDet, arEnergy, Int.sub_mul, Int.mul_sub,
    Int.add_mul, Int.mul_add]
  rw [show a*d*(a*d) = a*a*(d*d) by ac_rfl,
    show a*d*(b*c) = a*b*(c*d) by ac_rfl,
    show b*c*(a*d) = a*b*(c*d) by ac_rfl,
    show b*c*(b*c) = b*b*(c*c) by ac_rfl,
    show a*c*(a*c) = a*a*(c*c) by ac_rfl,
    show a*c*(b*d) = a*b*(c*d) by ac_rfl,
    show b*d*(a*c) = a*b*(c*d) by ac_rfl,
    show b*d*(b*d) = b*b*(d*d) by ac_rfl]
  omega

/-!

**Lemma 14.2 · The equal-energy defect.** For two integer energies x and y, their squared sum minus four times their product is the square of their difference.

**Proof.** Expand both squares. The mixed terms change sign and the difference between the two expansions is four times xy.
-/

theorem arImbalance (x y : Int) :
    (x+y)*(x+y)-4*(x*y) = (x-y)*(x-y) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_comm y x]
  omega

/-!

**Exercise 14.3 · Recover the norm bound.** Use the two identities to show that four times the squared determinant is at most the square of total energy. When is equality possible over the reals?

**Solution.** The total square exceeds four times the squared determinant by the squared energy difference plus four times the squared dot product. Both are nonnegative. They vanish together precisely when the two rows have equal lengths and are orthogonal, including the all-zero case.
-/

theorem arBoundTwo (a b c d : Int) :
    4*(arDet a b c d * arDet a b c d) ≤
      (arEnergy a b + arEnergy c d)*
        (arEnergy a b + arEnergy c d) := by
  have h := arArea a b c d
  have k := arImbalance (arEnergy a b) (arEnergy c d)
  have sq : ∀ x : Int, 0 ≤ x*x := by
    intro x
    by_cases t : 0 ≤ x
    · exact Int.mul_nonneg t t
    · have n : 0 ≤ -x := by omega
      simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using
        Int.mul_nonneg n n
  have j := sq (a*c+b*d)
  have l := sq (arEnergy a b-arEnergy c d)
  omega

/-!

**Exercise 14.4 · A nonprincipal witness.** Give a rank-one matrix of size two all of whose principal minors of order one vanish. For an entry of size one in such a witness, which term of J−F accounts for the full value?

**Solution.** Use a matrix with a single one in the upper right position. Its image is the first coordinate line. Both diagonal entries vanish but the off-diagonal minor is one. The corresponding J is zero, so the full entry is supplied by minus the error. This example tests the minor selection step by itself and need not obey the relative error constraint.
-/

theorem arOffDiagonal :
    let m := fun i j : Bool => if !i && j then 1 else (0:Int)
    m false true = 1 ∧ (∀ i, m i i = 0) ∧
      arDet (m false false) (m false true)
        (m true false) (m true true) = 0 := by
  decide

/-!
# 15. The cut estimate with two errors

We now have a lower and upper estimate for the same nonzero minor. Recall the assumptions in full. A target Y is a tensor product of shared indices of positive finite sizes. A cut groups the stations into two nonempty sides. In the given product basis write Y = Z + G + E. Entries of Z belong to the dyadic grid with step 2 raised to −b. Entries of G are multiples of 2 raised to q. The integers satisfy b ≥ 0 and q ≥ 1. The Frobenius norm of E is at most ε times that of Y for 0 ≤ ε < 1. Write r and R for the respective cut ranks of Y and Z.

**Figure 15 · One minor, two estimates.** A nonzero determinant admits a lower bound from divisibility and an upper bound from the row norms. Comparing them bounds the lost rank.

**Rank estimate.** Define λ = 1−ε² and c = log₂(1+ε/√λ). Then

R ≥ λr (q−c)/(q+b).

This is the two-error rank theorem in Section 2 of Arithmetic tensor geometry. The proof below combines the geometric and arithmetic estimates. The formal statements in the chapter check the inequalities after rational quantities have been cleared or bounded.

## The comparison at the actual rank

From Chapters 11 and 12 there is an identity block on which B = Z₀+G₀ has rank s at least λr. Both λ and r are positive. Suppose first that R ≤ s. The two determinant bounds yield

2 raised to (q(s−R)−bR) ≤ |D| ≤ (1 + ε√(r/s)) raised to s.

Take logarithms to base two and collect both terms involving R. The result is

(q+b)R ≥ s(q − log₂(1+ε√(r/s))).

Since s ≥ λr, the square root is at most 1/√λ. The logarithm is increasing, so the right side is at least s(q−c). If q−c is positive, replacing s by λr preserves a lower bound. If q−c is zero or negative, the asserted inequality follows from R ≥ 0. This sign check matters. Replacing the positive s by a smaller value against a negative coefficient would go in the wrong direction.

When R is greater than s the estimate also follows directly. Indeed c ≥ 0, so (q−c)/(q+b) ≤ 1. The bound cannot exceed λr, already at most s. This completes the argument in every case.

## A version with integer certificates

Suppose we can bound λ below by a/d and c above by u/v, with a,u natural and d,v positive. For a positive lower estimate require u ≤ vq. Define the margin as vq−u. Multiplying the desired inequality by dv(q+b) leaves no division. The next lemmas spell out the monotonicity steps. They are useful when certifying a numerical example without trusting floating point roundoff.
-/

def arMargin (q v u : Nat) := v*q-u

/-!

**Lemma 15.1 · Collect rank terms.** Suppose a cleared logarithmic bound says vqs ≤ v(q+b)R + us, with u ≤ vq. Then s times the margin is at most v(q+b)R.

**Proof.** Commute s to the right and distribute the subtraction. The subtracted quantity is us. Moving it across gives the supplied inequality.
-/

theorem arCollect (v q b R s u : Nat) (h : u ≤ v*q)
    (e : v*q*s ≤ v*(q+b)*R + u*s) :
    s * arMargin q v u ≤ v*(q+b)*R := by
  have k := Nat.mul_le_mul_right s h
  unfold arMargin
  rw [Nat.mul_comm s, Nat.sub_mul]
  omega

/-!

**Theorem 15.2 · Transfer two lower estimates.** Assume ar ≤ ds and s times m is at most wR for natural quantities. Then arm ≤ dwR.

**Proof.** Multiply the first inequality by m, a nonnegative margin. Multiply the second by d. Reassociate the common term and use transitivity. Here w will equal v(q+b).
-/

theorem arTransfer (a r d s m w R : Nat) (h : a*r ≤ d*s)
    (k : s*m ≤ w*R) : a*r*m ≤ d*w*R := by
  calc
    a*r*m ≤ d*s*m := Nat.mul_le_mul_right m h
    _ = d*(s*m) := Nat.mul_assoc _ _ _
    _ ≤ d*(w*R) := Nat.mul_le_mul_left d k
    _ = d*w*R := (Nat.mul_assoc _ _ _).symm

/-!

**Exercise 15.3 · The easy rank branch.** Prove the same cleared bound when R ≥ s, ar ≤ ds and m ≤ w. Explain why no determinant estimate is needed.

**Solution.** Replace s by R after multiplication by m. Then replace m by w. Commuting the last product gives the second premise of the preceding transfer lemma. The case R ≥ s is covered because the margin never exceeds the full factor w.
-/

theorem arEasy (a r d s m w R : Nat) (h : a*r ≤ d*s)
    (k : s ≤ R) (u : m ≤ w) : a*r*m ≤ d*w*R := by
  apply arTransfer a r d s m w R h
  rw [Nat.mul_comm w]
  exact Nat.mul_le_mul k u

/-!
## Even a vacuous coefficient leaves a positive rank

If Z were zero then on every unit entry of Y the difference Y−G would have absolute value at least one, because every entry of G is an even integer. Adding squares over these entries gives ‖E‖² at least the number of ones in Y, equal to ‖Y‖². This contradicts ε below one. Thus Z is nonzero and every flattening has rank at least one. One may take the larger of one and the displayed lower bound before applying a logarithm.

**Exercise 15.4 · The scalar obstruction.** Show that a unit entry cannot be canceled by an even correction with residual strictly between minus one and one.

**Solution.** The residual is the odd integer one minus twice an integer. It cannot lie in that open interval because the only integer there is zero.
-/

theorem arUnitEntry (z : Int) :
    1-2*z ≤ -1 ∨ 1 ≤ 1-2*z := by
  omega

/-!
# 16. Numerical certificates and a family near equality

A lower bound involving a logarithm and square root can be used without approximating either one on a computer. Try a cut of rank r = 101, the grid exponent b = 2, the congruence exponent q = 4 and relative error ε = 3/5. We seek a guaranteed integer lower bound for R.

## A coarse certificate

Here λ = 16/25 and √λ = 4/5. The number c of Chapter 15 equals log₂(7/4). Since 7/4 is less than two, c is less than one. Using just this information gives

R ≥ (16/25) · 101 · (4−1)/6 = 808/25.

Thus R is at least thirty-three. This exceeds what the trivial nonzero test can detect but is appreciably less than the estimate available when G vanishes. In that case the lower bound would be (16/25) · 101, requiring rank at least sixty-five.

**Exercise 16.1 · The cost of the second error.** Determine the two integer thresholds obtained from the coarse two-error certificate and the norm-only estimate. Compare cleared inequalities, keeping the relative norm bound fixed.

**Solution.** Clear the first denominator by multiplying by 150. The resulting condition is 4848 ≤ 150R, equivalent to 33 ≤ R. For the norm-only estimate multiply by twenty-five. The condition 1616 ≤ 25R is equivalent to 65 ≤ R. The difference thirty-two measures a change in these guarantees, without asserting that rank thirty-three is realizable.
-/

theorem arCoarse (R : Nat) :
    (16*101*3 ≤ 25*6*R ↔ 33 ≤ R) ∧
    (16*101 ≤ 25*R ↔ 65 ≤ R) := by
  omega

/-!
## A better logarithm certificate

For positive integers a,b,u,v, the inequality log₂(a/b) < u/v is equivalent to comparing the integers a raised to v and 2 raised to u times b raised to v. This follows by multiplying by v, using the power rule for logarithms and then monotonicity. To prove c less than five sixths it suffices to compare 7⁶ with 32 times 4⁶. The difference in the required direction is 13423.

**Lemma 16.2 · A rational upper bound.** The integer comparison certifying log₂(7/4) below five sixths holds, with the stated positive slack.

**Proof.** The left power is 117649, the other product 131072. Adding the slack to the first gives the second. All factors are positive, so this certifies the strict logarithmic comparison by the equivalence above.
-/

theorem arLogCertificate :
    (7:Nat)^6 + 13423 = 2^5*4^6 ∧ (7:Nat)^6 < 2^5*4^6 := by
  decide

/-!
We now have a margin of 6q−5 = 19 in the cleared comparison. Using λ = 16/25 gives R at least 30704/900, just above thirty-four. Even a small improvement to a real coefficient can matter at an integer boundary.

**Proposition 16.3 · Certifying thirty-five.** Given the two cleared inequalities 16 times 101 at most 25s and 19s at most 36R, prove R at least thirty-five.

**Proof.** Multiply the first by nineteen and the second by twenty-five. Cancel the intermediate common term by transitivity. The product 900 times thirty-four is 30600, strictly smaller than 30704.
-/

theorem arRefine (s R : Nat) (h : 16*101 ≤ 25*s)
    (k : 19*s ≤ 36*R) : 35 ≤ R := by
  have u := arTransfer 16 101 25 s 19 36 R h
    (by rw [Nat.mul_comm]; exact k)
  omega

/-!
## The threshold for a positive estimate

For q equal to one the coefficient is positive precisely when c is less than one. This is equivalent to ε/√λ less than one, or ε² less than one half. For arbitrary q, put m = 2 raised to q minus one, with the subtraction performed after exponentiation. The corresponding test is

ε²(1+m²) < m².

Indeed c < q is equivalent to ε < m√λ. Both sides are nonnegative so squaring is reversible. Substitute λ = 1−ε² and collect terms. As q grows the allowed interval approaches the full range below one. The denominator budget b affects the magnitude of the positive result, but does not affect this threshold.

**Exercise 16.4 · A sharpness experiment with repeated pairs.** Take a target identity of size 2k. Repeat the rank-one two by two construction of Chapter 10 on each diagonal block, with no other entries. Determine the rank ratio and the squared relative error for M = 2 raised to q and b = q.

**Solution.** The k images are independent because their row supports are disjoint and each block has rank one. Hence R = k. The squared error is k divided by M², compared with target energy 2k. For k positive the relative square is 1/(2M²). The code checks the cleared ratio and the two rank and bit ratios. Letting q grow, λ tends to one and c tends to zero. The lower coefficient λ(q−c)/(2q) approaches one half, which is exactly the rank ratio of the examples.
-/

theorem arPairs (k M q : Nat) :
    2*M^2*k = M^2*(2*k) ∧ 2*k = k+k ∧ q+q = 2*q := by
  constructor
  · ac_rfl
  · omega

/-!
The experiment has another use. It separates the effect of an absolute rank loss from the loss in log rank. Halving a huge rank costs a single bit on the logarithmic scale. For tensor powers the natural rate is a logarithmic quantity divided by the number of copies. A fixed multiplicative rank guarantee can therefore be enough for an exact result on rates.
-/

/-!
# 17. Many copies and a uniform loss in bits

Fix one target Y, its station set and a cut of rank r. Form n independent copies and group all coordinates at the same station. The new crossing labels have r to the power n possible assignments. Thus the new rank at that cut is r to the power n. Let Zₙ be an approximation in the two-error model, with parameters bₙ,qₙ,εₙ allowed to depend on n. Its rank at the chosen cut is Rₙ.

## Two different scales of convergence

If εₙ tends to zero and bₙ/qₙ tends to zero, then λₙ tends to one and cₙ tends to zero by continuity. Since qₙ is at least one, the coefficient

λₙ (1−cₙ/qₙ)/(1+bₙ/qₙ)

tends to one. Hence for any fixed positive tolerance η the approximate ranks eventually exceed (1−η) times the exact ranks on every cut. The same starting index works for all cuts because the coefficient depends only on the error parameters. This is a lower estimate. An approximation can have much larger rank than its target, so an assertion of convergence of the rank ratio to one would need a separate upper bound.

Now suppose instead that εₙ is always at most one half and bₙ is at most qₙ. Then λₙ ≥ 3/4. The ratio εₙ/√λₙ is at most 1/√3, less than 3/5 since 25 < 27. Thus cₙ is less than log₂(8/5), which is less than 3/4 by raising to the fourth power. It follows that qₙ−cₙ is at least qₙ/4 and qₙ+bₙ is at most 2qₙ. We obtain a uniform rank coefficient of 3/32. Even the weaker coefficient 1/16 gives

log₂ Rₙ ≥ n log₂ r − 4.

After division by n the fixed loss tends to zero. Thus one can retain the exact lower exponential rate despite a fixed error allowance and a large relative loss in raw rank.

**Lemma 17.1 · Check the two rational comparisons.** Verify the integer inequalities used to bound 1/√3 by 3/5 and log₂(8/5) by 3/4.

**Proof.** In the first comparison square both positive sides and clear denominators, giving 25 < 27. In the second comparison the fourth powers reduce to 4096 < 5000.
-/

theorem arUniformLog :
    (5:Nat)^2 < 3*3^2 ∧ (8:Nat)^4 < 2^3*5^4 := by
  decide

/-!

**Proposition 17.2 · A common four-bit allowance.** For natural b,q with b ≤ q and q positive, the cleared comparison 3r(4q−3) ≤ 16(q+b)R implies r ≤ 16R.

**Proof.** The margin 4q−3 is at least q. Hence 3rq ≤ 16(2q)R. In particular 2rq ≤ 32qR. Cancel the positive factor 2q to obtain the claim. Here r may stand for the whole n-copy rank.
-/

theorem arFourBits (r R q b : Nat) (h : b ≤ q) (k : 0 < q)
    (e : 3*r*(4*q-3) ≤ 16*(q+b)*R) : r ≤ 16*R := by
  have u : 2*r*q ≤ 3*r*(4*q-3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have t : 16*(q+b)*R ≤ 16*(2*q)*R :=
    Nat.mul_le_mul_right R (Nat.mul_le_mul_left 16 (by omega))
  have w := Nat.le_trans u (Nat.le_trans e t)
  rw [show 2*r*q = (2*q)*r by ac_rfl,
    show 16*(2*q)*R = (2*q)*(16*R) by ac_rfl] at w
  exact Nat.le_of_mul_le_mul_left w (by omega)

/-!

**Exercise 17.3 · Losing copies rather than bits.** Suppose the basic crossing index has size two. If 2 raised to n is at most sixteen times R and n is at least four, show that R is at least 2 raised to n−4.

**Solution.** Write n as four plus n−4 and use the power law to split off sixteen. Cancel it from the two sides. When n is smaller than four the logarithmic lower bound can be negative and the nonzero argument of Chapter 15 is more informative.
-/

theorem arFourCopies (n R : Nat) (h : 4 ≤ n)
    (e : 2^n ≤ 16*R) : 2^(n-4) ≤ R := by
  have p : 16*2^(n-4) = (2:Nat)^n := by
    change 2^4*2^(n-4) = 2^n
    rw [← Nat.pow_add, Nat.add_sub_of_le h]
  rw [← p] at e
  exact Nat.le_of_mul_le_mul_left e (by decide)

/-!
## Integrating the uniform bound

Return to the planar cut integral of Chapter 7. Write μ for its nonnegative measure on nontrivial cuts, with the same normalization. Its total mass is the width of the whole station set. Indeed a single binary label shared by every station has log rank one at every such cut, and its integrated value is that width. Multiply the four-bit inequality by the cut weights and sum. The result for Zₙ is at least n times the target integral minus four times the total width. The one-station case has no nontrivial cuts and both integrals are zero.

**Exercise 17.4 · What a uniform loss integrates to.** In integer units let weights a and b be given on two cuts. Suppose the target readings x and y are at most the achieved readings u and v plus the same loss k. Show that the total loss is at most k times the sum of the weights.

**Solution.** Multiply each bound by its nonnegative weight and add. Distribute the two products and collect the terms containing k. Repeated addition proves the same statement for any finite list.
-/

theorem arWeight (a b x y u v k : Nat) (h : x ≤ u+k)
    (j : y ≤ v+k) : a*x+b*y ≤ a*u+b*v+(a+b)*k := by
  have p := Nat.mul_le_mul_left a h
  have t := Nat.mul_le_mul_left b j
  rw [Nat.mul_add] at p t
  rw [Nat.add_mul]
  omega

/-!
## When the denominator grows faster

The four-bit example is one sufficient regime. More generally let the positive rank coefficients be ρₙ. Any bound ρₙ ≥ 2 raised to −hₙ with hₙ/n tending to zero still gives the same lower exponential rate, by dividing the log rank inequality by n. For example suppose εₙ tends to zero, qₙ is one and bₙ = n². The numerator λₙ(1−cₙ) eventually exceeds one half. Thus ρₙ ≥ 1/(2+2n²), whose logarithmic loss grows only on the order of log n. The denominator-bit budget itself can therefore exceed the number of copies by a large factor in this cut argument. This observation makes no claim about sums or other tensor measurements.

This handles the cost of a single approximating tensor at all cuts simultaneously. A different question appears when the approximant is given as a sum of many structured tensors. For each cut the log rank of a sum of two tensors costs at most one bit beyond the larger log rank. But the winning summand can change with the cut, as Chapter 8 showed. Taking an integral after that choice can cost much more than taking the larger of the separate integrals. A new kind of tensor measurement is needed to obtain a useful bound for sums. The next chapters turn to spectral points.
-/

/-!
# 18. A price before taking logarithms

At a particular cut, matrix rank respects two different operations. A product gives the product of the ranks. A direct sum with separate blocks on both sides gives their sum. Taking a logarithm turns the first rule into an additive cost. It also turns the second into a useful estimate for a sum of approximants. Chapter 8 showed the difficulty with using a different cut for each summand. We now seek a price with both rules in which the placement has already been taken into account.

**Figure 18 · The order of operations.** A spectral point turns a tensor product into multiplication of values. A logarithm converts that product into addition.

## The axioms at a fixed list of stations

Fix a finite set S of at least two distinct stations. Work over the complex numbers. Use X ≤ Y for the possibility of obtaining X by a tensor restriction of Y. Two tensors are equivalent for our purposes if each is a restriction of the other. Regrouping sites within a local vector space or changing a local basis invertibly leaves the equivalence class unchanged.

An ordinary spectral point φ assigns nonnegative real numbers to tensors on S. It takes zero to zero and a nonzero simple tensor to one. It is monotone under restriction. On products grouped by station it is multiplicative, and on direct sums made with separate blocks at every station it is additive. Thus it is a monotone homomorphism for these two operations. An ordinary sum of tensors in the same space is a different operation. We will derive its inequality.

A cut with two nonempty sides gives a spectral point by flattening rank. For block additivity, the spaces on either side of a grouped cut may contain tensors with inconsistent block choices at different stations. Their rows or columns are entirely zero. Removing them gives a block diagonal matrix. The restriction law follows by multiplying the matrix on the left and the right by the grouped linear maps. This argument fails for the trivial cut. There every nonzero tensor has rank one, including a sum of two nonzero direct blocks.

## Immediate bounds

The full shared label D(S,r) is a direct sum of r unit tensors, hence has value r. If X is a sum of r pure tensors, select the local vectors of the jth summand as the images of the jth basis vectors at the stations. This gives X as a restriction of D(S,r). Conversely such a restriction produces a sum of r pure tensors. The least possible r is the tensor rank. For nonzero X one can select a nonzero coordinate by local linear forms and rescale one output to produce the scalar one. Therefore every spectral value lies between one and tensor rank.

The checked model keeps nonnegative integer outputs. This includes the cut examples. General spectral points need real outputs. The proofs in this chapter use only operations and order, so it is useful to isolate the same deductions in the integer case.
-/

structure SpPrice (T : Type) where
  below : T → T → Prop
  unit : T
  zero : T
  blocks : T → T → T
  prod : T → T → T
  price : T → Nat
  oneLaw : price unit = 1
  zeroLaw : price zero = 0
  lower : ∀ x y, below x y → price x ≤ price y
  plus : ∀ x y, price (blocks x y) = price x + price y
  times : ∀ x y, price (prod x y) = price x * price y

def spCopies {T : Type} (p : SpPrice T) (x : T) : Nat → T
  | 0 => p.zero
  | n+1 => p.blocks (spCopies p x n) x

/-!

**Proposition 18.1 · Repeated blocks.** The value of n direct copies of x is n times the value of x, with the empty direct sum assigned value zero.

**Proof.** Use the zero rule at n equal to zero. Adding the next block adds the value of x to the accumulated price. This is the recursion for multiplication by the successor.
-/

theorem spCopiesPrice {T : Type} (p : SpPrice T) (x : T)
    (n : Nat) : p.price (spCopies p x n) = n*p.price x := by
  induction n with
  | zero => simp [spCopies,p.zeroLaw]
  | succ n ih => rw [spCopies,p.plus,ih,Nat.succ_mul]

/-!

**Lemma 18.2 · Rank bounds in the model.** If the unit is below x and x is below r copies of the unit, the value of x lies between one and r.

**Proof.** Apply monotonicity to each comparison. Evaluate the two endpoints by normalization and the repeated-block formula.
-/

theorem spRankBounds {T : Type} (p : SpPrice T) (x : T)
    (r : Nat) (l : p.below p.unit x)
    (u : p.below x (spCopies p p.unit r)) :
    1 ≤ p.price x ∧ p.price x ≤ r := by
  constructor
  · simpa only [p.oneLaw] using p.lower _ _ l
  · simpa only [spCopiesPrice,p.oneLaw,Nat.mul_one] using
      p.lower _ _ u

/-!

**Exercise 18.3 · Invariance without a basis.** Prove that two opposite restrictions force equal prices. Does this use the product or direct sum axioms?

**Solution.** Monotonicity gives inequalities in both directions. Antisymmetry in the target gives equality even if the source comparison is only a preorder. Neither operation on tensors enters.
-/

theorem spMutual {T : Type} (p : SpPrice T) (x y : T)
    (h : p.below x y) (k : p.below y x) :
    p.price x = p.price y := by
  exact Nat.le_antisymm (p.lower _ _ h) (p.lower _ _ k)

/-!

**Exercise 18.4 · The trivial cut fails.** At a normalized unit the sum of two unit blocks cannot have value one. Show also that a product with the unit leaves the price fixed.

**Solution.** The direct sum price is one plus one. The product price is the original number times one. A functional constantly one on nonzero tensors would fail the first condition.
-/

theorem spUnitTest {T : Type} (p : SpPrice T) (x : T) :
    p.price (p.blocks p.unit p.unit) ≠ 1 ∧
    p.price (p.prod x p.unit) = p.price x := by
  simp [p.plus,p.times,p.oneLaw]

/-!
# 19. How the station set sets the scale

Let a be positive. A spectral functional of scale a on S takes the value H(X) = a log₂ φ(X) on nonzero tensors and minus infinity on zero. By the rank bounds these finite values are nonnegative. Products now add and the full shared bit has value a. For a partial shared label D(I,d), the scale of its cost can be different.

## From bits to arbitrary alphabets

Put δ(I) = H(D(I,2)) for each nonempty subset I. Regrouping two independent labels on the same stations gives a label whose alphabet size is the product of their sizes. A smaller label is a restriction of a larger one, by projecting to the first coordinates. Thus the price h(d) of a label on I is nondecreasing for positive integers d and satisfies h(de) = h(d) + h(e).

For a positive integer n set k equal to the floor of n log₂ d. The integer d to the nth power lies between the kth and the next consecutive powers of two. Applying h gives

k δ(I) ≤ n h(d) ≤ (k + 1) δ(I).

Divide by n. The outer values converge to the same real number, giving h(d) = δ(I) log₂ d. This argument includes δ(I) equal to zero. It did not use continuity of a function on real alphabets. There were only integer labels at each comparison.

Here is the comparison before taking logarithms. Use any natural-valued monotone multiplicative function f with f(1) equal to one. For the application f(d) would be the unlogged spectral price, which can also be real. The checked identities exhibit the ordered product argument.
-/

structure SpAlphabet where
  f : Nat → Nat
  one : f 1 = 1
  mul : ∀ a b, f (a*b) = f a * f b
  mono : ∀ a b, a ≤ b → f a ≤ f b

/-!

**Lemma 19.1 · Product powers.** For the alphabet model the price of d to the nth power is the nth power of the price.

**Proof.** At exponent zero both sides equal one. To pass to the successor expand the power as the previous power times d and apply the product rule.
-/

theorem spAlphabetPower (p : SpAlphabet) (d n : Nat) :
    p.f (d^n) = (p.f d)^n := by
  induction n with
  | zero => simp [p.one]
  | succ n ih => rw [Nat.pow_succ,p.mul,ih,Nat.pow_succ]

/-!

**Proposition 19.2 · The dyadic sandwich.** If d to the nth power lies between two specified consecutive powers of two, the corresponding unlogged prices obey the power inequalities with bases f(d) and f(2).

**Proof.** Apply monotonicity to both bounds. Replace the value on each power by the power of the value. A weak upper bound is all that survives if the price is constant on several alphabets.
-/

theorem spSandwich (p : SpAlphabet) (d n k : Nat)
    (l : 2^k ≤ d^n) (r : d^n < 2^(k+1)) :
    (p.f 2)^k ≤ (p.f d)^n ∧ (p.f d)^n ≤ (p.f 2)^(k+1) := by
  simpa only [spAlphabetPower] using
    And.intro (p.mono _ _ l) (p.mono _ _ (Nat.le_of_lt r))

/-!

**Exercise 19.3 · Zero cost of a bit.** Under the preceding sandwich assumptions, if f(2) equals one, determine the nth power of f(d).

**Solution.** The two powers of f(2) in the sandwich both reduce to one. The middle term is trapped between equal endpoints.
-/

theorem spFreeAlphabet (p : SpAlphabet) (d n k : Nat)
    (l : 2^k ≤ d^n) (r : d^n < 2^(k+1)) (h : p.f 2 = 1) :
    (p.f d)^n = 1 := by
  have a := spSandwich p d n k l r
  simp only [h,Nat.one_pow] at a
  exact Nat.le_antisymm a.2 a.1

/-!
## One functional on every placement

A compatible planar system specifies H at each nonempty finite set of points. A binary wire has its Euclidean length as price. Adjoining or deleting trivial one-dimensional factors preserves H. A tensor concentrated at one point has value zero when nonzero and minus infinity when zero. At a set S of positive diameter the prescribed scale is Δ(S), the half perimeter from Chapter 6. We use the whole-plane spectral theorem in the source paper. Such systems exist and, in the family under consideration, δ(I) equals Δ(I) at every nonempty finite I. The compatibility requirement relates evaluations on different sets, even though the spectral points themselves have different normalizations.

Indeed for a nonzero V on I with positive diameter, denote by V extended the same tensor with trivial factors on S outside I. Then

Δ(S) log₂ φ on S of V extended = Δ(I) log₂ φ on I of V.

Exponentiating divides the exponent by the outer scale. For a unit segment inside a unit equilateral triangle the exponent ratio is two thirds. The unlogged price of an extended wire of dimension eight is therefore four, while the original price on the segment was eight. Both give three after taking the correctly scaled logarithm.

**Exercise 19.4 · Check the cube.** Express this last change of unlogged price without fractional powers by cubing the predicted outer price and squaring the original price. Show that leaving the price unchanged fails this test.

**Solution.** Four cubed and eight squared both equal sixty-four. Eight cubed is larger. The distinction comes entirely from changing the scale associated with the whole output set.
-/

theorem spOuterScale :
    (4:Nat)^3 = 8^2 ∧ (8:Nat)^3 ≠ 8^2 := by
  decide

/-!
# 20. Moving a factor across the plane

Suppose a tensor has two indices at the same station. We want to move one of them, of dimension d, to another station while leaving all other indices at their original positions. What price increase can this cause? Treat both stations as present before and after, inserting trivial factors wherever needed.

**Figure 20 · Transport one end.** The change of weight from moving a terminal is controlled by the distance moved, multiplied by the bit length of its local space.

## One wire suffices

Take the tensor product with a wire of dimension d between the old and new positions. At the old position contract the moving index against the local wire end using the pairing that is one on matching basis labels and zero otherwise. At the new position retain the other wire end as the moved index. For a fixed input label i the sum over wire labels has just one surviving term, the one indexed by i. Thus the new tensor is a restriction of the old tensor times this wire. This argument permits arbitrary coupling between the moving index and every other local index before the move.

In the following lookup model a basis label a is supplied to a test g. We write the full sum over a finite list with no repeated labels, represented by a head not occurring in the tail at each step. This makes explicit where a repeated wire label would change the coefficient.
-/

def spSelect {A : Type} [DecidableEq A] (a : A) (g : A → Int)
    (xs : List A) := (xs.map (fun b => if a=b then g b else 0)).sum

/-!

**Lemma 20.1 · An absent label.** If a does not occur in the list, its matching sum is zero.

**Proof.** The empty list contributes zero. For a nonempty list the head differs from a and the tail omits a. Remove the zero head contribution and apply induction to the tail.
-/

theorem spAbsent {A : Type} [DecidableEq A] (a : A) (g : A → Int)
    (xs : List A) (h : a ∉ xs) : spSelect a g xs = 0 := by
  unfold spSelect
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    simp [h.1,ih h.2]

/-!

**Proposition 20.2 · Recovering the coefficient.** On a list without repetitions that contains a the matching sum is exactly g(a).

**Proof.** If the head equals a, its contribution is g(a) and the tail contributes zero by absence. If the head differs, the match belongs to the tail and the head contributes zero. Apply induction there.
-/

theorem spRecover {A : Type} [DecidableEq A] (a : A) (g : A → Int)
    (xs : List A) (h : xs.Nodup) (k : a ∈ xs) :
    spSelect a g xs = g a := by
  induction xs with
  | nil => cases k
  | cons x xs ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    by_cases e : a = x
    · subst x
      have t := spAbsent a g xs u
      unfold spSelect at *
      simp [t]
    · have q := ih v ((List.mem_cons.mp k).resolve_left e)
      unfold spSelect at *
      simp [e,q]

/-!
## Reversibility gives a distance estimate

Fix any of the compatible systems of Chapter 19. Write H₀ and H₁ for its values on a nonzero tensor before and after moving an index. The wire construction gives

H₁ ≤ H₀ + distance times log₂ d.

Moving back gives the other inequality. These two bounds imply an estimate on the absolute change. For several indices move them one at a time. At each step the unused indices are spectators. Adding the estimates yields a weighted sum of the traveled distances with weights the binary logarithms of the index dimensions. This proves continuity in the placement, with a modulus independent of which compatible system was chosen. It also explains why we can let an auxiliary station approach an output station and then group the factors there.

For a finite integer model allow the two directions to have different nonnegative costs. The next inequalities record exactly what is used before taking absolute values.
-/

def SpMove (x y u v : Int) := y ≤ x+u ∧ x ≤ y+v

/-!

**Exercise 20.3 · Concatenating moves.** Given a move from x to y and one from y to z with separate costs in the two directions, show that the forward costs add and the backward costs add.

**Solution.** In the upper bound on z substitute the upper bound on y obtained from x. To return, substitute the upper bound on y from z into the upper bound on x. The backward costs occur in the reverse order.
-/

theorem spJoinMoves (x y z a b c d : Int) (h : SpMove x y a b)
    (k : SpMove y z c d) : SpMove x z (a+c) (d+b) := by
  unfold SpMove at *
  omega

/-!

**Exercise 20.4 · How much separation survives?** Two nonzero tensors have prices x and y with x strictly greater than y. They move independently with symmetric costs a and b. Give a condition on the old gap ensuring that the new order remains strict. Show that equality in this condition could allow a tie.

**Solution.** In the least favorable case x drops by a while y rises by b. An old gap greater than a plus b remains positive. For equality, take x equal to two and y equal to zero, move both to one and allow unit costs.
-/

theorem spStableGap (x y u v a b : Int) (h : SpMove x u a a)
    (k : SpMove y v b b) (l : a+b < x-y) :
    v < u ∧ (SpMove 2 1 1 1 ∧ SpMove 0 1 1 1) := by
  unfold SpMove at *
  omega

/-!
# 21. Merging separate blocks

Suppose Z is an ordinary sum of m tensors Aⱼ with the same output spaces at S. For each j we have a separate production method, perhaps using auxiliary points particular to that method. We want an upper bound on H(Z) in terms of the costs of the methods. There is no axiom of additivity for this ordinary sum.

## First separate the output spaces

At each output station replace the local space V by the direct sum of m copies of V, placing the jth method in the jth copy. Take the direct sum of the tensors using those injections. On all local block sums choose the linear map to V that is the identity on each copy. The product of these maps sends the jth injected tensor to Aⱼ. Linearity sends the direct sum to Z.

This construction must be performed after arriving at common output spaces. If an auxiliary station has been discarded by local maps leaving only a scalar factor, delete its trivial factor before summing. Compatibility preserves H at that step. Retaining every auxiliary station as a new direct sum of blocks would give the wrong scale for the overhead. For instance an auxiliary point very far away could make the convex hull perimeter arbitrarily large even if no output wire ends there.

Here is the underlying operation on coordinate labels. A local injection associates a block name to a basis index. Merging forgets that name. A term of the direct sum has the same block name in all slots.
-/

def spBlock {J A : Type} (j : J) (xs : List A) :=
  xs.map (fun x => (j,x))

/-!

**Lemma 21.1 · Removing the tags.** Projecting every entry of an injected list onto its original coordinate recovers the list, regardless of its length.

**Proof.** On the empty list this holds by construction. On a nonempty list projection removes the tag on the first coordinate, and induction removes all remaining tags.
-/

theorem spMerge {J A : Type} (j : J) (xs : List A) :
    (spBlock j xs).map Prod.snd = xs := by
  unfold spBlock
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [ih]

/-!
## From a direct sum to an ordinary sum

Assume Δ(S) = a is positive. Write pⱼ = φ(Aⱼ). Monotonicity of φ under the merge map and additivity on blocks imply

φ(Z) ≤ Σ pⱼ ≤ m max pⱼ.

For nonzero Z at least one summand is nonzero. Taking logarithms, multiplying by a and using m positive gives

H(Z) ≤ max H(Aⱼ) + a log₂ m.

For Z zero the left side is minus infinity and the statement holds in the extended order. At a singleton station the assertion follows directly because every nonzero tensor has value zero. No division by a zero scale is required. For unequal costs a better estimate is often obtained by summing the individual exponentials before taking a logarithm.

The two checked inequalities use a list of natural-valued prices with an explicit common upper bound. They capture the step of the argument before logarithms.
-/

def SpCeiling (xs : List Nat) (u : Nat) :=
  ∀ x, x ∈ xs → x ≤ u

/-!

**Proposition 21.2 · A uniform bill.** The sum of a list of prices bounded by u is at most its length times u.

**Proof.** Remove the first element. The remaining list still satisfies the bound. Add at most u to its induction estimate and use the successor formula for multiplication.
-/

theorem spCeilingSum (xs : List Nat) (u : Nat)
    (h : SpCeiling xs u) : xs.sum ≤ xs.length*u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y k => h y (List.mem_cons_of_mem x k))
    rw [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-!

**Exercise 21.3 · One expensive method.** A first method costs p in unlogged units. Each other price is at most u. Compare keeping the first price separate with charging every term the price p when u is at most p.

**Solution.** The tail costs at most its length times u. Replace u by p in that upper bound to see the loss from a uniform bill. This comparison applies to unlogged quantities, before multiplying a logarithm by the geometric scale.
-/

theorem spTwoTiers (xs : List Nat) (p u : Nat)
    (h : SpCeiling xs u) (k : u ≤ p) :
    (p::xs).sum ≤ p+xs.length*u ∧
    p+xs.length*u ≤ (p::xs).length*p := by
  have a := spCeilingSum xs u h
  have b := Nat.mul_le_mul_left xs.length k
  rw [List.sum_cons,List.length_cons,Nat.succ_mul]
  omega

/-!
## Can the logarithmic loss be removed?

At every output point use an m-dimensional local space. For j between one and m take the pure tensor of the jth basis vectors as the jth summand. Each summand has price zero after taking logarithms. The sum is D(S,m), of price a log₂ m. Thus an inequality for arbitrary ordinary sums with only the largest summand price must allow the full logarithmic overhead.

**Exercise 21.4 · An exact model of equality.** In the repeated-block model take m copies of the unit. Show that every upper bound on their total price must be at least m. Is a multiplicative factor smaller than m always possible when each price is one?

**Solution.** The repeated-block formula gives exactly m after normalization, so every upper bound dominates m. The disjoint pure basis vectors above realize this case even when the final operation is an ordinary sum.
-/

theorem spSharp (p : SpPrice T) (m b : Nat)
    (h : p.price (spCopies p p.unit m) ≤ b) : m ≤ b := by
  simpa only [spCopiesPrice,p.oneLaw,Nat.mul_one] using h

/-!
# 22. A supremum over compatible systems

Write P(X) for the supremum of H(X) over all the compatible complex systems on the whole plane described in Chapter 19, at the given placement of X. These systems form a nonempty class by the geometric theorem. For a fixed nonzero X the rank bound gives the common finite upper bound Δ(S) log₂ rank(X). We use P(0) equal to minus infinity. The order property that we need is simple. To prove P(X) ≤ c it is enough to prove H(X) ≤ c for every allowed system. To prove a lower bound by testing systems one needs a witness, or a family of witnesses approaching the proposed bound.

The quantifier on the whole plane is important. One may define many spectral points on a fixed finite set, including each flattening rank. An isolated spectral point may assign zero logarithmic cost to a wire of positive Euclidean length on one side of its cut. It cannot then be the prescribed restriction of an allowed whole-plane system. Conversely an arbitrary system cannot be assumed to have any symmetry beyond what has been imposed. We do not require each H to be homogeneous under dilation of placements.

## Operations that survive taking the supremum

Every restriction X ≤ Y gives P(X) ≤ P(Y) by pointwise monotonicity. For nonzero X and Y a single H evaluates their product by addition. Bounding each term by its own supremum gives

P(X times Y) ≤ P(X) + P(Y).

Equality holds if one factor has the same value across all systems. Indeed adding a fixed finite number commutes with the supremum. In particular multiplying by a product of shared indices Y adds exactly w(Y). Also P of the nth tensor power of X is nP(X) for n positive, because the same functional evaluates all copies. This holds without choosing a maximizing system.

At the level of abstract price tables, least upper bounds can be encoded by a pair of conditions. We use integers to keep both the bound and its minimality visible. The argument for a translation of the supremum works unchanged on the real line.
-/

structure SpSup {J : Type} (f : J → Int) (u : Int) : Prop where
  up : ∀ j, f j ≤ u
  least : ∀ b, (∀ j, f j ≤ b) → u ≤ b

/-!

**Lemma 22.1 · A constant translation.** If u is the least upper bound of f, then u plus c is the least upper bound of the function j sent to f(j) plus c.

**Proof.** Add c to each inequality giving the upper bound. For minimality take any other upper bound b and subtract c from it. The resulting number bounds f and hence dominates u. Add c back.
-/

theorem spTranslate {J : Type} (f : J → Int) (u c : Int)
    (h : SpSup f u) : SpSup (fun j => f j+c) (u+c) := by
  constructor
  · intro j
    have a := h.up j
    omega
  · intro b k
    have a := h.least (b-c) (by
      intro j
      have e := k j
      omega)
    omega

/-!

**Proposition 22.2 · The price of a product.** Suppose f and g have respective least upper bounds u and v, and the pointwise sum has least upper bound w. Then w is at most u plus v.

**Proof.** At each index add the two upper bounds. This makes u plus v an upper bound for the pointwise sum. Invoke minimality of w.
-/

theorem spSubadditive {J : Type} (f g : J → Int) (u v w : Int)
    (a : SpSup f u) (b : SpSup g v)
    (h : SpSup (fun j => f j+g j) w) : w ≤ u+v := by
  apply h.least
  intro j
  have l := a.up j
  have k := b.up j
  omega

/-!

**Exercise 22.3 · Two incompatible witnesses.** On two indices give f the values 0 and 3 and g the values 3 and 0. Compare the maximum of the pointwise sum with the sum of the maxima. What conclusion about planar systems is warranted?

**Solution.** Both pointwise sums equal three, while the separate maxima total six. Hence the rules of suprema alone cannot improve the preceding inequality to equality. The two rows are abstract data. Realizing them by compatible systems on actual tensors would require an additional construction.
-/

theorem spSeparate :
    max ((0:Int)+3) (3+0) < max (0:Int) 3 + max (3:Int) 0 := by
  decide

/-!
## A common bound for all witnesses

Suppose Z is a sum of m restrictions of products of wires. Every system evaluates a particular wire product by its weighted length. Let L be the largest such length in the presentation. The previous chapter gives H(Z) ≤ L + Δ(S) log₂ m for each H. The right side is independent of H, so the same inequality holds for P(Z). There is no need to select the maximizing system for the sum or for an individual summand.

**Exercise 22.4 · A uniform allowance.** Suppose the price in every system is bounded by a fixed allowance c plus the price of a selected summand, where the selection may depend on the system. All summands are uniformly bounded by L. Prove the least upper bound is at most L plus c.

**Solution.** Use the uniform estimate on the selected summand at each individual index. Then L plus c is an upper bound independently of the selection. Apply minimality.
-/

theorem spAnyWitness {J K : Type} (f : J → Int) (g : J → K → Int)
    (u L c : Int) (a : SpSup f u)
    (b : ∀ j, ∃ k, f j ≤ g j k+c)
    (h : ∀ j k, g j k ≤ L) : u ≤ L+c := by
  apply a.least
  intro j
  obtain ⟨k,q⟩ := b j
  have l := h j k
  omega

/-!
# 23. Three full ranks and a cheap presentation

The next example from the source paper sets a trap for any method that reads only flattening ranks. Place three stations at the corners of an equilateral triangle of side one. At each station use a d-dimensional space with basis indexed by a distinguished symbol zero and d minus one ordinary labels. Assume d at least two. Work first with arbitrary ordinary labels so that the count and the incidence pattern are separate issues.

Let Y be the shared d-valued diagonal at the three vertices. Construct U by the following rule. For each ordinary label j, include once each of the three pure basis tensors with triples

(0,j,j),    (j,0,j),    (j,j,0).

Every other coefficient is zero. For d at least three this is the little Coppersmith–Winograd example in the notation of the source. We will compare its ranks, a small supply of wires and the corresponding whole-plane upper bound.

## Why no cut separates the two tensors

Flatten at the first station. The row zero has a one in every column (j,j) with j ordinary. The row i for an ordinary i has a one at (0,i) and (i,0). No two rows have a common nonzero column. Every row is nonzero. A linear combination of the rows that vanishes must have zero coefficient for each row by inspection of a column supporting that row alone. Thus the rank is d. Permuting the stations preserves the support pattern, so the same rank occurs at each nontrivial cut. For Y this follows from its diagonal form. In particular the integrated cut prices C agree.

Use the type of optional labels to represent the distinguished symbol by none and each ordinary label by some j. Decode a column to the unique possible row. A second option layer distinguishes a column that is never used from a column carrying the distinguished row.
-/

def spDecode {J : Type} [DecidableEq J] :
    Option J × Option J → Option (Option J)
  | (none,none) => none
  | (none,some j) => some (some j)
  | (some j,none) => some (some j)
  | (some i,some j) => if i=j then some none else none

def SpSupport {J : Type} (x : Option J) (c : Option J × Option J) :=
  ∃ j : J, (x,c) = (none,some j,some j) ∨
    (x,c) = (some j,none,some j) ∨ (x,c) = (some j,some j,none)

/-!

**Lemma 23.1 · Reading a nonzero column.** Whenever a row and column belong to the indicated support, decoding the column gives that row.

**Proof.** Inspect the three possible placements of the distinguished symbol. Two matching ordinary labels give the distinguished row, while a single ordinary label identifies the ordinary row directly.
-/

theorem spDecodeHit {J : Type} [DecidableEq J]
    (x : Option J) (c : Option J × Option J)
    (h : SpSupport x c) : spDecode c = some x := by
  obtain ⟨j,h|h|h⟩ := h <;>
    simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl,rfl⟩ := h <;> simp [spDecode]

/-!

**Exercise 23.2 · One column in every row.** Given a chosen ordinary label j, produce a supporting column for any specified row. Explain why requiring such a j matters.

**Solution.** At the distinguished row choose the column (j,j). At an ordinary row i choose (0,i). With no ordinary labels every support clause would lack a witness and the entire array would vanish.
-/

theorem spRowHit {J : Type} (j : J) (x : Option J) :
    ∃ c, SpSupport x c := by
  cases x with
  | none => exact ⟨(some j,some j),j,Or.inl rfl⟩
  | some i => exact ⟨(none,some i),i,Or.inr (Or.inl rfl)⟩

/-!

**Proposition 23.3 · Disjoint supports.** If the same column is supported in two rows then those rows agree.

**Proof.** Decoding the common column gives both row indices inside the same constructor. Cancel that constructor.
-/

theorem spDisjoint {J : Type} [DecidableEq J]
    (x y : Option J) (c : Option J × Option J)
    (h : SpSupport x c) (k : SpSupport y c) : x = y := by
  exact Option.some.inj ((spDecodeHit x c h).symm.trans
    (spDecodeHit y c k))

/-!
## The spectral separation

Each of the three families of triples is a wire of dimension d minus one, with a fixed vector at the unused vertex. A local map can put the wire coordinates into the ordinary slots there and the unused scalar into the distinguished slot at the remaining vertex. The uniform sum bound and Δ(S) equal to three halves give

P(U) ≤ log₂(d−1) + (3/2) log₂ 3.

By contrast P(Y) = (3/2) log₂ d. Replacing log₂(d−1) by the larger log₂ d already shows that the gap is greater than one half log₂ d minus three halves log₂ 3. Thus the gap grows without bound. No two-sided estimate depending only on the cut ranks could recover every P value up to a fixed additive error. This conclusion uses an upper bound on U and the prescribed value on Y. We have not computed the exact value on U.

**Exercise 23.4 · A strict separation certificate.** Double the two prices and exponentiate the base-two expressions. Check the resulting comparison at d equal to 32 and prove it holds for every d at least 27.

**Solution.** Compare 27(d−1)² with d cubed. For positive d, (d−1)² is strictly smaller than d squared. Multiply by 27 and use 27 at most d. The result also applies at 32.
-/

theorem spTriangleGap (d : Nat) (h : 27 ≤ d) :
    27*(d-1)^2 < d^3 ∧ 27*(32-1)^2 < (32:Nat)^3 := by
  constructor
  · have a : (d-1)^2 < d^2 := by
      rw [Nat.pow_two,Nat.pow_two]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have b := Nat.mul_lt_mul_of_pos_left a (by decide : 0 < 27)
    have c := Nat.mul_le_mul_right (d^2) h
    rw [Nat.pow_succ d 2, Nat.mul_comm (d^2) d]
    exact Nat.lt_of_lt_of_le b c
  · decide

/-!
# 24. The planar theorem with two errors

We are ready to use the whole-plane stability theorem. The previous price calculations explain how it applies to a sum of networks. They do not establish the theorem itself. In particular the matrix estimates of Chapters 10–17 can be run at individual cuts, but applying them one cut at a time would retain the changing maximizer of Chapter 8.

**Figure 24 · Stability at a fixed placement.** The geometry of the supports determines the target weight. The common tensor shape and arithmetic accuracies enter the loss.

## Hypotheses and normalization

Use the result titled Planar spectral functionals and the two-error bound in the source preprint Arithmetic tensor geometry. Here is its stability statement in the notation of this book. Fix a nonempty finite placement S in the Euclidean plane and a product Y of shared indices on nonempty subsets. Let D count all entries of Y in the specified tensor shape, including the entries equal to zero. Write R for the diameter of S and a = Δ(S) for its half perimeter. Use the pointwise supremum P of compatible ordinary complex systems on the whole plane.

Suppose Y = Z + G + E in the specified product bases. Entries of Z lie in two to the power minus b times the integers, with b a nonnegative integer. Entries of G are integer multiples of two to the power q, with q a positive integer. Let ε be the Frobenius norm of E divided by the Frobenius norm of Y. Set

α = log₂(1 + 3ε),    β = b/(b+q),    t = α + β.

When t is strictly less than one, the theorem gives

(1 − t)(w(Y) − P(Z)) ≤ t R log₂ D + a log₂ 3.

We take this inequality as an external input. All constants, the entry count and the logarithm base are part of it. The source denotes the Euclidean error by a different letter. The lattice assumptions imply that E also has entries in the dyadic lattice with denominator bound b, because Y is integral in the chosen basis.

One can check directly that Z cannot be zero in the stated range. If Z vanished, every nonzero entry of Y would differ from the corresponding multiple of two to the q by at least one. The product Y has only zero and one entries, so the relative error would be at least one. But t less than one implies α less than one, hence ε less than one third.

## Clearing the denominator

Write B = R log₂ D and C = a log₂ 3. The possible saving s = w(Y) − P(Z) is at most (tB + C)/(1−t). A negative saving already meets this upper bound. The theorem becomes informative when the upper bound is small compared with the target. It need not be informative merely because t is admissible.

To isolate the exact arithmetic, take t = p/r with r positive and p smaller than r. Work with integer representations of a saving s and the constants after a common choice of units. Irrational geometric inputs in an application can be bounded conservatively before this discrete check. No rounding is built into the theorem.
-/

def SpLoss (p r B C s : Int) :=
  (r-p)*s ≤ p*B + r*C

/-!

**Lemma 24.1 · Moving the saving inside the budget.** The cleared bound is equivalent to r times the saving being at most p times the sum of the size parameter and the saving, plus r times the constant.

**Proof.** Distribute r minus p across the saving. Move the subtracted term to the other side and collect the two terms containing p.
-/

theorem spRearrange (p r B C s : Int) :
    SpLoss p r B C s ↔ r*s ≤ p*(B+s) + r*C := by
  unfold SpLoss
  rw [Int.sub_mul, Int.mul_add]
  omega

/-!

**Proposition 24.2 · A sum of methods.** Suppose the cleared theorem bounds the loss from a target w to an approximation price z. If z is at most a proposed maximal method price L plus overhead u, the bound also holds for the saving w minus L minus u.

**Proof.** The new saving is at most the old one. The factor r minus p is positive, so multiplication preserves the comparison. Use the assumed cleared theorem to finish.
-/

theorem spSupply (p r B C w z L u : Int) (a : p < r)
    (h : SpLoss p r B C (w-z)) (k : z ≤ L+u) :
    SpLoss p r B C (w-L-u) := by
  have e := Int.mul_le_mul_of_nonneg_left
    (show w-L-u ≤ w-z by omega) (show 0 ≤ r-p by omega)
  exact Int.le_trans e h

/-!

**Exercise 24.3 · A half-budget regime.** If the error parameter is at most one half, derive the weaker estimate s ≤ B + 2C for nonnegative B and C. Verify the endpoint t equal to one half by clearing denominators.

**Solution.** The coefficient 1 minus t is at least one half, while the right side is at most B/2 + C. Divide by the positive coefficient, using nonnegativity of the numerator. At p equal to one and r equal to two the cleared inequality reads s ≤ B + 2C exactly.
-/

theorem spHalf (B C s : Int) :
    SpLoss 1 2 B C s ↔ s ≤ B+2*C := by
  unfold SpLoss
  omega

/-!

**Exercise 24.4 · The excluded endpoint.** In the purely algebraic inequality set p = r = 1 and assume B and C nonnegative. What restriction remains on s? Why does this forbid a limiting substitution at the endpoint?

**Solution.** The left multiplier vanishes and the right side is nonnegative. Every s passes the resulting test. The supplied theorem assumes a strict inequality on t, and simply substituting equality would provide no estimate even formally.
-/

theorem spBoundary (B C : Int) (b : 0 ≤ B) (c : 0 ≤ C) :
    ∀ s, SpLoss 1 1 B C s := by
  intro s
  unfold SpLoss
  omega

/-!
# 25. The lower bound per copy

Suppose we aim to produce n independent copies of a fixed product Y. The number of tensor entries grows exponentially, so the appearance of log₂ D in the two-error theorem matters. At the same time the geometric set of output points stays fixed. Confusing the number of stations with the number of local coordinates would overcharge the direct sum overhead.

## A finite statement before the limit

Write w for w(Y), B = diam(S) log₂ D for the single-copy size parameter and a = Δ(S). Take a decomposition of the nth tensor power with approximate tensor Zₙ. Use bₙ, qₙ and εₙ for the precision parameters and tₙ for the resulting αₙ + βₙ. At each output station group all n tensor factors there. Multiplying the grouped local dimensions gives D to the nth power. The Frobenius norm of the target is the nth power of the single-copy norm, since the sum of squared absolute values of entries on a product separates into a product of sums. Thus the relative error denominator is fixed by the target and the number of copies.

Assume Zₙ is a sum of mₙ restrictions of products of wires, with mₙ at least one. Let Lₙ be the maximum total weighted wire length of one such product. The target has price nw in every allowed system. Chapters 21 and 22 give the upper bound P(Zₙ) ≤ Lₙ + a log₂ mₙ. Combining with Chapter 24 gives, for tₙ less than one,

Lₙ ≥ nw − a log₂ mₙ − (tₙ nB + a log₂ 3)/(1−tₙ).

There is just one logarithmic charge for all the summands. The last constant a log₂ 3 comes from the stability theorem, independently of the number of methods in the presentation. Keeping these terms separate makes it possible to handle even mₙ equal to one.

## The integer bookkeeping

The next lemma puts the method overhead on the right side of the cleared inequality. It applies also when the proposed maximum exceeds the target, so the left side can be negative.
-/

def SpCombined (p r n w L u B C : Int) :=
  (r-p)*(n*w-L) ≤ (r-p)*u + (p*(n*B)+r*C)

/-!

**Theorem 25.1 · Aggregate bound.** Suppose the stability estimate holds in the cleared model at size nB and target nw. If z is bounded by L plus u, then the combined bound holds.

**Proof.** Apply the supply estimate with target nw and size nB. Expand the product of r minus p with the saving reduced by u. Move the resulting allowance to the right.
-/

theorem spAggregate (p r n w L u B C z : Int)
    (a : p < r) (h : SpLoss p r (n*B) C (n*w-z))
    (k : z ≤ L+u) : SpCombined p r n w L u B C := by
  have e := spSupply p r (n*B) C (n*w) z L u a h k
  unfold SpLoss at e
  rw [Int.mul_sub (r-p) (n*w-L)] at e
  unfold SpCombined
  omega

/-!

**Exercise 25.2 · Zero error in the displayed estimate.** Specialize the combined inequality to p equal to zero and r equal to one. Determine the finite lower bound for L. Does the constant C disappear?

**Solution.** Substitution leaves nw minus L at most u plus C. Thus L is at least nw minus the two charges. The constant remains in this estimate. If the approximation actually equals the target, monotonicity and the direct sum argument eliminate C altogether. That extra conclusion uses the equality of tensors.
-/

theorem spNoErrorEstimate (n w L u B C : Int) :
    SpCombined 0 1 n w L u B C ↔ n*w-u-C ≤ L := by
  unfold SpCombined
  simp only [Int.sub_zero,Int.one_mul,Int.zero_mul]
  omega

/-!
## Taking the limit

Suppose εₙ tends to zero and bₙ divided by qₙ tends to zero. Continuity of the logarithm at one gives αₙ tending to zero. Since qₙ is positive, 0 ≤ βₙ ≤ bₙ/qₙ, so tₙ tends to zero. Eventually tₙ is at most one half. Dividing the last fraction in the finite bound by n then gives a nonnegative loss bounded above by

2 tₙ B + (2 a log₂ 3)/n.

Both terms tend to zero. If log₂ mₙ divided by n tends to zero as well, then for every positive η all sufficiently large n satisfy Lₙ/n ≥ w − η. This is the meaning of the lower bound nw minus a sublinear error. The maximizing method can vary with n. Omitting the supply upper bound and applying the same limiting argument directly gives the lower limit of P(Zₙ)/n at least w, without a presentation of Zₙ.

**Lemma 25.3 · A uniform factor of two.** Let p,r be integers with 2p at most r. Suppose the cleared loss obeys (r−p)s ≤ k. Show that rs ≤ 2k whenever s is nonnegative.

**Proof.** The inequality on p gives r at most twice r minus twice p. Multiply this comparison by nonnegative s. Regroup the right side as twice the cleared product and apply the assumed bound.
-/

theorem spTwiceLoss (p r s k : Int) (a : 2*p ≤ r)
    (b : 0 ≤ s) (h : (r-p)*s ≤ k) : r*s ≤ 2*k := by
  have l := Int.mul_le_mul_of_nonneg_right
    (show r ≤ 2*(r-p) by omega) b
  rw [Int.mul_assoc] at l
  omega

def spFirst (n : Nat) := if n%2 = 0 then n else 0
def spSecond (n : Nat) := if n%2 = 0 then 0 else n

/-!

**Exercise 25.4 · Which method is expensive?** Consider two methods at each n. One has cost n and the other zero, with the roles exchanged on every other n. Show that the maximum is always n and that either fixed method has zero cost at one of two successive positive indices. What quantifier cannot be exchanged?

**Solution.** Exactly one of two successive integers is even. Put the expensive method in the first slot at even indices and the second slot at odd indices. The maximum always equals n, while each fixed slot has arbitrarily late zeros. Existence of a suitable method for each n does not select a single slot suitable eventually.
-/

theorem spChangingMax (n : Nat) :
    max (spFirst n) (spSecond n) = n ∧
    (spFirst n = 0 ∨ spFirst (n+1) = 0) ∧
    (spSecond n = 0 ∨ spSecond (n+1) = 0) := by
  unfold spFirst spSecond
  split <;> split <;> omega

/-!
# 26. When precision stops improving

The preceding limit is strongest when both the norm error and the denominator fraction go to zero. What survives for a fixed tolerance? Start with the finite bound and separate two questions. Is the theorem applicable? If so, does its conclusion rule out the proposed saving?

## The admissible region

Write ρ = b/q with q positive. Then β = ρ/(1+ρ), so the hypothesis t less than one is equivalent to

log₂(1 + 3ε) < 1/(1+ρ).

Exponentiating gives ε strictly less than one third of the difference between two to the power 1/(1+ρ) and one. For integral approximants ρ is zero, and the condition is ε less than one third. If b equals q, the threshold becomes one third of the difference between the square root of two and one. At ε equal to zero every finite nonnegative ρ meets the hypothesis. A sequence of such ratios growing without bound may nevertheless send the loss multiplier 1/(1−t) to infinity.

**Lemma 26.1 · Clearing a rational tolerance.** Suppose a nonnegative rational upper estimate for α is p/r with r positive. For positive q and nonnegative b the sufficient inequality p/r + b/(b+q) less than one becomes p(b+q) < rq. Verify the integer comparison after taking common denominators.

**Proof.** The common denominator is r(b+q). The numerator on the left is p(b+q) + rb. After expanding the right denominator the term rb cancels. All divisions in the verbal statement have positive denominators.
-/

theorem spAdmissible (p r b q : Int) :
    p*(b+q) + r*b < r*(b+q) ↔ p*(b+q) < r*q := by
  rw [Int.mul_add r b q]
  omega

/-!

**Exercise 26.2 · Denominator loss alone.** Set ε equal to zero. Simplify the loss numerator β B + C divided by 1 minus β to a term involving ρ B and a rescaled C. Verify the cleared identity.

**Solution.** Now β = b/(b+q) and 1 minus β = q/(b+q). Dividing gives ρ B + (1+ρ) C. Multiplying the answer by q gives bB + qC + bC. This is the original numerator multiplied by b plus q.
-/

theorem spDenominator (b q B C : Int) :
    b*B+(b+q)*C = b*B+q*C+b*C := by
  rw [Int.add_mul]
  omega

/-!
## A positive asymptotic obstruction at fixed error

Assume tₙ tends to a limit t strictly below one, and log₂ mₙ divided by n tends to a finite h. Dividing the estimate of Chapter 25 by n and taking the lower limit gives

liminf Lₙ/n ≥ w − a h − tB/(1−t).

If the right side is negative, nonnegativity of wire costs gives a stronger statement. To rule out a proposed capacity c per copy with a strict margin, we need w − a h − c positive and

t < (w − a h − c)/(B + w − a h − c).

This is a test of the displayed estimate. Equality at the threshold is inconclusive. Failure of the test does not construct a good approximation.

For the binary diagonal on a unit equilateral triangle, w and a are three halves, R is one, and D is eight. Thus B equals three. For subexponential presentations the bound is strictly positive exactly when t is below one third. To rule out a rate of one per copy by a strict margin, the stronger condition is t below one seventh. The two thresholds solve different questions.

**Proposition 26.3 · The two triangle thresholds.** Write t = p/r with 0 ≤ p < r. Compare the scaled lower bound after multiplying by 2(r−p) first with zero and then with the scaled unit rate. Verify the thresholds just found.

**Proof.** The scaled expression is 3(r−p) − 6p. Positivity reduces to 3p less than r. To beat one subtract 2(r−p) as well. The remainder is r minus 7p.
-/

theorem spTriangleThresholds (p r : Int) :
    (0 < 3*(r-p)-6*p ↔ 3*p < r) ∧
    (2*(r-p) < 3*(r-p)-6*p ↔ 7*p < r) := by
  omega

/-!
## A finite planning calculation

At zero norm error the per-copy limiting loss from the denominator alone is ρ B if ρ has a finite limit. When q grows and b remains fixed this term disappears. When both grow at the same pace, the loss can stay macroscopic. The same phenomenon appears on the presentation side. A list of 2 to the power hn methods, if the exponent is integral, pays a fixed rate a h even at perfect arithmetic precision.

**Exercise 26.4 · Exponential presentations.** In the triangle with t tending to zero and h equal to one third, what rate does the bound give? Clear denominators and show how it changes if h is one half instead.

**Solution.** The rate is 3(1−h)/2. At one third this gives one. At one half it gives three quarters. For an integer certificate measure h in sixths and the bound in twelfths. The two values of h have numerators two and three, and the scaled answers are twelve and nine.
-/

theorem spMethodCost :
    let rate := fun k : Int => 3*(6-k)
    rate 2 = 12 ∧ rate 3 = 9 := by
  decide

/-!
For a final check, allow a rate of one wire bit per copy and a menu of 2 to the power n/3 methods for n divisible by three. Even with no errors, our estimate charges one half bit per copy for the menu. A presentation at that price would saturate the bound. Counting a single favored method on one cut gives no reason to expect such saturation. Equality in the price estimate would also require the merger of blocks to preserve the relevant spectral price, an independent constraint on the presentation.

The next problem is arithmetic. A decomposition may be supplied indirectly by an algebraic tensor and all its conjugates. Each contribution has its own source of error or its own spectral price. To use the bound efficiently we need to add those contributions in a way that keeps arithmetic integrality and the common output geometry visible at the same time.
-/

/-!
# 27. What the field trace does to a tensor

The two errors enter a natural arithmetic problem. Suppose a tensor T has coefficients in a number field K. In one complex picture it almost equals the shared-index tensor Y. In another picture its entries may be enormous, but it may have a short description by wires. Can these two facts be compatible? We need an operation that sees all pictures simultaneously. We also need its output to remember a divisibility condition.

**Figure 27 · Trace in a basis.** Each embedding acts on the coefficients of the same tensor. Add the resulting arrays entry by entry.

Let r be the degree of K over the rationals. An embedding σ is a field map into the complex numbers fixing the rationals. There are r embeddings, since number fields are separable. A nonreal embedding occurs with its complex conjugate. Given a tensor in specified bases, write σ(T) for the tensor obtained by applying σ to every entry. Fixing the bases is essential when we want to talk about arithmetic properties of the output array.

## A scalar functional and a multilinear tensor

Multiplication by a field element a is a rational linear transformation of the r-dimensional space K. Its matrix trace is the field trace Tr(a). The trace is additive and rational linear. Over the complex numbers the algebra obtained by extending scalars from K splits into one copy of the complex numbers for each embedding. Indeed choose a primitive element and factor its minimal polynomial into distinct linear factors. Evaluation at the roots gives this splitting by the Chinese remainder theorem. Multiplication by a becomes diagonal with entries σ(a). Consequently

Tr(a) = sum of σ(a) over all embeddings σ.

For rational a the result is ra. For an algebraic integer the sum is both rational and an algebraic integer, hence an integer. To see the last implication write a rational number in lowest terms and use a monic integral equation. The denominator must divide a power of the relatively prime numerator, forcing denominator one.

The multilinear form on m copies of the rational space K that sends a tuple to the trace of its product is itself a tensor. In the complex splitting it is the sum over σ of the product of the m evaluations at σ. In other words, after the change of coordinates given by the splitting, it is a shared index of size r. With m at least two, flattening across any nontrivial cut sees its r independent diagonal rows. Its complex tensor rank is r, by that lower bound and the displayed decomposition into r simple terms. This calculation does not assert a decomposition over the rationals into r rational simple terms.

**Exercise 27.1 · The two-component picture.** Model the split algebra of degree two by pairs with componentwise multiplication and sum of coordinates as trace. Write out the trace of a threefold product in these coordinates and verify the diagonal formula.

**Solution.** Componentwise multiplication never mixes the two labels. The first contribution is the product of the three first coordinates and the second is the product of the three second coordinates. The calculation on integers records this polynomial identity.
-/

theorem trcDiagonal (x y z : Int × Int) :
    let m := fun a b : Int × Int => (a.1*b.1, a.2*b.2)
    let t := fun a : Int × Int => a.1+a.2
    t (m (m x y) z) = x.1*y.1*z.1+x.2*y.2*z.2 := by
  rfl

/-!
## Tracing an array entry by entry

For a multiplier ξ in K take the entrywise trace of ξT. The result is the sum of σ(ξ) times σ(T). This is an ordinary tensor sum in the common output spaces. There is a distinction between this operation and tracing the factors separately. Already for scalar entries in two split coordinates the product of two traces also includes cross terms from distinct embeddings.
-/

def trcPair (u : Int × Int) := u.1 + u.2

def trcDot (u v : Int × Int) := u.1*v.1 + u.2*v.2

/-!

**Proposition 27.2 · The missing cross terms.** The product of the coordinate sums equals the sum of matched products plus the two mismatched products.

**Proof.** Distribute both factors, place the two matched products together and group the remaining terms. No positivity assumption enters.
-/

theorem trcCross (u v : Int × Int) :
    trcPair u * trcPair v =
      trcDot u v + (u.1*v.2 + u.2*v.1) := by
  simp only [trcPair, trcDot, Int.add_mul, Int.mul_add]
  omega

/-!

**Exercise 27.3 · Which operation gives the shared index?** Find inputs on which the product of the traces is one but the trace of the product is zero.

**Solution.** Use the first coordinate vector and the second coordinate vector of the split algebra. The two coordinate sums are one while there is no index contributing to the matched product. These are split coordinates after extending scalars. They do not come from nonzero field elements with one embedding zero.
-/

theorem trcSplitWitness :
    trcPair (1,0) * trcPair (0,1) = 1 ∧
    trcDot (1,0) (0,1) = 0 := by
  decide

/-!
## The source of the divisible tensor

Suppose that for every entry a of T the product ξa belongs to two to the power q times the ring of integers of K. Then the trace G is integral and divisible by two to the power q entrywise, by rational linearity and integrality of traces. For the formal check use an abstract set of entries, an operation representing scalar multiplication and a trace with the required scalar law.

To enforce the condition simultaneously we will need a denominator common to the whole array. Only after this choice can the archimedean estimates be used without losing the divisibility condition.
-/

def trcMultiple (d z : Int) := ∃ k : Int, z = d*k

/-!

**Lemma 27.4 · Passing a common divisor through a trace.** Let a function t to the integers satisfy t(m(a)) = d times t(a) for every a. If each input entry is in the image of m then every output is a multiple of d.

**Proof.** For each entry choose a preimage under m. Its trace is the required integer quotient by the assumed identity.
-/

theorem trcPass {A J : Type} (d : Int) (m : A → A) (t : A → Int)
    (law : ∀ a, t (m a) = d*t a) (u : J → A)
    (h : ∀ j, ∃ a, u j = m a) : ∀ j, trcMultiple d (t (u j)) := by
  intro j
  obtain ⟨a,e⟩ := h j
  exact ⟨t a,by rw [e, law]⟩

/-!
# 28. Places and one denominator for an array

A rational number can be small because its real absolute value is small or because it is divisible by a high power of a prime. For example 24 has ordinary absolute value 24 and 2-adic absolute value one eighth. The second convention records the exponent of two, ignoring the odd factor. At a finite prime p use the absolute value p to the negative power of the p-adic valuation, with value zero at zero. The inequality for a sum is the stronger bound by the maximum of the two absolute values, since divisibility shared by both summands survives addition.

**Figure 28 · Two absolute values.** For the rational integer eight, the ordinary absolute value is eight while the normalized absolute value at two is one eighth.

## Counting places with multiplicity

A place v of K over a place v₀ of the rationals comes with an absolute value extending the given one there. Write Kᵥ for the completion and let dᵥ be the local degree over the completion of the rationals divided by r. We use the usual complex modulus at a complex embedding. Conjugate embeddings define a single complex place with local degree two. A real place has local degree one. Their weights sum to one. The weights at all places over any one finite prime also sum to one by the decomposition of K after extension to the local field. We use here the usual local degree formula of algebraic number theory.

For a nonzero field element a the sum over all places of dᵥ log₂ |a|ᵥ is zero. This product formula follows from the rational product formula applied to the field norm, using the local norm formula at each place. Over the rationals one can see it by factoring the numerator and denominator and comparing prime exponents with the ordinary logarithm. Each prime contributes the negative of its real logarithmic contribution.

**Example 28.1 · A conjugate pair is one place.** A degree-six field has two real embeddings and two conjugate pairs. Check the numerator of the total archimedean weight and that of a selected set consisting of one real place and one complex place.

**Proof.** The two real embeddings contribute one each and the pairs contribute two each. The selected set contributes three units out of six, so has weight one half. Counting each complex place once with degree one would have given the wrong total.
-/

theorem trcPlaceCount :
    (2:Nat)*1 + 2*2 = 6 ∧ 2*(1+2) = 6 := by
  decide

/-!
## Size with a simultaneous finite condition

For a nonempty finite tuple A of field elements, let hᵥ(A) be the binary logarithm of the largest of one and the absolute values of its entries at v. Following Section 16 of Arithmetic tensor geometry define size as the maximum of hᵥ over the archimedean places plus the sum of dᵥ hᵥ over the finite places. The maximum protects every ordinary embedding separately. A weighted average at infinity would not give the same control.

Over the rationals the finite contribution is log₂ of the least common denominator. For each prime take the maximum denominator exponent after reducing the entries separately. A rational integer clears every denominator precisely when its exponent at each prime is at least that maximum. The same reasoning for fractional ideals over K uses the joint denominator ideal of A. It consists of the algebraic integers b for which every product ba with an entry of A is integral. The finite contribution is log₂ of the rth root of the absolute norm of this ideal. Indeed at a prime ideal of ramification index e and residue degree f the required exponent k contributes k log₂(p)/e locally. Multiplication by ef/r gives the logarithm of the rth root of p to the power fk.

**Lemma 28.2 · Joining two denominator constraints.** For two entries with required denominator exponents a and b at a fixed prime, the simultaneous condition on an exponent e is that it reach the maximum. This maximum is no larger than the sum.

**Proof.** A common upper bound dominates the larger entry and conversely. Nonnegativity ensures the sum is itself a common upper bound.
-/

theorem trcCommon (a b e : Nat) :
    ((a ≤ e ∧ b ≤ e) ↔ max a b ≤ e) ∧ max a b ≤ a+b := by
  omega

/-!

**Exercise 28.3 · Repeating an entry.** Consider the entries one twelfth, five eighteenths and another one twelfth. Compute the common denominator and compare with multiplying the denominators.

**Solution.** The largest exponent of two is two and the largest exponent of three is two. These give thirty-six, divisible by both twelve and eighteen. Repetition changes neither exponent. Multiplication would have imposed a denominator seventy-two times larger.
-/

theorem trcDenominator :
    (2:Nat)^(max 2 (max 1 2)) * 3^(max 1 (max 2 1)) = 36 ∧
    12*18*12 = 72*36 ∧ 12 ∣ (36:Nat) ∧ 18 ∣ (36:Nat) := by
  decide

/-!
## Powers and integer polynomials

In a tensor power with t factors, products of entries have local logarithmic size at most t hᵥ(A). More generally evaluate polynomials with integer coefficients of total degree at most D, each with coefficient absolute sum at most M, where M is at least one. At a finite place all coefficients have absolute value at most one, so the ultrametric inequality bounds the local size by D hᵥ(A). At infinity ordinary summation adds at most log₂ M to that bound. Taking the combined size gives D times the original size plus log₂ M. This estimate applies jointly to all output entries.

**Exercise 28.4 · Adding exponents.** Suppose each of t factors requires at most b denominator bits at a given prime. Prove that the sum of the recorded exponents is at most tb.

**Solution.** Induct on the list. Each new entry has cost at most b and increases the allowed bound by b. Cancellation in the product can only reduce the needed denominator.
-/

theorem trcBitSum (bs : List Nat) (b : Nat)
    (h : ∀ k ∈ bs, k ≤ b) : bs.sum ≤ bs.length*b := by
  induction bs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun k e => h k (by simp [e]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-!
# 29. A quadratic trace computed in both coordinates

Use K equal to the rationals with the positive square root of two adjoined, and write θ for that root. Every element is a + bθ with a and b rational. The two real embeddings send θ to θ and to −θ. Multiplication by a + bθ has matrix with first column (a,b) and second column (2b,a) in the ordered basis 1,θ. Thus the trace is 2a and the norm is a² − 2b², also the sum and product of the two conjugates respectively.

## The integral basis matters

The ring of integers here consists of the integer combinations of 1 and θ. To verify the assertion suppose a + bθ is integral. Put m = 2a, an integer by the trace calculation. The norm is an integer too. Thus 8b², which equals m² minus four times the norm, is integral. In lowest terms the square of the denominator of b divides eight, so b = n/2 for an integer n. Then m² − 2n² is divisible by four. Squares modulo four are zero and one. If n were odd this would require m² congruent to two. Hence n is even and so is m. Conversely integral combinations of 1 and θ are algebraic integers.

Represent such combinations by integer pairs. The trace pairing of two elements is the trace of their product.
-/

abbrev TrcQuad := Int × Int

def trcMul (x y : TrcQuad) : TrcQuad :=
  (x.1*y.1+2*x.2*y.2,x.1*y.2+x.2*y.1)

def trcTrace (x : TrcQuad) := 2*x.1

def trcConj (x : TrcQuad) : TrcQuad := (x.1,-x.2)

/-!

**Proposition 29.1 · The diagonal pairing.** The trace of the product of x and y is twice the product of their constant coordinates plus four times the product of their θ coordinates.

**Proof.** Only the constant coordinate survives in the trace. A product of two θ terms contributes twice its coefficient to that coordinate, then taking the trace doubles it once more.
-/

theorem trcQuadPair (x y : TrcQuad) :
    trcTrace (trcMul x y) = 2*x.1*y.1+4*x.2*y.2 := by
  simp only [trcTrace, trcMul]
  grind

/-!

**Exercise 29.2 · The norm returns to the base field.** Show that multiplying an integral pair by its conjugate produces a pair with zero second coordinate. Identify the first.

**Solution.** The cross terms are negatives of one another. The constant term is the square of the first coordinate minus twice the square of the second, as in the determinant calculation.
-/

theorem trcNorm (x : TrcQuad) :
    trcMul x (trcConj x) = (x.1*x.1-2*x.2*x.2,0) := by
  apply Prod.ext <;> simp only [trcMul, trcConj] <;> grind

/-!
## Coefficient extraction with the trace dual

The trace dual of the ring of integers consists of field elements pairing integrally with every algebraic integer. It suffices to test a basis by linearity. The preceding diagonal computation shows that the dual basis of 1,θ consists of one half and θ divided by four. Pairing the first against a + bθ extracts a, pairing the second extracts b. The two dual vectors themselves need not be integral. The determinant of the pairing in the original basis is eight, the discriminant of this field.

Clear the fractions by multiplying both dual vectors by four. The resulting integral probes are 2 and θ. A trace against them recovers four times each coordinate. This also exhibits the constructions on actual tensors. If T = A + θB entrywise with integral arrays A and B, these two traces recover 4A and 4B simultaneously over the entire format.

**Theorem 29.3 · Recovering both coordinates.** The traces against the two cleared probes give precisely four times the pair of input coefficients, and equality of those readings implies equality of inputs.

**Proof.** The first probe has constant coefficient two and θ coefficient zero. The second has the opposite pattern with θ coefficient one. Apply the diagonal pairing formula and cancel four in the two integer equations.
-/

theorem trcDualProbe (x y : TrcQuad) :
    let read := fun v =>
      (trcTrace (trcMul (2,0) v),trcTrace (trcMul (0,1) v))
    read x = (4*x.1,4*x.2) ∧ (read x = read y → x = y) := by
  dsimp only
  simp only [trcQuadPair, Prod.mk.injEq]
  constructor
  · omega
  · intro h
    apply Prod.ext <;> omega

/-!
## A multiplier with sharply different conjugates

Take ξ = 4(3−2θ). Its embedding at the positive root is about 0.686, whereas the other is about 23.314. It lies in four times the ring of integers, so every trace against an integral entry is divisible by four. For the entry 1+θ the product is 4(−1+θ), and its trace is minus eight. The small multiplier at one embedding has not made the integer trace small. The other embedding is indispensable.

**Exercise 29.4 · An integral trace without an integral multiplier.** For ordinary integral pairs prove that pairing with 2 always gives a multiple of four, although the constant coordinate of 2 is not a multiple of four. What does this say about the sufficient divisibility test of Chapter 27?

**Solution.** The trace adds an extra factor two. Thus the product itself need not have both coordinates divisible by four for its trace to be divisible by four. The sufficient test is stronger than necessary. It is often convenient because it avoids computing the trace dual explicitly.
-/

theorem trcExtraTwo :
    (∀ x : TrcQuad, trcMultiple 4 (trcTrace (trcMul (2,0) x))) ∧
    ¬ trcMultiple 4 2 := by
  constructor
  · intro x
    refine ⟨x.1,?_⟩
    rw [trcQuadPair]
    omega
  · rintro ⟨k,h⟩
    omega

/-!
# 30. A multiplier changes two error estimates

We now set up the book's comparison Y = Z + G + E directly from the trace. Let U be a tensor over K in the same format as the real tensor Y. We will later take U to be a tensor power and change the target accordingly. A place at infinity is distinguished. One embedding there carries U close to Y. At a set of other archimedean places we have descriptions of small spectral value approximating the conjugates. Call these places selected. All remaining archimedean places must be suppressed.

The multiplier ξ must meet a finite divisibility condition so that G = Tr(ξU) belongs entrywise to two to the power q times the integers. Keep that condition fixed while separating the archimedean estimates. We write ξσ for σ(ξ), and Uσ for σ(U).

## The distinguished contribution

Let e be one at a real distinguished place and two at a complex one. At each embedding above this place aim for ξσ close to 1/e. Suppose its distance to 1/e is at most η, the norm of Uσ is at most M and the norm of Uσ−Y is at most δ. If one embedding in a conjugate pair meets the estimates the other does too since Y is real. Write the difference of ξσ Uσ and Y/e as

(ξσ − 1/e) Uσ + (Uσ − Y)/e.

Summing over the e embeddings gives error at most eηM + δ. In the complex case aiming for one instead of one half would make the distinguished sum close to twice Y even if all errors vanished.

**Lemma 30.1 · A split error.** In integer scalar coordinates let a be the unperturbed multiplier and h its perturbation. Applying a+h to u instead of a to y changes the result by hu plus a times the input error.

**Proof.** Distribute both products on the right. The two terms involving u combine into the perturbed product. Subtracting ay gives the stated identity.
-/

theorem trcShift (a h u y : Int) :
    (a+h)*u-a*y = h*u+a*(u-y) := by
  rw [Int.add_mul, Int.mul_sub]
  omega

/-!

**Exercise 30.2 · A complex pair.** Represent the multiplier by real and imaginary coordinates a,b and the principal value by c,d, initially integers. Compute the real coordinate of the sum of their product and the conjugate product. Why does the normalization need a half?

**Solution.** Conjugation changes both imaginary signs, leaving the real coordinate ac−bd the same. The sum is twice that quantity. If the multiplier is one and the target is real this doubles the intended contribution. A half returns the original value.
-/

theorem trcAtComplex (a b c d : Int) :
    (a*c-b*d)+(a*c-(-b)*(-d)) = 2*(a*c-b*d) ∧
    (a*d+b*c)+(a*(-d)+(-b)*c) = 0 := by
  constructor <;> grind

/-!
## Selected places and the cost of growth

At a selected embedding approximate Uσ by Vσ of low spectral value with absolute Frobenius error δσ. Retain ξσ Vσ in a sum A. Its value under P is unchanged by a nonzero multiplier, since the scalar can be applied and inverted at one station. But the remaining Frobenius error is at most |ξσ| δσ. A multiplier of modulus at most two to the power L can consume L bits of accuracy. This is why the spectral argument needs a separate bound on ordinary size.

At a suppressed embedding retain no term. Its entire contribution has norm at most |ξσ| times the norm of Uσ. If these bounds are uniform per embedding, sum them with the actual number of embeddings. The trace has no factor 1/r. Local degree weights will appear later in the existence argument for the multiplier.

Collect the distinguished error, the selected residuals and the suppressed contributions in R. The equation is G = Y + A + R. The tensor −A can be complex. Suppose a later construction supplies a dyadic approximation Z to −A with norm difference at most τ. Then

Y = Z + G + E,    E = (−A − Z) − R.

The error has norm at most τ plus the sum of the preceding bounds. This also explains why a congruence for G alone does not control E.

**Proposition 30.3 · The sign of the correction.** Under the trace equation and the stated definition of E, verify the final decomposition in every integral coordinate.

**Proof.** Substitute the expression for G. The A terms have opposite signs, as do the R terms. The retained Z cancels the one subtracted in the correction. Only Y remains.
-/

theorem trcSigns (Y A R G Z E : Int) (h : G = Y+A+R)
    (e : E = (-A-Z)-R) : Y = Z+G+E := by
  omega

/-!

**Exercise 30.4 · Error after summing embeddings.** Each of at most two to the power k contributions has norm at most two to the power L−Q. Determine a sufficient inequality on Q for total norm at most two to the negative power b. Check the exponent comparison.

**Solution.** The triangle inequality gives the upper bound two to the power k+L−Q. Requiring the exponent to be at most minus b is equivalent to Q at least k+L+b. The count of summands costs k bits even when their scalar multipliers cause no further spectral loss.
-/

theorem trcBitLoss (k L Q b : Int) :
    k+L-Q ≤ -b ↔ k+L+b ≤ Q := by
  omega

/-!
# 31. A uniform bound on a polynomial family

A tensor with a short description may have entries requiring many binary digits. Rounding each entry separately is a poor way to preserve the description. Take a matrix with columns proportional over the reals. Independent small changes in its four entries can destroy proportionality. A polynomial parametrization by the two vectors defining an outer product keeps the rank bound under arbitrary changes of those vectors.

## What the certificate must say

For a family indexed by a growing integer J, use the following convention from Section 16 of Arithmetic tensor geometry. A polynomial certificate for V with value bound u gives an integer-coefficient polynomial tensor Φ, and an assignment z to its parameters with V = Φ(z). It must satisfy P(Φ(z′)) at most u for every complex assignment z′. The total degrees and the logarithms of one plus the sums of absolute coefficients of individual entries must admit uniform polynomial bounds in J. At the specified assignment, each parameter must have positive logarithm of its modulus bounded by two to a polynomial in J. The positive logarithm means log₂ of the larger of one and the modulus. The value bound holds even at assignments violating the last size estimate.

A network of wires with a linear map at each station supplies a natural candidate. Allow its matrix entries to vary. Each tensor coordinate is a sum over internal labels of products of local entries. Thus the coefficients are integers and each assignment gives a restriction of the same input wires. The weighted sum of wire lengths bounds P throughout the family. For a growing sequence one must still bound the number of factors in a monomial, the logarithm of the number of terms and the assigned sizes of the local entries. The geometry alone supplies none of the latter estimates.

## Rounding the parameters

Consider one monomial of degree d. List its d factors with repetitions. Replace them one at a time. If all old and new factors have modulus at most R, with R at least one, and each change has magnitude at most η, the monomial changes by at most dη times R to the power d−1 for d positive. Every summand of the telescoping difference has one changed factor and d−1 bounded factors. A constant monomial has zero error. For a polynomial of degree at most d and coefficient absolute sum at most M, multiply the bound by M. For an array with D entries another factor of the square root of D controls the Frobenius error.

**Lemma 31.1 · A polynomial family preserving a minor.** For arbitrary integer coordinates of two column vectors, the determinant of their two by two outer product vanishes.

**Proof.** Both products in the determinant contain each coordinate from the two vectors once. Commuting factors brings one product into the other order. This identity holds independently of a choice of assignment.
-/

theorem trcOuter (a b c d : Int) :
    (a*c)*(b*d)-(a*d)*(b*c) = 0 := by
  grind

/-!

**Exercise 31.2 · Perturb one entry.** Start with the matrix of all ones. Add h to its last entry. Show that the determinant of the new matrix is h. Which step in a certificate argument would fail if a minor vanished only at the assigned point?

**Solution.** The first diagonal product becomes one plus h, while the second remains one. Rounding the entries could therefore produce a matrix of full rank however small the nonzero change. A later change of a parameter is licensed only by a bound valid on the entire family.
-/

theorem trcPerturb (h : Int) :
    1*(1+h)-1*1 = h ∧ (1*(1+h)-1*1 = 0 ↔ h = 0) := by
  omega

/-!

**Proposition 31.3 · Telescoping three factors.** Expand the change of a triple product as a sum of three terms, each containing only one difference, changing the factors in order from left to right.

**Proof.** Insert the products with first one and then two new factors between the original product and the final one. Subtract adjacent terms, factor out the unchanged entries and cancel the two intermediate products in the sum.
-/

theorem trcTelescoping (a b c x y z : Int) :
    a*b*c-x*y*z =
      (a-x)*b*c+x*(b-y)*c+x*y*(c-z) := by
  grind

/-!
## Why uniformity is a separate requirement

The assigned parameter size controls rounding. Uniform spectral control permits a much larger change later, when a common radix in all the rounded expansions is varied. These two uses of the certificate are logically independent. A bound on the numerical perturbation cannot substitute for uniform spectral control, since the evaluation points in an interpolation need not be near the original one.

For example a matrix with entries 1,0,0,z in row order has rank one at z zero. At every nonzero z it has rank two. Nevertheless one could bound its norm very well near the special parameter. The following calculation also illustrates that a uniform rank bound may give a less favorable estimate than a bound at the intended input.

**Exercise 31.4 · Two tests of a parameter.** View the displayed matrix as the map sending (a,b) to (a,zb). Determine when it kills the second coordinate vector and when it acts as the identity on every pair.

**Solution.** At the second coordinate vector the output is (0,z). Vanishing forces z equal to zero and equality to that vector forces z equal to one. Conversely these two choices give the indicated behaviors directly.
-/

theorem trcParameter (z : Int) :
    let f := fun p : Int × Int => (p.1,z*p.2)
    (f (0,1) = (0,0) ↔ z = 0) ∧
    ((∀ p, f p = p) ↔ z = 1) := by
  dsimp only
  constructor
  · simp
  · constructor
    · intro h
      simpa using congrArg Prod.snd (h (0,1))
    · intro h p
      simp [h]

/-!
# 32. Changing the radix and keeping the denominator

Suppose that −A in the trace argument has a good polynomial description with complicated parameters. We want a dyadic tensor Z of low spectral value. Fine rounding of parameters alone may use so many fractional bits that β = b/(q+b) is near one. Coarse rounding may lose accuracy because the coefficients of the map are large. We now separate the precision used at the beginning from the number of denominator bits retained at the end.

**Figure 32 · Interpolation.** Choose enough distinct nonzero samples, clear a common negative power and recover the prescribed evaluation by linear combination.

## A common variable

First pass to real parts. The target and the trace are real, and taking a real part cannot increase a Frobenius norm. A real part is half the sum with the conjugate. Integer polynomials allow us to represent the conjugate by the same polynomials at conjugate parameters. Include the half and any scalar weights in the parameters before rounding. Keep paired expansions conjugate so that the final sums are real coefficient by coefficient.

Round real and imaginary parts to s binary places. Write each rounded parameter as a finite sum of digits times signed powers of two, using integer digits for the real part and imaginary integer digits for the imaginary part. Replace every occurrence of the radix two by the same variable z. Substitution in the polynomial maps gives a Laurent polynomial tensor W(z) with integer coefficients after the conjugate terms have been combined. The use of a single variable allows one interpolation in one variable regardless of the number of parameters.

Suppose the parameters use exponents from −s to s and the combined degree is at most d. Then W has exponents between −ds and ds. To evaluate on a grid with b fractional places retain only exponents j at least −b and set z = 2. The resulting tensor Z lies in the required dyadic grid because multiplying by two to the bth power shifts each retained exponent to a nonnegative integer.

**Lemma 32.1 · A common grid.** Suppose every integer exponent in a list is at least −b. After shifting each by b, all the shifted exponents are nonnegative. Check also the converse entrywise.

**Proof.** The two inequalities for one exponent differ by adding b to both sides. Apply this to each list member. No relation between the different exponents is needed.
-/

theorem trcGrid (js : List Int) (b : Int) :
    (∀ j ∈ js, -b ≤ j) ↔ (∀ j ∈ js, 0 ≤ j+b) := by
  constructor <;> intro h j hj <;>
    have k := h j hj <;> omega

/-!
## How large is the discarded tail?

If every Laurent coefficient tensor has Frobenius norm at most M, the discarded part at z equal to two has norm at most M times the sum of two to the power j for j strictly below −b. This geometric series sums to two to the power −b. The bound does not contain the fine precision s as a linear factor. There is still a dependence through M, and it must be checked.

For instance a real signed expansion with exponents from −s to s has coefficient absolute sum at most 2s+1 if every digit has magnitude at most one. For complex expansions use twice that bound. The coefficient absolute sum of a product is at most the product of the corresponding sums by the triangle inequality. If the combined polynomial has coefficient absolute sum at most two to the hth power per entry, a bound on the logarithm of M is therefore

half of log₂ D + h + d log₂(4s+2),

where D is the number of output entries. This depends logarithmically on the fine precision even when s is very large.

-/

def trcDigits : Nat → Nat
  | 0 => 0
  | n+1 => 2*trcDigits n+1

/-!

**Exercise 32.2 · A finite tail with no fractions.** Show that after clearing a common denominator the first m terms of the geometric tail have numerators summing to two to the mth power minus one. Use the recurrence that doubles the old numerator sum and adds one.

**Solution.** With no terms the sum is zero. Doubling the claim at m and adding one to the sum gives a new sum which is again one short of the next power. This confirms the strict finite bound underlying the infinite series estimate.
-/

theorem trcTail (n : Nat) : trcDigits n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [trcDigits, Nat.pow_succ]
    omega

/-!
## Interpolation restores the value bound

After truncation Z need no longer lie in the polynomial family. But truncation followed by evaluation is a linear functional on Laurent polynomials supported in the given range. Multiply by the monomial of exponent ds to get degree at most 2ds. Evaluation at 2ds+1 distinct nonzero points determines all its coefficients. Indeed a polynomial vanishing at that many distinct points must be zero. Equal dimensions give an invertible evaluation map. Every linear functional on this polynomial space is consequently a linear combination of those evaluations, with the same combination used in every tensor entry.

Suppose every evaluation of W is a sum of at most m products, each with spectral value at most U. The sum rule yields P(Z) at most U + Δ(S) log₂ of m times (2ds+1). Large interpolation scalars cost no spectral value, and no norm estimate on the individual evaluations is being used. The norm estimate was made directly on the discarded tail.

**Example 32.3 · A Laurent family with three coefficients.** Take W(z) = a/z + b + cz. Discard the negative exponent and evaluate at two. Express six times the retained answer as an integer combination of W(1), W(−1) and twice W(2).

**Proof.** The sum of the first two evaluations is 2b. Twice W(2) is a+2b+4c. To cancel a, combine the three values with coefficients −3, 1 and 4 respectively. Expansion gives 6b+12c. This computation is coordinatewise.
-/

theorem trcThreeSamples (a b c : Int) :
    -3*(a+b+c)+(-a+b-c)+4*(a+2*b+4*c) = 6*(b+2*c) := by
  omega

/-!

**Exercise 32.4 · Where does the logarithm enter?** Assume the original representation has at most two to the power k products per evaluation and the sample count is at most two to the power h. Bound the total number of products and state the resulting additive cost in P.

**Solution.** Multiply the two counts. The powers combine into two to the power k+h. Thus a direct application of the sum rule adds at most Δ(S) times k+h to the largest product value.
-/

theorem trcSampleCount (m r k h : Nat) (a : m ≤ 2^k)
    (b : r ≤ 2^h) : m*r ≤ 2^(k+h) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul a b

/-!
# 33. A conditional obstruction from one trace per power

Here is a setting in which the preceding tools already settle an approximation problem. It is useful to state exactly what we must construct and what we import. We take the planar two-error estimate as a theorem from Arithmetic tensor geometry. We will derive a conditional trace consequence for a fixed tensor product Y of shared indices on a fixed planar placement S of positive diameter. Put w = P(Y) and let D count all its array entries, including zeros.

## The assumptions

For each positive t consider the target consisting of t tensor copies of Y. Take a number field, an array U of the matching format and a multiplier ξ in that field, all possibly depending on t. Assume the following three conditions along an unbounded sequence of t.

**Divisibility.** The trace G of ξU is divisible entrywise by two to the power q for an integer q at least one.

**Archimedean control.** The decomposition of Chapter 30 gives G equal to the target plus A plus R, where A contains the selected approximants with their multipliers. The norm of R divided by the norm of the target tends to zero.

**Polynomial control.** After taking real parts, approximate −A by W(2), with error negligible relative to the target norm. Use a Laurent family supported from −L to L with integer coefficient arrays of norms bounded by M. Each nonzero evaluation point gives a sum of at most m terms, each of spectral value at most t(w−g) for a fixed g greater than zero. Assume log₂ of m(2L+1) is sublinear in t. There are nonnegative integers b with b/q tending to zero and M times two to the power −b negligible relative to the target norm. Here W, L, M, m, b and q can vary with t.

## Why these assumptions conflict

Use the retained evaluation Z of Chapter 32. Its denominator uses at most b fractional places. Taking real parts of the trace identity gives the two-error decomposition with divisible part G. By the triangle inequality the relative error ε is bounded by the sum of the relative sizes of the trace residual, the approximation error at two and the discarded tail. All tend to zero. Hence α = log₂(1+3ε) and β = b/(q+b) tend to zero. In particular α+β is eventually smaller than one.

The planar bound, with θ = α+β, gives

(1−θ)(tw−P(Z)) ≤ θ diam(S) t log₂ D + Δ(S) log₂ 3.

The lower bound on P(Z) after division by t tends to w. On the other hand, interpolation gives P(Z) at most t(w−g) + Δ(S) log₂ of m(2L+1). Dividing by t gives an upper limit at most w−g, impossible. The fixed positive gap matters to this short argument. If it varies with t, each discarded term must be estimated relative to that gap.
-/

def trcGap (target value cost : Int) :=
  target-value ≤ cost

/-!

**Lemma 33.1 · Two estimates in one scale.** Suppose a lower estimate permits loss at most a from target y and an upper estimate gives value at most y−g+b. Then the proposed gap g is at most a+b. Here all quantities are measured in a common integral scale.

**Proof.** The realized deficit y minus value is at least g−b and at most a. Eliminate it and move b to the right.
-/

theorem trcBudget (y v a b g : Int) (low : trcGap y v a)
    (high : v ≤ y-g+b) : g ≤ a+b := by
  unfold trcGap at low
  omega

/-!

**Exercise 33.2 · A finite separation test.** Suppose both error budgets are at most a quarter of the positive gap, after clearing the common denominator. Prove that the two estimates cannot hold.

**Solution.** The sum of the budgets is then at most half the gap. The preceding lemma would make the gap at most half of itself, contradicting positivity.
-/

theorem trcNoRoom (y v a b g : Int) (pos : 0 < g)
    (a₀ : 4*a ≤ g) (b₀ : 4*b ≤ g) (low : trcGap y v a) :
    ¬ v ≤ y-g+b := by
  intro high
  have h := trcBudget y v a b g low high
  omega

/-!
## A worked scale on the triangle

Let Y share one bit at the three vertices of the unit equilateral triangle. Its value is 3/2, its squared Frobenius norm is two and its format contains eight entries. Suppose that at t copies every specialization in the third assumption uses terms of value at most 5t/4. Take q = t² and b = t. Suppose M is at most two to the power t. The absolute tail is at most one, negligible compared with the target norm of two to the power t/2. If m and L are each bounded by t² then m(2L+1) is at most three times the fourth power of t for t at least one. The logarithm divided by t tends to zero. Thus no sequence can also meet the divisibility and two approximation conditions above. This conclusion is conditional on uniform complexity throughout the interpolated family.

**Proposition 33.3 · Counting the retained descriptions.** Under the stated quadratic bounds on the terms and the Laurent range, the number of products after interpolation is at most three times t to the fourth power.

**Proof.** For positive t, one is at most t squared. Hence 2L+1 is at most three times t squared. Multiply by the bound on m and combine powers.
-/

theorem trcTriangleCost (t m L : Nat) (h : 1 ≤ t)
    (a : m ≤ t^2) (b : L ≤ t^2) : m*(2*L+1) ≤ 3*t^4 := by
  have u : 1 ≤ t^2 := Nat.one_le_pow 2 t (by omega)
  have v : 2*L+1 ≤ 3*t^2 := by omega
  calc
    _ ≤ t^2*(3*t^2) := Nat.mul_le_mul a v
    _ = 3*t^4 := by rw [Nat.mul_left_comm, ← Nat.pow_add]

/-!

**Exercise 33.4 · Precision and denominator.** With b equal to t and q equal to t squared, identify β after cancellation. Which choice would instead keep β at one half?

**Solution.** The denominator q+b factors as t times t+1. Cancel positive t to get one over t+1. Taking q equal to b with both positive would instead give one half. The check verifies the two cross-multiplied equalities.
-/

theorem trcFraction (t : Nat) :
    t*(t+1) = t^2+t ∧ 2*t = t+t := by
  rw [Nat.mul_add, Nat.pow_two, Nat.mul_one, Nat.two_mul]
  exact ⟨rfl,rfl⟩

/-!
# 34. Reading the adelic transfer argument

The preceding application began after a satisfactory multiplier and polynomial family had been found. How can one choose them simultaneously? This chapter is a guide to the archimedean transfer theorem in Section 16 of Arithmetic tensor geometry. We state its direct-target case with distinct notation for the precision variable, which we call B, and the spectral supremum P. We cite the theorem and its arithmetic existence input. The checks below concern the numerical comparisons needed to understand the proof.

## Quantifiers for the comparison

Let the auxiliary integer J tend to infinity. Polynomial bounds in this paragraph and the next are uniform in J. Say that a positive sequence is superpolynomial when it eventually exceeds every fixed power of J by a factor tending to infinity. The precision B is superpolynomial with log₂ B polynomially bounded. The product Y of shared indices and its placement can vary, with S the union of the supports, 1 ≤ Δ(S) ≤ 3 and log₂ D polynomially bounded. Let w be its value. The field degree r and absolute root discriminant have polynomially bounded logarithms. The root discriminant is the rth root of the absolute field discriminant.

Take an upper bound H on the size of the tensor T over this field with B ≤ H and log₂ H polynomially bounded. A positive gap g tends to zero with reciprocal polynomially bounded. The cited theorem rules out a sequence having all three properties below, with certificates satisfying the uniform degree, coefficient and parameter bounds of Chapter 31.

**All embeddings.** Every conjugate tensor has a polynomial certificate of bound w+1.

**The special embedding.** The absolute Frobenius error from Y is at most two raised to the negative of the fifth root of B.

**Selected places.** At a collection of other archimedean places of total weight ρ greater than zero there are approximants with bound w−g and Frobenius error at most two to the negative power Q. Here log₂ Q is polynomially bounded and ρQ is at least H divided by g to the fourth power.

These conditions exclude the distinguished place from the selected set even when the place has two conjugate embeddings. Since Y is real, the special estimate then controls both embeddings there.

## What the covering lemma supplies

For the number field of degree r prescribe a ball at every place with radius two to the power lᵥ, in the local value group at finite places. At almost every finite place take the local ring of integers. The covering lemma in Section 16 gives a common field element provided the weighted sum of the lᵥ is at least log₂ of r times the root discriminant, with both factors inside the logarithm. This simultaneous existence statement is an external input. Separate approximation of each coordinate would not ensure one common multiplier.

Choose a positive integer exponent N, then use t equal to J raised to the power N. Set q to the floor of the tenth root of B. In the direct-target case use U equal to the tth tensor power of T. At finite places require ξ to lie in two to the power q times its joint denominator ideal. This contributes at least −q−tH to the weighted sum of logarithmic radii. At the special and suppressed places use logarithmic radii −4tH with centers as in Chapter 30. At selected places take radius with binary logarithm g²tQ/3 centered at zero. Thus a lower estimate for the weighted sum is

−q − 5tH + ρg²tQ/3 ≥ −q − 5tH + tH/(3g²).

Since g tends to zero and q is at most H, this eventually dominates the polynomially bounded threshold. The price is possible growth of ξ on the selected set. It is precisely here that keeping only a first-order norm estimate on a tensor power would fail.

**Exercise 34.1 · The available radius.** Model the two losses by positive integer units q and a with q at most a. If the gain is at least eight times a, how much is left after removing q and five times a?

**Solution.** The two losses total at most six times a. At least twice a remains. In the displayed estimate, a models tH and the coefficient of the gain eventually exceeds eight.
-/

theorem trcRadius (q a gain : Int) (h : q ≤ a)
    (k : 8*a ≤ gain) : 2*a ≤ -q-5*a+gain := by
  omega

/-!
## Using many small errors at once

At a selected embedding write the conjugate as V plus F with norm of F at most two to the negative power Q. Expand its tth power, keeping terms with at most k errors, where k is the floor of g²t. Each omitted term has more than g²t small factors. The paper bounds their total norm by two to the power 3tH−g²tQ. Multiplying by the allowed ξ leaves exponent at most 3tH−2g²tQ/3. This tends to minus infinity faster than any power of J under the stated assumptions, even after adding log₂ r for the number of embeddings.

Expand each retained F back into a difference of the original conjugate and V. Now at most k factors need the weaker certificate bound w+1. Even allowing twice k, the increase in product value over t(w−g) is at most 2k(1+g), negligible compared with tg. The logarithm of the number of products after the expansion is of order at most t g² log₂(1/g), by the binomial entropy bound for the lower tail together with the extra binary choices. This too is negligible compared with tg. When k is zero there are no exceptional factors to choose.

**Lemma 34.2 · Residual exponent.** If a nonnegative gain parameter B₁ is at least nine times a nonnegative cost A₁, check after clearing thirds that the residual exponent 3A₁−2B₁/3 is at most −B₁/3.

**Proof.** Multiply by three and move one copy of B₁ to the right. The required comparison becomes exactly the assumed inequality.
-/

theorem trcExponent (a b : Int) (h : 9*a ≤ b) :
    9*a-2*b ≤ -b := by
  omega

/-!

**Exercise 34.3 · Retained factors.** In an integral model let g = 1/M with M at least eight, and let kM² be at most t. Verify 2k(1+g) at most tg/2 after clearing the denominator.

**Solution.** The desired bound is 4k(M+1) at most t. For M at least eight, 4(M+1) is at most M², as follows by comparing M² with 8M. Multiply by k and use the bound on kM².
-/

theorem trcExceptional (M k t : Nat) (h : 8 ≤ M)
    (u : k*(M*M) ≤ t) : 4*k*(M+1) ≤ t := by
  have e := Nat.mul_le_mul_right M h
  have b : 4*(M+1) ≤ M*M := by omega
  calc
    _ = k*(4*(M+1)) := by ac_rfl
    _ ≤ k*(M*M) := Nat.mul_le_mul_left k b
    _ ≤ t := u

/-!
## The order of choices

The cited modular obstruction applies the common-radix argument with fine precision exponential in a fixed power of J and denominator bits b equal to the ceiling of the twentieth root of B. Thus b/q tends to zero superpolynomially. For fixed N the norm estimates and denominator loss give a lower spectral bound of tw minus a bounded error. Interpolation and the number of selected terms give an upper bound below tw by a positive constant times tg, up to a fixed polynomial in J and a logarithmic term in t. The crucial uniformity is that the polynomial's degree is independent of N. Choose N large enough that tg dominates that polynomial and then let J tend to infinity. Merely knowing a separate polynomial estimate for each N could fail to give a contradiction.

**Proposition 34.4 · Beating a fixed power.** Let J be at least two. If the exponent N is at least d+c+1, show that J to the power N dominates J to the power d times J to the power c times J.

**Proof.** Combine the three powers by the exponent addition rule and use monotonicity in the exponent. In the comparison above the first power can bound a fixed overhead and the second the reciprocal gap.
-/

theorem trcUniform (J d c N : Nat) (h : 2 ≤ J) (k : d+c+1 ≤ N) :
    J^d * J^c * J ≤ J^N := by
  rw [← Nat.pow_add, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by omega) k

/-!
The same section of the paper treats a second target congruent to the shared-index product, with additional size and accuracy assumptions. It also treats approximations through a finite prime. There the selected local points are outside the complex spectral theory. The proof lifts coefficients to restore divisibility and uses interpolation on complex sheets to obtain a spectral estimate for the correction. That theorem has its own uniformity and approximation hypotheses. The simple archimedean count of selected embeddings here would not justify a statement about arbitrary finite-place approximations.
-/

/-!
# 35. One network that almost wins everywhere

Return to a product Y of shared labels at a fixed finite set S of locations in the plane. Suppose a sum of m restricted wire networks gives an array Z in the same shape. Let m be positive. Some networks may have many more local coordinates than the target. Only the dimensions of their crossing wires will matter. Can we give a useful lower bound on the cost of one particular network in the presence of both errors?

**Figure 35 · Two constraints on the same sum.** One estimate comes from a selected network that nearly realizes every maximum. The other needs divisibility and a small norm remainder.

## A conditional estimate

Assume the two-error hypotheses of Chapter 9 with ε at most one half and b at most q. For each nontrivial cut C write L(C) for the largest of the m input loads. Choose one input W. Suppose that for every cut made by a line away from the stations,

L(C) ≤ load of W at C + η,

where η is a fixed nonnegative number of bits. It is sufficient that the inequality hold almost everywhere for the measure of Chapter 7. No test is needed at a direction with a tie in the projected order if the tied directions have measure zero.

For a fixed cut let r and R be the target and output flattening ranks. Chapter 17 gives r ≤ 16R. Rank subadditivity and monotonicity under restriction give R at most m times two raised to L(C). In particular R is positive. Taking logarithms and using the assumed inequality gives

log₂ r ≤ load of W at C + 4 + log₂ m + η.

This is an estimate for a single actual input. All hypotheses on the arithmetic were used on the sum Z, so no denominator bound on any individual restriction is needed.
-/

def capLoss (h slack : Nat) := 4+h+slack

/-!

**Proposition 35.1 · The pointwise estimate in bits.** Suppose r is at most sixteen times R, R is at most m times two raised to L, m is at most two raised to h, and L is at most u plus the slack. Then r is at most two raised to u plus the total loss in the exponent.

**Proof.** Replace R and m by their upper bounds. Move the factor sixteen into the exponent as four. Add the exponents and use the slack hypothesis. The integer h can be the ceiling of the logarithm when m is not itself a power of two.
-/

theorem capOne (r R m L u h s : Nat)
    (a : r ≤ 16*R) (d : R ≤ m*2^L)
    (e : m ≤ 2^h) (j : L ≤ u+s) :
    r ≤ 2^(u+capLoss h s) := by
  calc
    r ≤ 16*R := a
    _ ≤ 16*(2^h*2^L) := Nat.mul_le_mul_left _
      (Nat.le_trans d (Nat.mul_le_mul_right _ e))
    _ = 2^(4+(h+L)) := by
      rw [Nat.pow_add, Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      unfold capLoss
      omega)

/-!
## Integrate only where needed

Outside the interval of thresholds that separates the stations in a given direction, both loads are zero. Keep the loss off those two infinite tails. Integrating over the remaining interval and over a half-turn with the factor one half gives

w(Y) ≤ w(W) + Δ(S) (4 + log₂ m + η).

The left and first right terms are the integrated loads of shared-index products. The integral of the indicator of nontrivial thresholds is Δ(S). When S is a single point this argument gives zero on both sides, correctly allowing all nonzero local tensors to cost zero there.

For a finite exact version store rational cut masses after clearing a common denominator. A pair in the list below records a mass and two readings. Grouping thresholds leading to the same partition gives such a list on a triangle of rational side lengths. Irrational locations require an analytic integral or rigorous enclosing intervals. Rounding both sides to the nearest integer independently could reverse the desired comparison.
-/

abbrev CapRow := Nat × Nat × Nat

def capSum (g : CapRow → Nat) : List CapRow → Nat
  | [] => 0
  | p :: ps => p.1 * g p + capSum g ps

def capLeft (p : CapRow) := p.2.1
def capRight (p : CapRow) := p.2.2

/-!

**Theorem 35.2 · Integrate a uniform loss on a finite family.** If every row has its left reading bounded by its right reading plus k, the weighted sum of the left readings is bounded by that of the right readings plus k times the total mass.

**Proof.** For the first row multiply the comparison by its nonnegative mass. Add the induction hypothesis on the remaining rows. Distributivity combines the two payments into a single payment on the sum of masses. An empty list has no cost and no allowance.
-/

theorem capAll (ps : List CapRow) (k : Nat)
    (h : ∀ p ∈ ps, capLeft p ≤ capRight p + k) :
    capSum capLeft ps ≤ capSum capRight ps +
      capSum (fun _ => 1) ps * k := by
  induction ps with
  | nil => simp [capSum]
  | cons p ps ih =>
    have e := Nat.mul_le_mul_left p.1 (h p (by simp))
    rw [Nat.mul_add] at e
    have d := ih (by
      intro x hx
      exact h x (by simp [hx]))
    simp only [capSum,Nat.mul_one,Nat.add_mul]
    omega

/-!

**Exercise 35.3 · A rejection test.** In the three-four-five triangle seek one hundred independent shared bits at all three vertices. Suppose there are at most eight summands and one network is within two bits of the maximum on each cut. Under the error hypotheses of this chapter, can that network cost 545?

**Solution.** The target costs 600 and the total separating mass is six. The loss per cut is at most nine, made of four for rank stability, three for the number of summands and two for the choice of network. The cost must be at least 546. A claimed cost of 545 misses by one. No construction attaining 546 follows from this argument.
-/

theorem capReject (w : Nat)
    (h : 6*100 ≤ w + 6*capLoss 3 2) : 546 ≤ w := by
  unfold capLoss at h
  omega

/-!

**Exercise 35.4 · A rate obstruction.** Repeat the target n times, at fixed locations, and suppose the selected input saves at least one unit of cost per copy. The mass is six. Suppose h and s are integer bounds for the presentation bits and slack with twelve times their sum at most n. How large can n be?

**Solution.** Savings of n must fit in six times the loss. The variable part pays at most half n. The fixed part is twenty-four, so n cannot exceed forty-eight. This yields an explicit obstruction without needing a limit or assuming that the same input index is selected for different n.
-/

theorem capRate (n h s : Nat) (p : 12*(h+s) ≤ n)
    (g : n ≤ 6*capLoss h s) : n ≤ 48 := by
  unfold capLoss at g
  omega

/-!
# 36. A triangle as a research seminar

Keep the three-four-five placement and let A be the right angle, with AB of length three. Suppose we have a list of networks. A search for a witness for Chapter 35 could compare every edge separately across every pair of networks. That is a sufficient test and it can give a very poor answer. We will solve the optimal uniform test on this placement, then replace the uniform slack by its average.

## Compute three numbers per input

For one network denote by x,y,z the bits on AB, BC and AC. Allow parallel wires by adding their bit lengths. The three loads in order A,B,C are x+z, x+y and y+z. By Chapter 7 their masses are one, two and three. Each singleton partition occurs on a set of positive measure. Thus no line geometry remains hidden. Write M for the coordinatewise maximum of the load triples.

For each candidate take the three differences M minus its load vector. Denote the largest difference by s. The smallest possible uniform slack is the minimum of these s over candidates. Indeed each difference is an unavoidable lower bound for its candidate, and attaining their maximum suffices at all cuts. This costs two passes over the list. One pass finds the envelope. The next finds a candidate and verifies its three deficits. With logarithms of integer dimensions one can do the comparisons exactly by comparing products and ratios of integers.
-/

abbrev CapVec := Nat × Nat × Nat

def capLoads (x y z : Nat) : CapVec := (x+z,x+y,y+z)

def capSlack (m u : CapVec) :=
  max (m.1-u.1) (max (m.2.1-u.2.1) (m.2.2-u.2.2))

def capCost (u : CapVec) := u.1+2*u.2.1+3*u.2.2

/-!

**Lemma 36.1 · Exact feasibility.** The uniform slack is at most s exactly when every coordinate of the target triple is at most the corresponding candidate coordinate plus s.

**Proof.** A maximum has an upper bound exactly when all the entries have that bound. In each coordinate translate a bound on a positive part into a bound after addition. This equivalence still holds if the candidate exceeds the proposed target in some coordinates.
-/

theorem capFeasible (m u : CapVec) (s : Nat) :
    capSlack m u ≤ s ↔
    m.1 ≤ u.1+s ∧ m.2.1 ≤ u.2.1+s ∧
      m.2.2 ≤ u.2.2+s := by
  unfold capSlack
  omega

/-!
## When local comparisons mislead

Consider networks with bit triples (6,0,6) and (0,5,0). Each positive entry can be realized by a wire of the corresponding power of two. The first candidate lacks the entire five-bit edge BC, but supplies more across both incident cuts by different wires. Its loads dominate the second candidate everywhere. Thus a rule requiring domination edge by edge can fail even when a uniform slack of zero is available.

**Exercise 36.2 · Replace one long wire.** Compute the triples for these networks. If the edge BC in the second network grows to seven bits, find the new best uniform slack and identify a minimizing candidate.

**Solution.** The two original triples are (12,6,6) and (0,5,5). At seven bits the envelope becomes (12,7,7). The first candidate loses one on two cuts and nothing on the third. The second loses twelve at A. The smallest uniform slack is one.
-/

theorem capReplace :
    capSlack (capLoads 0 5 0) (capLoads 6 0 6) = 0 ∧
    capSlack (12,7,7) (capLoads 6 0 6) = 1 ∧
    capSlack (12,7,7) (capLoads 0 7 0) = 12 := by
  decide

/-!
## Paying the actual deficit

The proof of Chapter 35 also works with a nonnegative function of the cut in place of η. For a fixed candidate use the exact difference of the envelope and the candidate load. Its integral is the cost of the envelope minus the cost of the candidate. The envelope need not be one of the inputs. Among the inputs, minimizing this integral amounts to maximizing ordinary cost, since the subtracted reference is fixed.

This observation also identifies the limit of the refinement. Adding this exact deficit back to the cost of the chosen candidate always gives the same envelope cost. A useful consequence about an actual input therefore requires a separate upper estimate for the deficit. In a family of problems one might prove that the deficit is small compared with the number of requested copies.
-/

def capGap (m u : CapVec) :=
  (m.1-u.1)+2*(m.2.1-u.2.1)+3*(m.2.2-u.2.2)

/-!

**Proposition 36.3 · Gap identity.** When the envelope bounds the three readings, the cost of the candidate plus its weighted gap equals the envelope cost. The gap is at most six times the uniform slack.

**Proof.** Each positive part is now an ordinary difference. Use linearity with weights one, two and three to get the identity. Bound each difference by the largest of the three and sum the weights to obtain the inequality.
-/

theorem capCompare (m u : CapVec)
    (h : u.1 ≤ m.1) (j : u.2.1 ≤ m.2.1)
    (k : u.2.2 ≤ m.2.2) :
    capCost u + capGap m u = capCost m ∧
    capGap m u ≤ 6*capSlack m u := by
  unfold capCost capGap capSlack
  omega

/-!

**Exercise 36.4 · Two different best choices.** Compare the two inputs consisting of four bits on AB and three bits on BC respectively. Which minimizes uniform slack? Which minimizes integrated gap? Can this distinction persist at arbitrary scale?

**Solution.** The triples are (4,4,0) and (0,3,3). The envelope is (4,4,3). The first input has uniform slack three and gap nine. The second has uniform slack four and gap six. Thus the first wins the uniform test and the second wins the average test. Scaling both bit counts by the same positive integer preserves both strict comparisons. Even very large networks may force us to choose which estimate matters.
-/

theorem capTwoOptima (n : Nat) (h : 0 < n) :
    let m : CapVec := (4*n,4*n,3*n)
    let u := capLoads (4*n) 0 0
    let v := capLoads 0 (3*n) 0
    capSlack m u < capSlack m v ∧ capGap m v < capGap m u := by
  simp only [capSlack,capLoads,capGap]
  omega

/-!
## A further investigation

For n copies, suppose a single candidate loses at most a constant on every cut except those in a set of separating lines of mass at most one divided by the square root of n. Suppose also that every deficit is at most ten times n. Splitting the integral bounds the gap by the constant times total mass plus ten times the square root of n. Dividing by n gives zero in the limit. If the logarithm of the number of summands is also sublinear, Chapter 35 with this integrated gap rules out a fixed positive saving per copy.

On a fixed finite placement that argument contains a simplification. There are only finitely many cut classes of positive mass. Any class with excessive deficit must lie, up to null sets, inside the exceptional set, because its deficit is constant on the class. Eventually that set is too small to contain even one such class. For a changing placement this minimum mass can shrink. A worthwhile problem is to obtain bounds uniform in the placement under a separation or angle hypothesis. Even then the number of stations, the diameter and the mass of the exceptional set must all be tracked. This question illustrates why an estimate for each fixed diagram may fail to control a sequence of diagrams.
-/
/-!
# 37. Reading guide and subject index

The same notation can mean different things in the literature on approximation. Before using a theorem, specify the scalar field, the output basis, the topology or congruence used for accuracy, the allowed local maps and the way the price of several summands is combined. A bound for exact restriction does not automatically survive a limit. A bound at one absolute value can be silent at a different one.

## A map of the primary source

OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), preprint dated December 11, 2026, is the central reference. The source contains the proofs of results taken here as external inputs as well as developments outside the scope of this companion. When checking a formula use the dated manuscript and its stated normalizations.

Start with Section 2, alongside Chapters 9–17. Write a ledger with a row for the chosen block, a row for the kernel and a row for the minor. In each row identify the dimension, the norm information and the integrality information. Check where the power of two in the correction cancels a possible contribution of the denominator. Then repeat the calculation with q equal to one to see why the sign of the logarithmic margin matters.

Next read the planar theorem in Section 1 and the definitions in Section 3. Keep Chapters 18–26 open. The comparison needs a compatible family of spectral points. Choosing independent points after every move does not supply such a family. In Sections 4–8 track which steps are local in a flat and which control a region by its boundary. Compare the shared-index estimate in Section 8 with the explicitly conditional argument of Chapter 35. Our requirement of a single near-maximizing input is absent from the whole-plane theorem.

Sections 9–15 develop the internal network arguments. For a reading seminar assign separate reports on the dimension reduction, the compression step and the recovery of the original input. Require each report to say what is preserved exactly and which expenditure is asymptotically small. A local construction that is inexpensive once may cease to be inexpensive after replication. An iteration argument must control that accumulation.

Section 16 is the source for the applications to simultaneous approximation at places discussed in Chapter 34. Read the archimedean argument first and locate the estimates uniform in the auxiliary exponent. Then identify what must change at a finite place. For a subsequent treatment compare OpenAI’s [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026). Keep the quantifiers from the specific version of the theorem you are applying.

## Background for two transitions

For asymptotic comparison, start with Volker Strassen’s The asymptotic spectrum of tensors in the Journal für die reine und angewandte Mathematik, volume 384. Then read Matthias Christandl, Péter Vrana and Jeroen Zuiddam, [Universal points in the asymptotic spectrum of tensors](https://arxiv.org/abs/1709.07851). The basic test is to determine which operations a spectral point turns into addition, which into multiplication and which into an inequality. The spatial compatibility used in Chapter 20 introduces additional data.

For lattices under the trace pairing, see Andrew Sutherland, [Dedekind extensions](https://math.mit.edu/classes/18.785/2016fa/LectureNotes5.pdf), MIT 18.785, Lecture 5. Compute the dual of a two-element basis by inverting its Gram matrix and verify every pairing before using a coordinate bound. Chapter 29 is a model for this computation.

## Subject index by chapter

**A–D.** Absolute value 28, 34. Adelic comparison 33–34. Approximation 9–17, 24–26. Block selection 11. Compatible family 18–22. Correction 9–16, 30. Cut integral 5–8, 17, 35–36. Denominator 9, 13–16, 24–26, 28–32. Determinant 12–16. Diagonal tensor 1–4. Diameter 19, 24. Direct sum 2, 8, 21.

**E–M.** Embedding 27–30, 34. Envelope 8, 22, 35–36. Exceptional directions 6–7, 36. Field trace 27–34. Flattening 3–4, 10–17. Frobenius norm 3, 9–12. Half perimeter 6–7, 19. Interpolation 31–34. Kernel 12. Lattice 9, 13, 28–30. Local map 2. Minor 13–15. Multiplier 30, 33–34.

**N–Z.** Network 4–8, 23, 35–36. Place 28, 34. Planar spectral theorem 24. Product of shared indices 1, 3–7, 24. Projection 5–7. Rank 3–4, 10–17. Restriction 2, 18. Singular values 3, 10–12. Spectral point 18–26. Tensor power 17, 25. Trace dual 29. Two errors 9–17, 24–26. Weight 6–8, 19–22. Wire 1, 4, 20, 35–36.
-/

end ATG
