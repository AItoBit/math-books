import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

namespace A26

/-!
# Representations of Finite Groups of Lie Type

Start with the projective line over the field with three elements. Its points are three affine coordinates and a point at infinity. The elementary matrices that add one coordinate to another act by permutations. When we assign a coordinate to every point and let those permutations reorder the coordinates, we obtain a first model of a representation.

# 1. The action of a unipotent matrix

Write the affine point x as the line through the vector with coordinates x and one. Write infinity for the line through the vector with coordinates one and zero. We will use only the upper triangular matrix that adds the second coordinate to the first and leaves the second unchanged. On an affine point this adds one to x, using arithmetic modulo three. It fixes infinity. In the code we name each point directly, so its action is given by four clauses.

A column is an assignment of an integer to each point. Pulling a column back by a permutation means that at each point we read the old column at the moved point. Let U be the operation on columns corresponding to the given matrix. The pointwise notation is useful because we will compare columns by their value at every point.
-/

inductive P1 where
  | zero | one | two | infinity
  deriving DecidableEq

open P1

def shift : P1 → P1
  | zero => one
  | one => two
  | two => zero
  | infinity => infinity

abbrev Column := P1 → Int

def U (w : Column) : Column := fun p => w (shift p)

/-!
**Theorem 1.1 · An element of order three.** Applying U three times returns every column to itself. Neither a single application nor two applications fix every column.

**Proof.** At each of the three affine points, the shift passes through the other two and returns to the first. At infinity every shift is trivial. Thus at any point the value after three operations is the original value. To distinguish the first and second powers from the identity, use the column with a one at zero and a zero elsewhere. At zero both powers read a zero, whereas the original column reads one. The same single column witnesses both strict inequalities.
-/

theorem orderThree :
    (∀ w, U (U (U w)) = w) ∧
      ∃ w, U w ≠ w ∧ U (U w) ≠ w := by
  constructor
  · intro w
    funext p
    cases p <;> rfl
  · refine ⟨fun p => if p = zero then 1 else 0, ?_, ?_⟩
    all_goals
      intro h
      have atZero : (0 : Int) = 1 := congrFun h zero
      exact (by decide : (0 : Int) ≠ 1) atZero

/-!
**Exercise 1.2 · Fixed columns.** Show that a column is fixed by U exactly when its three affine values are equal. Explain what the theorem requires at infinity.

**Solution.** Evaluating a fixed column at zero identifies the values at one and zero, and evaluating at one identifies those at two and one. For the converse check each point. At zero and one use the two equalities in reverse. At two use their composition to compare the value at zero with that at two. At infinity both sides just evaluate the same column at infinity, so no equation with an affine value is required. This describes the space fixed by the indicated element. Other matrices can impose additional conditions.
-/

theorem fixed (w : Column) :
    U w = w ↔ w zero = w one ∧ w one = w two := by
  constructor
  · intro h
    exact ⟨(congrFun h zero).symm, (congrFun h one).symm⟩
  · rintro ⟨h01,h12⟩
    funext p
    cases p with
    | zero => exact h01.symm
    | one => exact h12.symm
    | two => exact h01.trans h12
    | infinity => rfl

/-!
# 2. A second generator

The first matrix fixes infinity. To move between infinity and an affine point use the determinant-one matrix that sends a coordinate pair (a,b) to the pair (-b,a). It exchanges zero and infinity. On a nonzero affine coordinate it acts as negative reciprocal. In the field with three elements, this interchanges one and two. Name that permutation turn and use V for the corresponding pullback operator.

A column fixed by both U and V should be unchanged throughout the orbit that these operations generate. We can compare this expectation directly with the equations on coefficients. It matters that the second matrix joins infinity to the orbit of the first, irrespective of how it permutes the other points.
-/

def turn : P1 → P1
  | zero => infinity
  | one => two
  | two => one
  | infinity => zero

def V (w : Column) : Column := fun p => w (turn p)

/-!
**Theorem 2.1 · Common fixed columns.** A column is fixed by both U and V exactly when it is constant on the four projective points.

**Proof.** U forces the three affine values to be equal. Evaluate V at zero. Since turn sends zero to infinity, the fixed column has equal values at infinity and zero. Choose the value at zero as the common constant. Conversely if every entry has the same value then evaluating at any moved point has that value as well. Equality at each point gives both operator equalities. This is an orbit argument carried out on four coordinates.
-/

theorem commonFixed (w : Column) :
    U w = w ∧ V w = w ↔ ∃ k : Int, ∀ p, w p = k := by
  constructor
  · intro h
    obtain ⟨h01,h12⟩ := (fixed w).mp h.1
    refine ⟨w zero, ?_⟩
    intro p
    cases p with
    | zero => rfl
    | one => exact h01.symm
    | two => exact (h01.trans h12).symm
    | infinity => exact congrFun h.2 zero
  · rintro ⟨k,h⟩
    constructor <;> funext p
    · exact (h (shift p)).trans (h p).symm
    · exact (h (turn p)).trans (h p).symm

/-!
We can now ask when a column splits as a common fixed column and a fluctuation having total zero. Write total for the sum of its four entries.
-/

def total (w : Column) : Int := w zero + w one + w two + w infinity

def Decomposes (w : Column) : Prop :=
  ∃ (u r : Column), U u = u ∧ V u = u ∧ total r = 0 ∧
    ∀ p, w p = u p + r p

/-!
**Exercise 2.2 · When can we subtract a mean?** Show that a decomposition of this kind over the integers exists exactly when the total is an integer multiple of four.

**Solution.** In any decomposition, the common fixed column has some constant value k by the theorem. Its total is four times k. The residual contributes zero, so the total of the original is four times k. Conversely, given such a k, take the constant column k and subtract k from the original entry at each point. The constant is fixed by both operators and the residual has zero total because four copies of k were removed. Their pointwise sum recovers the original. The divisibility condition is an integral obstruction to taking a mean, even though the permutation action is defined without division.
-/

theorem mean (w : Column) : Decomposes w ↔ ∃ k : Int, total w = 4*k := by
  constructor
  · rintro ⟨u,r,hu,hv,hr,hw⟩
    obtain ⟨k,hk⟩ := (commonFixed u).mp ⟨hu,hv⟩
    refine ⟨k, ?_⟩
    simp only [total] at hr ⊢
    simp only [hw, hk]
    omega
  · rintro ⟨k,hk⟩
    refine ⟨fun _ => k, fun p => w p-k, rfl, rfl, ?_, ?_⟩
    · simp only [total] at hk ⊢
      omega
    · intro p
      change w p = k + (w p - k)
      omega

/-!
# 3. The subspace of zero mass

The full space of columns contains the constant direction. It also contains the columns of total zero. We can distinguish these two constructions by the transformations they respect. Constant columns are fixed pointwise. A column of total zero can move nontrivially, while remaining in the same collection.

The total is a sum over all projective points. Pullback reorders that sum. This gives an invariant map from columns to integers carrying the trivial action, in which every operation acts as the identity. We verify the two generator equalities directly.
-/

/-!
**Proposition 3.1 · The total is preserved.** The operations U and V each preserve the total of every column.

**Proof.** U cycles the first three summands and keeps the fourth. V exchanges the first and fourth and exchanges the middle two. Addition of integers is commutative and associative, so either rearrangement has the same total. Each point occurs exactly once in the original and the moved list of terms.
-/

theorem totalInvariant (w : Column) :
    total (U w) = total w ∧ total (V w) = total w := by
  constructor <;> simp only [total,U,V,shift,turn] <;> omega

/-!
**Exercise 3.2 · An invariant collection with a moving point.** Show that the zero-mass columns are carried into themselves by both generators. Exhibit one zero-mass column that is moved by both generators.

**Solution.** After applying either generator the total retains its old value, so zero remains zero. For a witness use the column taking one at zero, minus one at one, and zero at the other points. Its total is zero. Evaluating U of the column at zero reads minus one, while V at zero reads the value at infinity, which is zero. Both differ from the original value one at zero. This separates invariance of a space from invariance of each of its elements.
-/

theorem zeroMassMoves :
    (∀ w, total w = 0 → total (U w) = 0 ∧ total (V w) = 0) ∧
    ∃ w, total w = 0 ∧ U w ≠ w ∧ V w ≠ w := by
  constructor
  · intro w h
    exact ⟨(totalInvariant w).1.trans h, (totalInvariant w).2.trans h⟩
  · let w : Column := fun p =>
      match p with
      | zero => 1
      | one => -1
      | _ => 0
    refine ⟨w,rfl,?_,?_⟩
    · intro h
      have h' : (-1 : Int) = 1 := congrFun h zero
      omega
    · intro h
      have h' : (0 : Int) = 1 := congrFun h zero
      omega

end A26
