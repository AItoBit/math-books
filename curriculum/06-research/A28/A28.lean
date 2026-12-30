import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Tensor Rank

Decompositions, obstructions and degenerations

AItoBit Mathematics Series · Research · A28 · Working edition

# Preface

How much can one save by computing several products together? A student first meets this question in elementary algebra. A coefficient of a product of two polynomials is a sum of products, and computing every term separately is easy to specify. It takes imagination to discover a shorter formula. It takes a different argument to show that a shorter formula is impossible.

Tensor rank puts those questions in a common language. An upper bound is an identity. A lower bound is an obstruction to every identity of a certain size. The two sides can look so different that it takes care to ensure they concern the same object. Throughout the book we will keep track of what counts as a term, which indices may be grouped, and whether equality is required before or after taking a limit.

The cover shows the three fibers through one entry of a small array. Our first question is how much those fibers can tell us about the other entries. By the end we will have met examples in which a few values recover an array, examples in which an entire flattening test misses the answer, and examples where exact equality at a single parameter costs more than equality at all nearby nonzero parameters.

## Who should read this book

The curriculum lists A9, Lie Algebras, G7, Algebraic Varieties, and D14, Computational Complexity. Use the language of structure constants from algebra, the distinction between a parameterized set and its closure from geometry, and the habit of specifying a cost model from complexity theory. The concrete arguments require linear algebra, finite sums, induction and comfort with quantified statements. A first reading can focus on the mathematical text before exploring the code.

We use rational scalars. This gives exact division away from zero and lets the reader check examples without numerical tolerances. Statements about integer counts are kept in natural numbers where possible. Each tensor is a table with a specified index type for each factor. Finite dimensions may vary from theorem to theorem. When a list is meant to enumerate a whole type without repetition, look for both completeness and the condition excluding duplicates.

There are intentional boundaries. The rank of an abstract tensor over a different field may require a different argument. In the geometric chapters we state precisely which parameterized families are admitted. Complexity costs for bilinear maps count products between linear forms. They do not model memory traffic or the cost of rational arithmetic.

## Four routes into the subject

For a linear algebra seminar read Chapters 1–8 and then the comparison chapters at the end. Keep an example with two values in each mode at hand. Try to prove one upper and one lower bound each week. Ask how a claim changes when the index sets are infinite but the presentation is required to be finite.

For an algebra seminar read Chapters 9–16 after the basic definitions and then Chapter 33. Compare an array of structure constants with the program that uses it. Treat a proposed recoding as part of the mathematical object under discussion. Which maps have inverses, and which are allowed to discard information?

For an extremal combinatorics seminar read Chapters 17–24 followed by Chapter 34. Begin with a small table of allowed triples. A set of occupied diagonal entries can be misleading if other occupied entries mix their coordinates. Pay special attention to how the hypotheses of the diagonal bound are obtained.

For a geometry seminar begin with Chapters 1–5 and 25–32, then turn to Chapter 35. Compare a pencil of matrices with a curve of cubes. At which parameter values do you have a short decomposition? At which do you have a formula for every entry? In the reconstruction proof those are distinct inputs.

## Working with the formal text

The Lean 4 source is the book. Exposition is written as Verso documentation, interspersed with the definitions and proofs it discusses. The printed and reflowable editions preserve that order. A line marked Lean after each mathematical proof lists the associated theorem declarations, including supporting results. Exercises have their own hints, solutions and declaration lists. The source package has a proof coverage table and a reverse index by declaration, with links to the code and the print pages.

At a theorem, read the binders before the proof. A type variable may admit far more examples than a diagram suggests. A function on a product type has a different domain from a collection of functions on its components. Observe whether a proof requires a value or a proof of its existence. Many useful bounds here are witnessed by explicit lists, but the existence of a shortest list is a different kind of assertion.

When a code block ends in an arithmetic tactic, inspect the equalities already present in the proof state. The interesting step is frequently an earlier choice of substitution or pivot. For a computation by cases, inspect which indices are enumerated. For an induction, identify what remains arbitrary when the induction hypothesis is applied. These habits make it easier to adapt an argument to a new format.

Every numbered argument and worked solution is accompanied by a checked proof. The correspondence between an informal description and a formal statement deserves separate mathematical review. Readings at the end of the book point to results beyond the scope of the formal development. The research seminar proposes investigations and does not assume their outcomes.
-/

/-!
# 1. Three fibers through a point
-/

namespace A28.Rank

/-!
Suppose a laboratory records a rational response for each combination of specimen, instrument and time. A particularly simple explanation would assign a single factor to each specimen, one to each instrument and one to each time. To reproduce an observation we would multiply its three factors. Can we recognize data of this form from the table of responses itself? Can we write down a witness without knowing the original factors?

We begin with an exact question. An entry means a rational number, without rounding, error bars or a hidden tolerance. A test for an exact product is not a test of whether a product model is statistically appropriate. This separation matters even for the smallest examples, since the arguments below use both equality to zero and cancellation of a nonzero entry.

## Arrays and pure expressions

For index types $`I,J,K` write an array $`T` as a function of three successive arguments with values in $`\mathbb Q`. For finite index sets this is our coordinate model of a third order tensor. We also allow infinite index types. There the ambient object is the whole space of arrays, and we will impose a finite expansion explicitly when we need one. We do not identify the whole function space with an algebraic tensor product.

A term consists of three functions $`x,y,z` on the respective index types. Its realization is the array

$$`[x,y,z](i,j,k)=x(i)y(j)z(k).`

Call an array pure if it admits such a presentation. Our convention permits a zero factor. When we discuss rank one we will separately require a nonzero array. Write $`O` for the everywhere zero array and take addition and scaling of arrays pointwise. A fiber in a given direction means the function obtained by varying just the index in that direction.
-/

abbrev Cube (I J K : Type) := I → J → K → Rat

structure Term (I J K : Type) where
  x : I → Rat
  y : J → Rat
  z : K → Rat

variable {I J K : Type}

def atom (p : Term I J K) : Cube I J K :=
  fun i j k => p.x i * p.y j * p.z k

def pureForm (T : Cube I J K) : Prop :=
  ∃ p, T = atom p

def blank : Cube I J K := fun _ _ _ => 0

def plus (S T : Cube I J K) : Cube I J K :=
  fun i j k => S i j k + T i j k

def scale (a : Rat) (T : Cube I J K) : Cube I J K :=
  fun i j k => a * T i j k

def stretch (a : Rat) (p : Term I J K) : Term I J K :=
  { p with x := fun i => a * p.x i }

/-!
*Proposition 1.1.* Scaling the first factor scales the realization by the same scalar. The sum of two terms sharing their second and third factors is realized by adding their first factors. Both assertions hold with arbitrary index types.

*Proof.* Use function extensionality in the three arguments. On a given entry move the scalar outside the product by associativity. For the sum distribute the multiplication by the common second and third entries over the sum of the first entries. Neither computation compares the index types or requires choosing a distinguished element of one of them.

*Lean.* atomStretch, joinFirst.
-/

theorem atomStretch (a : Rat) (p : Term I J K) :
    atom (stretch a p) = scale a (atom p) := by
  funext i j k
  simp only [atom, stretch, scale]
  grind

theorem joinFirst (x u : I → Rat)
    (y : J → Rat) (z : K → Rat) :
    plus (atom ⟨x,y,z⟩) (atom ⟨u,y,z⟩) =
    atom ⟨fun i => x i + u i,y,z⟩ := by
  funext i j k
  simp only [plus, atom]
  grind

/-!
## Reconstructing from an anchor

Fix an anchor $`(a,b,c)` and put $`s=T(a,b,c)`. The three fibers through this point are our proposed measurements. The following identity compares an arbitrary entry to the measurements, with no division in the test.

$$`\begin{aligned} T(i,j,k)s^2&=T(i,b,c)\,T(a,j,c)\\ &\qquad{}\cdot T(a,b,k). \end{aligned}`

We call this the anchor identity at $`(a,b,c)`. Its usefulness depends on the anchor value. We will use a nonzero one for reconstruction, while the identity itself has a meaning at every anchor.
-/

def anchored (T : Cube I J K) (a : I) (b : J)
    (c : K) : Prop :=
  ∀ i j k, T i j k * (T a b c * T a b c) =
    T i b c * T a j c * T a b k

def fibers (T : Cube I J K) (a : I) (b : J)
    (c : K) : Term I J K :=
  ⟨fun i => T i b c / (T a b c * T a b c),
   fun j => T a j c,
   fun k => T a b k⟩

/-!
*Theorem 1.2.* Every pure array satisfies the anchor identity everywhere. At any specified nonzero anchor the identity is also sufficient for purity. The three fibers give a presentation by dividing the first fiber by $`s^2` and leaving the others unchanged.

*Proof.* Substitute a pure presentation into the two sides. Both products contain $`x(i),y(j),z(k)` once and $`x(a),y(b),z(c)` twice, counted with multiplicity even at coincident indices. Commutativity gives equality.

Conversely put $`d=s^2`. With $`s` nonzero, division of the first fiber by $`d` is legitimate. Multiply the proposed realization by $`d` at each entry. The denominator cancels, leaving exactly the right side of the anchor identity. This is the desired entry times $`d`. Cancel the common nonzero factor and use function extensionality to obtain equality of arrays.

*Lean.* necessary, recover, anchorTest.
-/

theorem necessary (T : Cube I J K) (h : pureForm T)
    (a : I) (b : J) (c : K) : anchored T a b c := by
  obtain ⟨p,rfl⟩ := h
  intro i j k
  simp only [atom]
  grind

theorem recover (T : Cube I J K) (a : I) (b : J) (c : K)
    (nz : T a b c ≠ 0) (h : anchored T a b c) :
    T = atom (fibers T a b c) := by
  funext i j k
  have e := h i j k
  let d := T a b c * T a b c
  have nd : d ≠ 0 := by unfold d; grind
  have hd := Rat.div_mul_cancel (a := T i b c) nd
  change T i j k * d = _ at e
  change T i j k =
    T i b c / d * T a j c * T a b k
  grind

theorem anchorTest (T : Cube I J K)
    (a : I) (b : J) (c : K) (nz : T a b c ≠ 0) :
    pureForm T ↔ anchored T a b c :=
  ⟨fun h => necessary T h a b c,
   fun h => ⟨_,recover T a b c nz h⟩⟩

/-!
*Corollary 1.3.* Two pure arrays with identical fibers through the same anchor agree everywhere if the first has a nonzero anchor value.

*Proof.* Compare the first fibers at the anchor to transfer nonvanishing to the second array. The first fibers and the denominators in the reconstruction formulas now agree. The remaining factors agree by the other two fiber hypotheses. Apply Theorem 1.2 to both pure arrays and compare the recovered products entry by entry.

*Lean.* determined.
-/

theorem determined (S T : Cube I J K)
    (hs : pureForm S) (ht : pureForm T)
    (a : I) (b : J) (c : K) (nz : S a b c ≠ 0)
    (x : ∀ i, S i b c = T i b c)
    (y : ∀ j, S a j c = T a j c)
    (z : ∀ k, S a b k = T a b k) : S = T := by
  have nt : T a b c ≠ 0 := by rw [← x]; exact nz
  have l := recover S a b c nz (necessary S hs a b c)
  have r := recover T a b c nt (necessary T ht a b c)
  refine l.trans (Eq.trans ?_ r.symm)
  funext i j k
  simp only [atom, fibers, x, y, z]

/-!
For a different view of equations characterizing low rank, see the discussion of the Segre variety in Buczyński, Ginensky and Landsberg \[A-Segre\]. In those questions one studies polynomial equations and the geometric objects they define. Here we want a particular rational presentation with checkable entries. The assumption on the anchor in Theorem 1.2 is part of the data of that construction.

There are two distinct experimental questions behind Corollary 1.3. In one, the manufacturer promises that every table supplied is pure and the laboratory wants to identify the table. In the other, the laboratory must audit that promise. The reconstruction statement uses the promise twice. A comparison with a reconstructed entry, on the other hand, can be made at a location outside the observed fibers. The theorem gives an exact specification of which equalities would have to be checked across the entire table to certify the promise at a chosen nonzero anchor.

*Figure 1. Three fibers and their common entry.*

Hold two indices fixed along each colored line. The middle entry is the proposed anchor. The nonvanishing condition in Theorem 1.2 is essential.

## Exercises

*Exercise 1.1.* Show that a pure array can have two different factorizations whose first factors differ at every coordinate, even for a single index value in each direction.

*Hint.* Move a multiplier from one factor to the next.

*Solution 1.1.* Multiplying either of the first two factors by the same scalar gives the same realized array, by rearranging products. On singleton types start with three factors equal to one and use multiplier two. In the first presentation the first factor is two and in the second it is one. The realized value in both is two.

*Lean.* shiftWeight, twoPresentations.
-/

theorem shiftWeight (a : Rat) (p : Term I J K) :
    atom (stretch a p) =
    atom {p with y := fun j => a * p.y j} := by
  funext i j k
  simp only [atom, stretch]
  grind

def ones : Term Unit Unit Unit :=
  ⟨fun _ => 1,fun _ => 1,fun _ => 1⟩

theorem twoPresentations :
    ∃ p q : Term Unit Unit Unit,
      atom p = atom q ∧ atom p () () () = 2 ∧
      ∀ i, p.x i ≠ q.x i := by
  refine ⟨_,_,shiftWeight 2 ones,?_,?_⟩
  · simp [atom, stretch, ones]
  · intro i
    simp only [stretch, ones]
    grind

/-!
*Exercise 1.2.* Can the identity at a zero anchor certify purity? Construct a counterexample with Boolean indices.

*Hint.* Support the array away from the three measured fibers, using two entries that will violate the test at a different anchor.

*Solution 1.2.* Put ones at $`(1,1,0)` and $`(0,1,1)` and zeros elsewhere. At the origin every first fiber value vanishes and so does the anchor, making both sides zero. At the first supported triple as anchor, test the second supported triple. The left side is one and the right side is zero. Necessity in Theorem 1.2 rules out purity.

*Lean.* blindSpot.
-/

def twin (i j k : Bool) : Rat :=
  if j && (i != k) then 1 else 0

theorem blindSpot :
    anchored twin false false false ∧ ¬ pureForm twin := by
  constructor
  · intro i j k
    simp [twin]
  · intro h
    have e := necessary twin h true true false
      false true true
    simp [twin] at e

/-!
# 2. Lists of terms and finite expansions

A failed product test leaves open the possibility of several additive contributions. We need to distinguish the length of one proposed description from the least length that could describe the same data. This chapter treats proposed descriptions. We will prove an upper bound which requires only two index sets to be finite and can exploit partial support on those sets.

A decomposition will be a list. This choice retains an order in which we can inspect, transform and combine the terms. The order gives a first term for induction. Duplicates are permitted, and we include neither a normalization rule on the factors nor a requirement that the displayed terms be nonzero. Thus an empty list, a list of vanishing terms and a list whose contributions cancel are all candidates when the target is zero.

## Accounting for a presentation

Write $`E(L)` for the realization of a list $`L`. For an empty list set $`E([])=O`. For a first term $`p` and remaining list $`L`, set $`E(p::L)=[p]+E(L)`. We write $`[p]` for the pure array of the term. A presentation of $`T` is a list satisfying $`E(L)=T` as functions, including at indices outside any region emphasized in the proposed description. Write $`U(T,r)` for the existence of a presentation with length at most $`r`.
-/

abbrev Terms (I J K : Type) := List (Term I J K)

def expand : Terms I J K → Cube I J K
  | [] => blank
  | p :: ps => plus (atom p) (expand ps)

def upper (T : Cube I J K) (r : Nat) : Prop :=
  ∃ ps, expand ps = T ∧ ps.length ≤ r

/-!
*Lemma 2.1.* A singleton realizes its term. Concatenating lists adds their realizations. In particular presentations with bounds $`r,s` for $`S,T` give one with bound $`r+s` for $`S+T`.

*Proof.* The singleton identity is addition of zero at every entry. Induct on the first list for concatenation. With no terms there, the right side adds zero to the second realization. Otherwise pull out the first term, use induction on the rest and reassociate the three values at any given entry. The length of a concatenation is the sum of the lengths, so addition of the two length inequalities gives the promised upper bound.

*Lean.* single, appendValue, upperPlus.
-/

theorem single (p : Term I J K) :
    expand [p] = atom p := by
  funext i j k
  simp [expand, blank, plus] <;> grind

theorem appendValue (ps qs : Terms I J K) :
    expand (ps ++ qs) = plus (expand ps) (expand qs) := by
  induction ps with
  | nil =>
    funext i j k
    simp [expand, plus, blank] <;> grind
  | cons p ps ih =>
    rw [List.cons_append, expand, ih, expand]
    funext i j k
    unfold plus
    grind

theorem upperPlus (S T : Cube I J K) (r s : Nat)
    (h : upper S r) (g : upper T s) :
    upper (plus S T) (r+s) := by
  obtain ⟨ps,rfl,hp⟩ := h
  obtain ⟨qs,rfl,hq⟩ := g
  exact ⟨ps ++ qs,appendValue ps qs,
    by rw [List.length_append]; omega⟩

/-!
## A rectangle of fibers

For an index $`a` let $`e_a(i)` be one if $`i=a` and zero otherwise. To form such vectors as explicit functions assume equality on the relevant types can be decided. For a pair $`(a,b)` take the term

$$`p_{ab}=(e_a,e_b,T(a,b,-)).`

In this notation the last factor is the entire third fiber. Given lists $`A,B` of first and second indices, build a strip of terms for a fixed $`a` by running through $`B`, then concatenate the strips for $`a` in $`A`. The letter rectangle will refer to the set of pairs with first index in $`A` and second in $`B`. No order on either index type is assumed.
-/

def pulse [DecidableEq I] (a i : I) : Rat :=
  if i = a then 1 else 0

section
variable [DecidableEq I] [DecidableEq J]

def strip (T : Cube I J K) (a : I) (ys : List J) :
    Terms I J K :=
  ys.map fun b => ⟨pulse a, pulse b, T a b⟩

def rectangle (T : Cube I J K) (xs : List I)
    (ys : List J) : Terms I J K :=
  xs.flatMap fun a => strip T a ys

/-!
*Lemma 2.2.* The rectangle list has length $`|A||B|`, with repetitions counted. If the second list contains no repetitions, the realization of the strip for $`a` has entry $`T(i,j,k)` when $`i=a` and $`j` belongs to the second list, and zero otherwise.

*Proof.* Each strip has length $`|B|` by construction. Induction over the first list now adds $`|B|` at each step. For the entry calculation induct over the second list. The empty strip contributes zero. For first element $`b` of the second list, the term $`p_{ab}` vanishes unless $`i=a` and $`j=b`. In the matching case its entry is $`T(i,j,k)`, and $`b` is absent from the remaining list. In all other cases the inductive answer for the remaining list supplies exactly the desired value.

*Lean.* rectangleSize, stripEntry.
-/

theorem rectangleSize (T : Cube I J K) (xs : List I)
    (ys : List J) :
    (rectangle T xs ys).length = xs.length * ys.length := by
  unfold rectangle
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [strip, Nat.succ_mul, Nat.add_comm]

theorem stripEntry (T : Cube I J K) (a : I)
    (ys : List J) (nd : ys.Nodup) (i : I) (j : J) (k : K) :
    expand (strip T a ys) i j k =
    if i = a ∧ j ∈ ys then T i j k else 0 := by
  induction ys with
  | nil => simp [strip, expand, blank]
  | cons b ys ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    change plus (atom ⟨pulse a,pulse b,T a b⟩)
      (expand (strip T a ys)) i j k = _
    rw [plus, ih tail]
    by_cases e : i = a
    · subst i
      by_cases f : j = b
      · subst j
        simp [atom, pulse, miss] <;> grind
      · simp [atom, pulse, f] <;> grind
    · simp [atom, pulse, e] <;> grind

/-!
*Theorem 2.3.* Suppose $`A,B` have no repetitions. The rectangle realization agrees with $`T` over the rectangle and vanishes elsewhere. Consequently if $`T` is zero whenever its first pair of indices is outside the rectangle, then $`U(T,|A||B|)`.

*Proof.* Fix an entry and induct over $`A`, starting with zero for the empty rectangle. At a new first element $`a`, use Lemma 2.1 to separate its strip. If $`i=a` then $`i` is absent from the tail of $`A`, so the rest contributes zero and Lemma 2.2 gives the answer. If $`i\ne a`, this strip contributes zero and induction gives the answer. Under the support hypothesis the piecewise formula agrees with the original array everywhere. Lemma 2.2 gives the length of this witness.

*Lean.* rectangleEntry, rectangleBound.
-/

theorem rectangleEntry (T : Cube I J K)
    (xs : List I) (ys : List J) (nx : xs.Nodup)
    (ny : ys.Nodup) (i : I) (j : J) (k : K) :
    expand (rectangle T xs ys) i j k =
    if i ∈ xs ∧ j ∈ ys then T i j k else 0 := by
  induction xs with
  | nil => simp [rectangle, expand, blank]
  | cons a xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nx
    change expand (strip T a ys ++ rectangle T xs ys)
      i j k = _
    rw [appendValue, plus, stripEntry _ _ _ ny, ih tail]
    by_cases e : i = a
    · subst i
      simp [miss] <;> grind
    · simp [e] <;> grind

theorem rectangleBound (T : Cube I J K)
    (xs : List I) (ys : List J)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (h : ∀ i j k, ¬ (i ∈ xs ∧ j ∈ ys) → T i j k = 0) :
    upper T (xs.length * ys.length) := by
  refine ⟨rectangle T xs ys,?_,Nat.le_of_eq
    (rectangleSize T xs ys)⟩
  funext i j k
  rw [rectangleEntry T xs ys nx ny]
  split
  · rfl
  · exact (h i j k (by assumption)).symm

/-!
The support hypothesis is a useful feature of the statement. For an infinite collection of time points, an array might still be recorded on only a finite rectangle of specimen and instrument pairs. To use the theorem one must know the entries outside that rectangle are zero. Unobserved entries are a different issue. The expansion would then be a choice of completion, and any conclusion about its length would concern that choice.

For a finite table, the rectangle presentation is often the first certificate worth writing down. It gives a concrete length against which to judge any more ambitious proposal. The cost counts complete terms. It does not separately charge for the amount of information in the third factors. A comparison with a description-length criterion would need to specify how functions on the third index type are encoded, including how many rational coordinates and how many bits of precision are needed for each. None of these encoding decisions enters the definition of $`U`.

*Figure 2. The rectangle expansion.*

Each cell in the grid on the right indexes a full third-direction fiber on the left. Highlighted cells correspond to the three highlighted fibers. A term is allowed to encode the entire vector on its fiber.

## Exercises

*Exercise 2.1.* A first list enumerates all specimens once, and a second all instruments once. Deduce the universal upper bound and allow one list to be empty.

*Hint.* Discharge the support condition without looking at the third factor.

*Solution 2.1.* At any supplied pair of indices the two enumeration hypotheses give membership in both lists. A proof of being outside is therefore contradictory. Theorem 2.3 now applies to every array. This argument never extracts an element from an enumeration, so it works unchanged with empty index types.

*Lean.* finiteBound.
-/

theorem finiteBound (T : Cube I J K)
    (xs : List I) (ys : List J)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ax : ∀ i, i ∈ xs) (ay : ∀ j, j ∈ ys) :
    upper T (xs.length * ys.length) := by
  apply rectangleBound T xs ys nx ny
  exact fun i j _ h => (h ⟨ax i,ay j⟩).elim

/-!
*Exercise 2.2.* What goes wrong if a list is permitted to cover an index twice? Determine the exact entry at $`(a,b,k)` for first list $`[a,a]` and second list $`[b]`. Prove that the resulting presentation does not realize $`T` if this entry of $`T` is nonzero.

*Hint.* Use a singleton strip twice.

*Solution 2.2.* Each strip contributes $`T(a,b,k)` there because both pulses equal one. The concatenation therefore yields twice the desired value. Equality to the original value would force the original entry to vanish by subtraction. A duplicate in the indexing list changes the proposed sum even though it leaves set membership unchanged.

*Lean.* twice, duplicateFailure.
-/

theorem twice (T : Cube I J K) (a : I) (b : J) (k : K) :
    expand (rectangle T [a,a] [b]) a b k =
    T a b k + T a b k := by
  simp [rectangle, strip, expand, plus, atom, pulse, blank]
  grind

theorem duplicateFailure (T : Cube I J K)
    (a : I) (b : J) (k : K) (nz : T a b k ≠ 0) :
    expand (rectangle T [a,a] [b]) ≠ T := by
  intro h
  have e := twice T a b k
  rw [h] at e
  grind

end

/-!
# 3. What makes a presentation shortest

The customary definition of tensor rank asks for the smallest number of simple tensors in a sum. For a research use of that definition see Christandl, Jensen and Zuiddam \[A-Products\]. We will take care over the quantifiers in this minimum. Finding one presentation of length $`r` addresses only the existence half of an exact rank claim. The other half must apply to every possible rational presentation, with no restriction on how its terms were found.

A lower bound need not supply any presentation at all. Conversely, reporting an upper bound should not have to wait for a proof of optimality. It is convenient to record the two sorts of information separately and combine them when they meet. This is also useful for arrays over infinite index types. We can ask about a proposed finite bound even when no theorem has established that some finite bound exists.

## A least attainable budget

Write $`L(T,r)` for the assertion that every list realizing $`T` has at least $`r` terms. Say that $`T` has rank $`r` if $`U(T,r)` and $`L(T,r)` both hold. The rank predicate refers to equality of rational arrays. Allowing other coefficient fields in a presentation would be a change in the definition.
-/

def lower (T : Cube I J K) (r : Nat) : Prop :=
  ∀ ps, expand ps = T → r ≤ ps.length

def hasRank (T : Cube I J K) (r : Nat) : Prop :=
  upper T r ∧ lower T r

/-!
*Proposition 3.1.* A lower bound never exceeds an upper bound on the same array. Exact rank is unique. If the rank is $`r` then there exists a presentation of length exactly $`r`.

*Proof.* Apply the universal lower bound to the presentation supplied by the upper bound. Its length lies between the two numbers. For two exact ranks use this comparison in each direction and invoke antisymmetry. For an exact rank the length of the supplied presentation is squeezed between the same number on both sides, hence equals it.

*Lean.* compareBounds, uniqueRank, exactLength.
-/

theorem compareBounds (T : Cube I J K) (r s : Nat)
    (h : lower T r) (g : upper T s) : r ≤ s := by
  obtain ⟨ps,e,a⟩ := g
  exact Nat.le_trans (h ps e) a

theorem uniqueRank (T : Cube I J K) (r s : Nat)
    (h : hasRank T r) (g : hasRank T s) : r = s :=
  Nat.le_antisymm (compareBounds T r s h.2 g.1)
    (compareBounds T s r g.2 h.1)

theorem exactLength (T : Cube I J K) (r : Nat)
    (h : hasRank T r) :
    ∃ ps, expand ps = T ∧ ps.length = r := by
  obtain ⟨ps,e,a⟩ := h.1
  exact ⟨ps,e,Nat.le_antisymm a (h.2 ps e)⟩

/-!
*Theorem 3.2.* Whenever $`U(T,r)` holds there exists a rank $`s\le r`. In particular arrays with complete duplicate-free enumerations for the first two modes and decidable equality there have a rank at most the product of the two enumeration lengths.

*Proof.* Use strong induction on $`r`. If there is any smaller attainable budget, apply induction at that budget. The resulting rank is at most the smaller budget and therefore at most $`r`. If there is no smaller attainable budget, take any presentation of $`T`. Its own length is attainable using that very list, so the length cannot be less than $`r`. This supplies $`L(T,r)` and the original hypothesis supplies $`U(T,r)`. The case split also works at zero. Apply the finite expansion of Exercise 2.1 for the second assertion.

*Lean.* rankExists, finiteRank.
-/

theorem rankExists (T : Cube I J K) (r : Nat)
    (h : upper T r) : ∃ s, hasRank T s ∧ s ≤ r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases e : ∃ m, m < r ∧ upper T m
    · obtain ⟨m,lt,hm⟩ := e
      obtain ⟨s,hs,le⟩ := ih m lt hm
      exact ⟨s,hs,by omega⟩
    · refine ⟨r,⟨h,?_⟩,Nat.le_refl _⟩
      intro ps hp
      apply Nat.le_of_not_gt
      intro lt
      exact e ⟨_,lt,ps,hp,Nat.le_refl _⟩

theorem finiteRank [DecidableEq I] [DecidableEq J]
    (T : Cube I J K) (xs : List I) (ys : List J)
    (nx : xs.Nodup) (ny : ys.Nodup)
    (ax : ∀ i, i ∈ xs) (ay : ∀ j, j ∈ ys) :
    ∃ s, hasRank T s ∧ s ≤ xs.length * ys.length :=
  rankExists T _ (finiteBound T xs ys nx ny ax ay)

/-!
The proof uses a case distinction on whether any strictly shorter description exists. This concerns a proposition about arbitrarily chosen possible factors. There is no decision procedure for that proposition among our inputs. The existence proof should be read as a justification for using a minimum, without attaching a method of finding it to the proof.

## Zero and one

*Theorem 3.3.* Rank zero is equivalent to being $`O`. The upper bound one is equivalent to purity, and exact rank one is equivalent to purity together with inequality to $`O`.

*Proof.* Length at most zero forces the list to be empty. Conversely the empty list realizes $`O` and every list has nonnegative length. The zero array itself has a pure presentation, obtained by setting all factors to zero. Thus a list of length at most one realizes a pure array, whether it is empty or a singleton. Conversely any pure presentation gives a singleton list.

An exact rank of one excludes $`O` by uniqueness of rank. In the reverse direction a presentation of an array different from $`O` cannot be empty. Therefore its length is at least one, which combines with the upper bound for a pure array.

*Lean.* zeroRank, pureZero, upperOne, rankOne.
-/

theorem zeroRank (T : Cube I J K) :
    hasRank T 0 ↔ T = blank := by
  constructor
  · intro h
    obtain ⟨ps,e,a⟩ := h.1
    cases ps with
    | nil => exact e.symm
    | cons p ps => simp at a
  · rintro rfl
    exact ⟨⟨[],rfl,Nat.le_refl _⟩,
      fun _ _ => Nat.zero_le _⟩

theorem pureZero :
    pureForm (blank : Cube I J K) := by
  refine ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0⟩,?_⟩
  funext i j k
  simp [atom, blank]

theorem upperOne (T : Cube I J K) :
    upper T 1 ↔ pureForm T := by
  constructor
  · rintro ⟨ps,rfl,h⟩
    cases ps with
    | nil => exact pureZero
    | cons p ps =>
      cases ps with
      | nil => exact ⟨p,single p⟩
      | cons q qs => simp at h
  · rintro ⟨p,rfl⟩
    exact ⟨[p],single p,Nat.le_refl _⟩

theorem rankOne (T : Cube I J K) :
    hasRank T 1 ↔ pureForm T ∧ T ≠ blank := by
  constructor
  · intro h
    refine ⟨(upperOne T).mp h.1,?_⟩
    intro e
    have a := uniqueRank T 1 0 h ((zeroRank T).mpr e)
    contradiction
  · rintro ⟨p,nz⟩
    refine ⟨(upperOne T).mpr p,?_⟩
    intro ps e
    cases ps with
    | nil => exact (nz e.symm).elim
    | cons p ps => simp

/-!
The distinction between pure and rank one resolves an ambiguity that often arises in writing down factor lists. If terms are allowed by syntax even when one factor vanishes, it is safe to speak of a sum of $`r` pure arrays without certifying each term separately. Calling each summand rank one demands an additional check. In a minimal presentation there is a reason for expecting this check to succeed, which we explore below.

It is worth keeping the model in mind when applying the least length definition. A presentation here consists of three vectors per term, with no symmetry between the vectors enforced by the type. If a problem asks for powers of a single vector throughout each term, the witness for an upper bound must be audited for that extra condition. A separate question concerns restricting signs of coefficients or entries. We make neither restriction in this part of the book.

*Figure 3. Two witnesses for one number.*

A list gives a ceiling. An obstruction gives a floor. To certify an exact value, verify both bounds for the same array and the same cost model.

## Exercises

*Exercise 3.1.* Determine the exact rank of the Boolean array from Exercise 1.2, using the failed test there as the lower certificate. First give a general criterion for rank two in terms of purity and an upper certificate.

*Hint.* Isolate each nonzero entry by a product of pulses.

*Solution 3.1.* For any array with bound two, failure of purity excludes every presentation with at most one term by Theorem 3.3. Every presentation must therefore have length at least two. Conversely exact rank two cannot admit a pure presentation because its singleton would violate the lower bound. For the given array sum the three-pulse products at $`(1,1,0)` and $`(0,1,1)`. Checking the eight entries gives a presentation with two terms. Exercise 1.2 supplies failure of purity, so the rank is exactly two.

*Lean.* rankTwo, twinRank.
-/

theorem rankTwo (T : Cube I J K) :
    hasRank T 2 ↔ upper T 2 ∧ ¬ pureForm T := by
  rw [← upperOne]
  constructor
  · intro h
    refine ⟨h.1,fun u => ?_⟩
    have := compareBounds T 2 1 h.2 u
    omega
  · rintro ⟨u,v⟩
    refine ⟨u,?_⟩
    intro ps e
    apply Nat.le_of_not_gt
    intro lt
    exact v ⟨ps,e,by omega⟩

theorem twinRank : hasRank twin 2 := by
  refine (rankTwo twin).mpr ⟨?_,blindSpot.2⟩
  let p : Term Bool Bool Bool :=
    ⟨pulse true,pulse true,pulse false⟩
  let q : Term Bool Bool Bool :=
    ⟨pulse false,pulse true,pulse true⟩
  refine ⟨[p,q],?_,Nat.le_refl _⟩
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp [p,q,expand,atom,pulse,plus,blank,twin] <;>
    grind

/-!
*Exercise 3.2.* Take a shortest presentation written as a prefix, one distinguished term and a suffix. Prove that this term has rank one, including when the prefix or suffix is empty.

*Hint.* Compare the minimum length to the length obtained by deleting the term.

*Solution 3.2.* A term is pure by construction. If it vanished then the suffix with this term prepended would have exactly the same realization as the suffix alone. By the concatenation identity, deleting the distinguished term would leave the total unchanged. The new list is one term shorter, contradicting the lower bound given by the original rank. Invoke Theorem 3.3.

*Lean.* essential.
-/

theorem essential (ps qs : Terms I J K) (p : Term I J K)
    (h : hasRank (expand (ps ++ p :: qs))
      (ps ++ p :: qs).length) :
    hasRank (atom p) 1 := by
  refine (rankOne _).mpr ⟨⟨p,rfl⟩,?_⟩
  intro z
  have e : expand (ps ++ qs) = expand (ps ++ p :: qs) := by
    rw [appendValue, appendValue, expand, z]
    funext i j k
    unfold plus blank
    grind
  have bad := h.2 _ e
  simp at bad
  omega

/-!
# 4. Arithmetic of rank bounds

A rank certificate is useful beyond its original array. If a new measurement table is obtained by adding two tables with known decompositions, we can reuse the old terms. If instead the new table records the product of simultaneous measurements, its factors should reflect both sets of old factors. This chapter develops rules for both constructions and asks what remains true for exact ranks.

There are several operations called a product of tensors. Here the two arrays have identical index types. Their Hadamard product, written $`S\circ T`, multiplies entries at the very same triple. A tensor product that keeps two triples of indices, or one that pairs corresponding indices into larger modes, has a different output type. For a discussion of these latter conventions see \[A-Products\]. We will not use any theorem about those operations as a statement about pointwise multiplication.

## Scalar transport

Scaling an array by $`a` suggests applying the operation of Proposition 1.1 to every term. The first step is to justify moving this operation through the realization of a list. To prove a result about minimal lengths we also need to be able to undo the change.
-/

def stretchList (a : Rat) (ps : Terms I J K) :=
  ps.map (stretch a)

/-!
*Theorem 4.1.* For any scalar $`a`, $`U(T,r)` implies $`U(aT,r)`. If $`a\ne 0` and $`T` has rank $`r`, then $`aT` has rank $`r`.

*Proof.* Expand the transformed list by induction. The result for the empty list is the vanishing of $`a` times zero. At a first term use Proposition 1.1 for that term, the induction hypothesis for the rest and distributivity at each entry. Mapping preserves list length, proving the upper bound.

For the lower bound take an arbitrary presentation of $`aT`. Transform it with scalar $`1/a`. The realization is $`T` by scalar cancellation. Its length is still the length of the proposed presentation of $`aT`, which must therefore be at least $`r` by the lower bound on $`T`.

*Lean.* stretchValue, scaleUpper, unscale, rankScale.
-/

theorem stretchValue (a : Rat) (ps : Terms I J K) :
    expand (stretchList a ps) = scale a (expand ps) := by
  induction ps with
  | nil =>
    funext i j k
    simp [stretchList, expand, blank, scale]
  | cons p ps ih =>
    change expand (stretch a p :: stretchList a ps) = _
    rw [expand, atomStretch, ih, expand]
    funext i j k
    simp only [plus, scale]
    grind

theorem scaleUpper (a : Rat) (T : Cube I J K) (r : Nat)
    (h : upper T r) : upper (scale a T) r := by
  obtain ⟨ps,rfl,hp⟩ := h
  exact ⟨_,stretchValue a ps,
    by simpa [stretchList] using hp⟩

theorem unscale (a : Rat) (nz : a ≠ 0) (T : Cube I J K) :
    scale (1/a) (scale a T) = T := by
  funext i j k
  have e := Rat.div_mul_cancel (a := 1) nz
  unfold scale
  grind

theorem rankScale (a : Rat) (nz : a ≠ 0)
    (T : Cube I J K) (r : Nat) (h : hasRank T r) :
    hasRank (scale a T) r := by
  refine ⟨scaleUpper a T r h.1,?_⟩
  intro ps e
  have g := stretchValue (1/a) ps
  rw [e,unscale a nz] at g
  simpa [stretchList] using h.2 _ g

/-!
## Rank under perturbations

*Proposition 4.2.* Suppose $`S,T,S+T` have ranks $`r,s,u`. Then

$$`u\le r+s,\qquad r\le u+s,\qquad s\le u+r.`

In particular the effect on rank of adding a perturbation of known rank $`s` can be bounded in either direction.

*Proof.* For the first inequality compare the lower bound on the sum with the concatenated presentation bound from Lemma 2.1. To control $`r`, use the same construction with the sum and the negative of $`T`. Their sum is $`S` entrywise, and Theorem 4.1 supplies an upper bound of $`s` for the second summand. Repeat with the negative of $`S` to control $`s`.

*Lean.* sumRanks.
-/

theorem sumRanks (S T : Cube I J K) (r s u : Nat)
    (a : hasRank S r) (b : hasRank T s)
    (c : hasRank (plus S T) u) :
    u ≤ r+s ∧ r ≤ u+s ∧ s ≤ u+r := by
  have h := upperPlus _ _ _ _ c.1 (scaleUpper (-1) _ _ b.1)
  have g := upperPlus _ _ _ _ c.1 (scaleUpper (-1) _ _ a.1)
  have l : plus (plus S T) (scale (-1) T) = S := by
    funext i j k
    simp only [plus, scale]
    grind
  have m : plus (plus S T) (scale (-1) S) = T := by
    funext i j k
    simp only [plus, scale]
    grind
  rw [l] at h
  rw [m] at g
  refine ⟨compareBounds _ _ _ c.2 ?_,
    compareBounds _ _ _ a.2 h,compareBounds _ _ _ b.2 g⟩
  exact upperPlus _ _ _ _ a.1 b.1

/-!
Consider the role of the third rank $`u` in the statement. If the only available information consists of the two upper presentations, there is no corresponding lower estimate on either input from those presentations alone. A way to apply the inequalities in practice is to establish exact rank on a simpler array and use a short presentation for the correction. The proof bounding $`r` in terms of $`u` and $`s` uses the exact rank of the original array only for its lower certificate. The two other arrays enter through upper bounds.

## A grid of products

For terms $`p,q` define their paired term by multiplying first factors with first factors, second with second and third with third, each pointwise. Given lists $`P,Q`, make a new list containing such a term for each ordered pair of positions. Equal terms in different positions are counted separately. Think of the first position as selecting a row of the grid and the second as moving along that row.
-/

def had (S T : Cube I J K) : Cube I J K :=
  fun i j k => S i j k * T i j k

def pairTerm (p q : Term I J K) : Term I J K :=
  ⟨fun i => p.x i * q.x i, fun j => p.y j * q.y j,
   fun k => p.z k * q.z k⟩

def grid (ps qs : Terms I J K) : Terms I J K :=
  ps.flatMap fun p => qs.map (pairTerm p)

/-!
*Theorem 4.3.* If $`U(S,r)` and $`U(T,s)` then $`U(S\circ T,rs)`. More precisely the grid realizes the Hadamard product and its length is the product of the input lengths.

*Proof.* For a single pair, rearrange the six scalar factors at one entry to group the three factors of each input term. Holding the first term fixed, induct on the second list. In the successor step this rearrangement handles the first product and distributivity combines it with the product for the remaining entries. The empty row contributes zero.

Now induct on the first list. Each step appends one row to the grid for the remaining list. Lemma 2.1 turns this into addition of arrays, and distribution over the first input gives the full product. The same induction counts one copy of the second length for every position in the first list. Apply monotonicity of natural multiplication to the two given length bounds.

*Lean.* pairAtom, rowValue, gridValue, gridSize, hadUpper.
-/

theorem pairAtom (p q : Term I J K) :
    atom (pairTerm p q) = had (atom p) (atom q) := by
  funext i j k
  simp only [pairTerm, atom, had]
  grind

theorem rowValue (p : Term I J K) (qs : Terms I J K) :
    expand (qs.map (pairTerm p)) =
    had (atom p) (expand qs) := by
  induction qs with
  | nil =>
    funext i j k
    simp [expand, had, blank]
  | cons q qs ih =>
    rw [List.map_cons, expand, pairAtom, ih, expand]
    funext i j k
    simp only [plus, had]
    grind

theorem gridValue (ps qs : Terms I J K) :
    expand (grid ps qs) = had (expand ps) (expand qs) := by
  unfold grid
  induction ps with
  | nil =>
    funext i j k
    simp [expand, had, blank]
  | cons p ps ih =>
    rw [List.flatMap_cons, appendValue, rowValue,
      ih, expand]
    funext i j k
    simp only [plus, had]
    grind

theorem gridSize (ps qs : Terms I J K) :
    (grid ps qs).length = ps.length * qs.length := by
  unfold grid
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    rw [List.length_map, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem hadUpper (S T : Cube I J K) (r s : Nat)
    (a : upper S r) (b : upper T s) :
    upper (had S T) (r*s) := by
  obtain ⟨ps,rfl,hp⟩ := a
  obtain ⟨qs,rfl,hq⟩ := b
  refine ⟨grid ps qs,gridValue ps qs,?_⟩
  rw [gridSize]
  exact Nat.mul_le_mul hp hq

/-!
A useful way to read this construction is to ask which pairs are really needed in a particular application. When factors are structured, some paired terms may vanish or share two factors with other terms. The list construction retains them all. Exercise 3.2 and Proposition 1.1 suggest two checks before treating a bound obtained this way as a candidate for equality.

## Exercises

*Exercise 4.1.* Show that the first inequality of Proposition 4.2 can have slack $`2r` for inputs of rank $`r`. Use the same array to produce its partner.

*Hint.* The scalar in Theorem 4.1 can be negative.

*Solution 4.1.* Given an array of rank $`r`, its negative still has rank $`r` because $`-1` is nonzero. The sum vanishes at every entry and thus has rank zero. The difference between the two sides of the first bound is $`r+r=2r`. This construction does not rely on zeros in any individual factor.

*Lean.* cancellation.
-/

theorem cancellation (T : Cube I J K) (r : Nat)
    (h : hasRank T r) :
    ∃ S, hasRank S r ∧ hasRank (plus T S) 0 ∧
      r+r-0 = 2*r := by
  refine ⟨_,rankScale (-1) (by grind) T r h,?_,by omega⟩
  apply (zeroRank _).mpr
  funext i j k
  simp only [plus, scale, blank]
  grind

/-!
*Exercise 4.2.* Give a rank two array whose Hadamard square also has rank two. Show that the grid bound obtained by multiplying the exact input ranks is strictly larger.

*Hint.* Look for an array whose entries are idempotent under scalar multiplication.

*Solution 4.2.* Use the array from Exercise 1.2. Each entry is zero or one, so multiplication by itself returns the same value. The square is the original array by extensionality, hence has rank two by Exercise 3.1. The product of the input ranks is four, strictly above two.

*Lean.* strictProduct.
-/

theorem strictProduct :
    hasRank twin 2 ∧ hasRank (had twin twin) 2 ∧
    2 < 2 * (2 : Nat) := by
  have e : had twin twin = twin := by
    funext i j k
    unfold had twin
    split <;> grind
  rw [e]
  exact ⟨twinRank,twinRank,by decide⟩


/-!
# 5. Moving a decomposition through a change of coordinates

A scientist may change the calibration of an instrument or retain only some specimens. Which rank conclusions survive such operations? We will build a common argument for coordinate selection, moving modes and linear combinations in one mode. The proof concerns the action of a change on a single term. It does not require knowing a shortest presentation in either coordinate system.

There is a useful distinction between restriction by selecting indices and the broader notion of tensor restriction by linear maps in the modes. For research context on the latter see Christandl, Gesmundo and Zuiddam \[A-Gap\]. The geometric setting there includes assumptions on the field which we do not adopt. The array arguments below are over the rationals, and we keep the linear maps and their actions explicit.

## The transfer principle

A change from one array format to another consists here of a map $`F` of arrays and a map $`f` of terms. Require that $`F` preserve zero and addition and satisfy

$$`F([p])=[f(p)].`

We use the word change even when there is no inverse. Separately we will ask whether a second such change $`G` has the property $`G(F(T))=T` at an array of interest. A left inverse on the entire space would be a stronger condition than needed.
-/

variable {A B C : Type}

structure Change (I J K A B C : Type) where
  arr : Cube I J K → Cube A B C
  term : Term I J K → Term A B C
  zero : arr blank = blank
  add : ∀ S T, arr (plus S T) = plus (arr S) (arr T)
  simple : ∀ p, arr (atom p) = atom (term p)

/-!
*Theorem 5.1.* Under a change $`F`, every upper bound for $`T` remains an upper bound for $`F(T)`. Every lower bound for $`F(T)` is a lower bound for $`T`. If a change $`G` recovers $`T` from $`F(T)` then every exact rank of $`T` is also the rank of $`F(T)`.

*Proof.* Map the term operation over a list. By induction its new realization is the image of the original one. The empty case uses the zero law. At a first term use additivity, the law on a pure term and the induction hypothesis in that order. Length is unchanged. This gives the upper bound using one presentation, and gives the lower bound by transforming an arbitrary presentation before applying the known lower bound. With a recovery map, apply the lower bound implication to $`G` and the array $`F(T)`, replacing $`G(F(T))` by $`T`.

*Lean.* changedList, changeUpper, changeLower, recoveredRank.
-/

theorem changedList (F : Change I J K A B C)
    (ps : Terms I J K) :
    expand (ps.map F.term) = F.arr (expand ps) := by
  induction ps with
  | nil => exact F.zero.symm
  | cons p ps ih =>
    rw [List.map_cons, expand, expand, F.add, F.simple, ih]

theorem changeUpper (F : Change I J K A B C)
    (T : Cube I J K) (r : Nat) (u : upper T r) :
    upper (F.arr T) r := by
  obtain ⟨ps,rfl,le⟩ := u
  exact ⟨_,changedList F ps,by simpa using le⟩

theorem changeLower (F : Change I J K A B C)
    (T : Cube I J K) (r : Nat) (h : lower (F.arr T) r) :
    lower T r := by
  rintro ps rfl
  simpa using h _ (changedList F ps)

theorem recoveredRank (F : Change I J K A B C)
    (G : Change A B C I J K) (T : Cube I J K) (r : Nat)
    (back : G.arr (F.arr T) = T) (h : hasRank T r) :
    hasRank (F.arr T) r := by
  refine ⟨changeUpper F T r h.1,changeLower G _ r ?_⟩
  rw [back]
  exact h.2

/-!
## Selecting and permuting indices

For functions $`u:A\to I`, $`v:B\to J` and $`w:C\to K` define the selected array at $`(a,b,c)` to be $`T(u(a),v(b),w(c))`. This convention places the new index types in the domains of the functions. There is no injectivity requirement. It allows us to use the same original coordinate in several new positions.

Also define the rotation by sending $`T` to the function $`(j,k,i)\mapsto T(i,j,k)`. Swapping the first two slots will mean the function $`(j,i,k)\mapsto T(i,j,k)`.

*Proposition 5.2.* Selection, rotation and the indicated swap are changes in the sense of Theorem 5.1. The rotation and swap preserve exact rank.

*Proof.* For selection compose each factor with its corresponding function. For a mode permutation perform that permutation on the factors. The zero and sum conditions follow by evaluation. The realization condition for selection is direct substitution. For the other two operations it follows by rearranging the three scalar factors. The swap is its own recovery. For the rotation use the reverse rotation, which rearranges the same product in the opposite direction.

*Lean.* rotatedRank, swappedRank.
-/

def select (u : A → I) (v : B → J) (w : C → K) :
    Change I J K A B C where
  arr T a b c := T (u a) (v b) (w c)
  term p := ⟨p.x ∘ u,p.y ∘ v,p.z ∘ w⟩
  zero := rfl
  add _ _ := rfl
  simple _ := rfl

def rotate : Change I J K J K I where
  arr T j k i := T i j k
  term p := ⟨p.y,p.z,p.x⟩
  zero := rfl
  add _ _ := rfl
  simple p := by
    funext j k i
    simp only [atom]
    grind

def unrotate : Change J K I I J K where
  arr T i j k := T j k i
  term p := ⟨p.z,p.x,p.y⟩
  zero := rfl
  add _ _ := rfl
  simple p := by
    funext i j k
    simp only [atom]
    grind

def exchangeModes : Change I J K J I K where
  arr T j i k := T i j k
  term p := ⟨p.y,p.x,p.z⟩
  zero := rfl
  add _ _ := rfl
  simple p := by
    funext j i k
    simp only [atom]
    grind

theorem rotatedRank (T : Cube I J K) (r : Nat)
    (h : hasRank T r) : hasRank (rotate.arr T) r :=
  recoveredRank rotate unrotate T r rfl h

theorem swappedRank (T : Cube I J K) (r : Nat)
    (h : hasRank T r) : hasRank (exchangeModes.arr T) r :=
  recoveredRank exchangeModes exchangeModes T r rfl h

/-!
## A linear map on fibers

Specify a linear map $`M` from first factors on $`I` to first factors on $`A` by its action on functions and laws for zero, sums and rational scaling. Define its action on arrays by applying it to the first fiber separately at each fixed pair $`(j,k)`.

*Proposition 5.3.* This action is a change. If a second linear map $`N` satisfies $`N(M(x))=x` for all first factors, the action preserves exact rank.

*Proof.* A zero fiber and a sum of fibers transform by the given laws. The first fiber of a term is the function $`x` scaled by $`y(j)z(k)`. Move that scalar through $`M` and rearrange to get the realization of $`(M(x),y,z)`. If a second map is supplied, its recovery identity applies to each first fiber. Function extensionality gives recovery of the entire array, and Theorem 5.1 applies.

*Lean.* linearRank.
-/

structure Linear (I A : Type) where
  run : (I → Rat) → (A → Rat)
  zero : run (fun _ => 0) = fun _ => 0
  add : ∀ x y, run (fun i => x i + y i) =
    fun a => run x a + run y a
  mul : ∀ (t : Rat) x, run (fun i => t * x i) =
    fun a => t * run x a

def onFirst (M : Linear I A) : Change I J K A J K where
  arr T a j k := M.run (fun i => T i j k) a
  term p := ⟨M.run p.x,p.y,p.z⟩
  zero := by
    funext a j k
    exact congrFun M.zero a
  add S T := by
    funext a j k
    exact congrFun (M.add (fun i => S i j k)
      (fun i => T i j k)) a
  simple p := by
    funext a j k
    have e : (fun i => atom p i j k) =
        fun i => p.y j * p.z k * p.x i := by
      funext i
      simp only [atom]
      grind
    change M.run (fun i => atom p i j k) a =
      M.run p.x a * p.y j * p.z k
    rw [e,M.mul]
    grind

theorem linearRank (M : Linear I A) (N : Linear A I)
    (back : ∀ x, N.run (M.run x) = x)
    (T : Cube I J K) (r : Nat) (h : hasRank T r) :
    hasRank ((onFirst M).arr T) r := by
  refine recoveredRank _ (onFirst N) T r ?_ h
  funext i j k
  exact congrFun (back (fun a => T a j k)) i

/-!
*Figure 5. Acting on a presentation.*

The horizontal arrows realize factors as arrays. The left arrow changes just the first factor. Check commutation on a single term before pushing the transformation through an arbitrary list.

## Exercises

*Exercise 5.1.* Prove that selection preserves exact rank if each selecting function has a right inverse. Explain why this covers some changes that repeat input coordinates.

*Hint.* Check the order of the two selections on the output index.

*Solution 5.1.* A right inverse chooses a new coordinate over each original coordinate. Select again using these three choices. At every triple the composite evaluates the original array at the original triple by the three right inverse identities. Use Theorem 5.1. The hypothesis only asks for one preimage of each original coordinate, with no uniqueness requirement.

*Lean.* selectedRank.
-/

theorem selectedRank (u : A → I) (v : B → J) (w : C → K)
    (a : I → A) (b : J → B) (c : K → C)
    (x : ∀ i, u (a i) = i) (y : ∀ j, v (b j) = j)
    (z : ∀ k, w (c k) = k)
    (T : Cube I J K) (r : Nat) (h : hasRank T r) :
    hasRank ((select u v w).arr T) r := by
  refine recoveredRank _ (select a b c) T r ?_ h
  funext i j k
  simp [select, x, y, z]

/-!
*Exercise 5.2.* On two first coordinates, add $`a` times the first coordinate to the second, keeping the first fixed. Verify preservation of rank for every rational $`a`, with unrestricted second and third modes.

*Hint.* Give a recovery map of the same form.

*Solution 5.2.* Label the two coordinates false and true. On the false coordinate every map under consideration is the identity. On the true coordinate the expression $`x(1)+a x(0)` distributes over addition of vectors and commutes with scalar multiplication. Both coordinates preserve zero. Applying the same operation with coefficient $`-a` cancels the added quantity because the first coordinate was unchanged. Proposition 5.3 now gives exact preservation.

*Lean.* shearRank.
-/

def shear (a : Rat) : Linear Bool Bool where
  run x i := if i then x true + a * x false else x false
  zero := by
    funext i
    split <;> grind
  add x y := by
    funext i
    split <;> grind
  mul t x := by
    funext i
    split <;> grind

theorem shearRank (a : Rat) (T : Cube Bool J K) (r : Nat)
    (h : hasRank T r) :
    hasRank ((onFirst (shear a)).arr T) r := by
  refine linearRank _ (shear (-a)) ?_ T r h
  intro x
  funext i
  cases i <;> simp [shear] <;> grind


/-!
# 6. Exchanging a generator for an observed vector

The previous upper bounds transform terms or supply them from coordinates. A useful lower bound must be able to confront an unknown list of terms. In the next chapter we will observe vectors that every such list must account for. The linear algebra needed to count these observations is a finite exchange principle. We prove it from scratch to make clear which notion of independence the count uses.

The vectors are rational-valued functions on an arbitrary set of coordinates $`X`. There is no finite support condition. We place finiteness on lists of generators and observations. In particular, a conclusion about the length of an independent list will not need an enumeration of all coordinates.

## A recursive span

For vectors $`w,v` and a scalar $`c` write $`D(w,c,v)=w-cv` pointwise. Define the span of the empty list to consist of the identically zero vector. For a nonempty list $`g::G`, a vector $`w` belongs to its span when there exists a scalar $`b` with $`D(w,b,g)` in the span of $`G`. Thus witnesses specify coefficients one generator at a time. We will allow a second list $`B` of fixed vectors, kept as the suffix in $`G` followed by $`B`. Write this concatenation as $`G+B` in span formulas only.
-/

variable {X : Type}
abbrev Vec (X : Type) := X → Rat

def remV (w : Vec X) (c : Rat) (v : Vec X) : Vec X :=
  fun x => w x - c * v x

def span : List (Vec X) → Vec X → Prop
  | [], w => ∀ x, w x = 0
  | g :: gs, w => ∃ b, span gs (remV w b g)

/-!
*Lemma 6.1.* Every span contains zero. If it contains $`w` and $`v`, it contains $`w-cv` for every $`c`. Moreover, if $`w-cv` belongs to the span of $`G+B`, then $`w` belongs to the span of $`G+(v::B)`.

*Proof.* Choose coefficient zero successively for the zero vector. For the second assertion induct on the generator list. For an empty list both vectors vanish everywhere. If the first coefficients of $`w,v` are $`b,a`, use $`b-ca` for their combination. The residual is the difference of their two residuals with multiplier $`c`, so induction applies.

For the insertion assertion induct on $`G`. If empty, use $`c` directly for the new first vector. Otherwise retain the first coefficient $`b` from the given representation. Subtracting $`bg` and $`cv` commutes, so induction on the remaining generators supplies the required representation of $`w-bg`.

*Lean.* zeroCoeff, commuteSub, spanZero, spanSub, insertVector.
-/

theorem zeroCoeff (v g : Vec X) : remV v 0 g = v := by
  funext x
  unfold remV
  grind

theorem commuteSub (w v g : Vec X) (b c : Rat) :
    remV (remV w c v) b g = remV (remV w b g) c v := by
  funext x
  simp only [remV]
  grind

theorem spanZero (gs : List (Vec X)) :
    span gs (fun _ => 0) := by
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih => exact ⟨0,by rw [zeroCoeff]; exact ih⟩

theorem spanSub (gs : List (Vec X)) (w v : Vec X)
    (hw : span gs w) (hv : span gs v) (c : Rat) :
    span gs (remV w c v) := by
  induction gs generalizing w v with
  | nil =>
    intro x
    rw [remV, hw x, hv x]
    grind
  | cons g gs ih =>
    obtain ⟨b,hb⟩ := hw
    obtain ⟨a,ha⟩ := hv
    refine ⟨b-c*a,?_⟩
    have e : remV (remV w c v) (b-c*a) g =
        remV (remV w b g) c (remV v a g) := by
      funext x
      simp only [remV]
      grind
    rw [e]
    exact ih _ _ hb ha

theorem insertVector (gs bs : List (Vec X)) (w v : Vec X)
    (c : Rat) (h : span (gs ++ bs) (remV w c v)) :
    span (gs ++ v :: bs) w := by
  induction gs generalizing w with
  | nil => exact ⟨c,h⟩
  | cons g gs ih =>
    obtain ⟨b,hb⟩ := h
    rw [commuteSub] at hb
    exact ⟨b,ih _ hb⟩

/-!
## Finding a generator to remove

*Lemma 6.2.* Suppose $`v` is spanned by $`G+B` but not by $`B`. There exists a list $`R` with $`|R|+1=|G|` such that every $`w` in the old span admits a scalar $`c` for which $`w-cv` is spanned by $`R+B`. In particular $`R+(v::B)` spans all the old vectors.

*Proof.* Induct over $`G`. An empty list contradicts the hypotheses. For a first generator $`g` and remaining list $`H` choose a first coefficient $`a` for $`v`. The new generator list must work simultaneously for every $`w`.

If $`a=0`, the vector $`v` is already spanned by $`H+B`. Induction produces a shorter list for $`H`, to which we prepend $`g`. For each $`w` subtract its first contribution $`bg`, use the inductive scalar for that residual and commute the two subtractions. This leaves $`b` as a valid coefficient of the preserved first generator.

If $`a\ne 0`, drop $`g` and use $`R=H`. For a vector $`w` with first coefficient $`b` choose $`c=b/a`. The identity

$$`w-cv=(w-bg)-c(v-ag)`

puts the desired residual in the span of $`H+B` by Lemma 6.1. In both cases exactly one generator has been lost. The insertion assertion of Lemma 6.1 converts the residual claim into the claimed spanning property.

*Lean.* exchangeResidual, exchange.
-/

theorem exchangeResidual (gs bs : List (Vec X)) (v : Vec X)
    (hv : span (gs ++ bs) v) (fresh : ¬ span bs v) :
    ∃ rs : List (Vec X), rs.length + 1 = gs.length ∧
      ∀ w, span (gs ++ bs) w →
        ∃ c, span (rs ++ bs) (remV w c v) := by
  induction gs with
  | nil => exact (fresh hv).elim
  | cons g gs ih =>
    obtain ⟨a,ha⟩ := hv
    by_cases e : a = 0
    · subst a
      rw [zeroCoeff] at ha
      obtain ⟨rs,len,all⟩ := ih ha
      refine ⟨g :: rs,by simp [len],?_⟩
      intro w hw
      obtain ⟨b,hb⟩ := hw
      obtain ⟨c,hc⟩ := all _ hb
      exact ⟨c,b,by rw [commuteSub]; exact hc⟩
    · refine ⟨gs,rfl,?_⟩
      intro w hw
      obtain ⟨b,hb⟩ := hw
      refine ⟨b/a,?_⟩
      have iden : remV w (b/a) v =
          remV (remV w b g) (b/a) (remV v a g) := by
        funext x
        have eq := Rat.div_mul_cancel (a := b) e
        simp only [remV]
        grind
      rw [iden]
      exact spanSub (gs ++ bs) _ _ hb ha _

theorem exchange (gs bs : List (Vec X)) (v : Vec X)
    (hv : span (gs ++ bs) v) (fresh : ¬ span bs v) :
    ∃ rs : List (Vec X), rs.length + 1 = gs.length ∧
      ∀ w, span (gs ++ bs) w → span (rs ++ v :: bs) w := by
  obtain ⟨rs,len,all⟩ := exchangeResidual gs bs v hv fresh
  refine ⟨rs,len,?_⟩
  intro w hw
  obtain ⟨c,hc⟩ := all w hw
  exact insertVector rs bs w v c hc

/-!
## Counting independent observations

Say that a list is independent after $`B` if each successive vector lies outside the span of $`B` together with the previously accepted vectors. The update prepends each accepted vector to $`B`. Independence without a specified starting list means independence after the empty list. This definition does not prescribe any procedure for deciding membership in a span.
-/

def independentAfter (bs : List (Vec X)) :
    List (Vec X) → Prop
  | [] => True
  | v :: vs => ¬ span bs v ∧ independentAfter (v :: bs) vs

def independent (vs : List (Vec X)) : Prop :=
  independentAfter [] vs

/-!
*Theorem 6.3.* If $`V` is independent after $`B` and all members of $`V` are spanned by $`G+B`, then $`|V|\le |G|`.

*Proof.* Induct on the observation list with both generator lists variable. No generators are required for the empty observation list. Otherwise the first observation $`v` lies outside the fixed span and belongs to the combined one. Lemma 6.2 gives a shorter list $`R` with all remaining observations spanned by $`R+(v::B)`. By definition the remaining observations are independent after $`v::B`. Apply induction to obtain a bound of $`|R|` on their number and add one for $`v`.

*Lean.* exchangeCount.
-/

theorem exchangeCount (vs bs gs : List (Vec X))
    (ind : independentAfter bs vs)
    (all : ∀ v ∈ vs, span (gs ++ bs) v) :
    vs.length ≤ gs.length := by
  induction vs generalizing bs gs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨fresh,next⟩ := ind
    obtain ⟨rs,len,cover⟩ :=
      exchange gs bs v (all v List.mem_cons_self) fresh
    have bound := ih _ rs next fun w hw =>
      cover w (all w (List.mem_cons_of_mem v hw))
    rw [List.length_cons]
    omega

/-!
## Exercises

*Exercise 6.1.* Show that two consecutive copies of the same vector cannot be accepted, whatever the fixed list was.

*Hint.* Construct a coefficient for the first copy in a representation of the second.

*Solution 6.1.* The second copy is in the span of the list starting with the first copy. Use coefficient one and represent the zero residual by Lemma 6.1. This contradicts the second freshness condition, independently of later observations.

*Lean.* noTwins.
-/

theorem noTwins (v : Vec X) (vs bs : List (Vec X)) :
    ¬ independentAfter bs (v :: v :: vs) := by
  rintro ⟨_,h,_⟩
  apply h
  refine ⟨1,?_⟩
  have e : remV v 1 v = fun _ => 0 := by
    funext x
    unfold remV
    grind
  rw [e]
  exact spanZero _

/-!
*Exercise 6.2.* Find a coordinate test that can certify nonmembership. Prove that if every generator vanishes at $`x` then the entire span vanishes at $`x`.

*Hint.* Evaluate a residual at $`x` before expanding any further coefficients.

*Solution 6.2.* The empty span vanishes everywhere. When a first generator $`g` is present, the residual $`w-bg` vanishes at $`x` by induction on the remaining list. Since $`g(x)=0`, this says precisely that $`w(x)=0`. A nonzero value there therefore witnesses nonmembership. We will use this test even when several coordinates of a vector are nonzero.

*Lean.* spanVanish, outsideAt.
-/

theorem spanVanish (gs : List (Vec X)) (w : Vec X)
    (x : X) (all : ∀ g ∈ gs, g x = 0)
    (h : span gs w) : w x = 0 := by
  induction gs generalizing w with
  | nil => exact h x
  | cons g gs ih =>
    obtain ⟨b,hb⟩ := h
    have e := ih _ (fun u hu =>
      all u (List.mem_cons_of_mem g hu)) hb
    rw [remV, all g List.mem_cons_self] at e
    grind

theorem outsideAt (gs : List (Vec X)) (w : Vec X)
    (x : X) (all : ∀ g ∈ gs, g x = 0) (nz : w x ≠ 0) :
    ¬ span gs w :=
  fun h => nz (spanVanish gs w x all h)


/-!
# 7. Flattenings as lower certificates

Imagine receiving a long list of terms and an assurance that no shorter description is possible. Where should the first objection come from? Checking its entries verifies a presentation but says nothing about a competing one. We need observations of the target itself that force many generators regardless of the factors used. A flattening supplies just such observations.

Flattening refers to grouping several index slots into a single slot. We keep the first index as a row index and use the ordered pair of the other two as a column index. For finite formats this gives an ordinary matrix. We use its rows directly, without asking for a matrix rank routine. The analogous conventions with other row indices can be read through permutations. For the partition viewpoint on flattenings see \[A-Gap\].

## A spanning list independent of the row

Write $`R_i(T)` for the function on $`J\times K` given by $`R_i(T)(j,k)=T(i,j,k)`. For a term $`p` write $`B(p)(j,k)=p_y(j)p_z(k)`, where the subscripts refer to its second and third factors. This vector has no first index. The aim is to use the same list of such vectors for every row, while allowing the scalar coefficients to depend on the row.
-/

def row (T : Cube I J K) (i : I) : Vec (J × K) :=
  fun q => T i q.1 q.2

def block (p : Term I J K) : Vec (J × K) :=
  fun q => p.y q.1 * p.z q.2

/-!
*Lemma 7.1.* For any term list $`P` and any first index $`i`, the row $`R_i(E(P))` belongs to the span of the list obtained by applying $`B` to every entry of $`P`.

*Proof.* The empty list realizes zero, whose rows vanish everywhere. If $`p` is the first term, choose the scalar $`p_x(i)` for the first generator. At each column, subtracting this scalar times $`B(p)` cancels precisely the contribution of $`p` by associativity. What remains is the row of the remaining realization. Apply induction using the rest of the generator list.

*Lean.* removeRow, rowSpan.
-/

theorem removeRow (p : Term I J K) (T : Cube I J K)
    (i : I) :
    remV (row (plus (atom p) T) i) (p.x i) (block p) =
    row T i := by
  funext q
  simp only [row, remV, atom, block, plus]
  grind

theorem rowSpan (ps : Terms I J K) (i : I) :
    span (ps.map block) (row (expand ps) i) := by
  induction ps with
  | nil => exact fun _ => rfl
  | cons p ps ih =>
    refine ⟨p.x i,?_⟩
    rw [expand,removeRow]
    exact ih

/-!
*Theorem 7.2.* Let $`A` be any finite list of first indices. If the corresponding list of rows of $`T` is independent then $`L(T,|A|)`. The same statement holds with second coordinates used for rows and column pairs taken in the order third, first.

*Proof.* Take an arbitrary presentation of $`T`. Every selected row lies in the span supplied by Lemma 7.1. Apply Theorem 6.3 with empty fixed list, the selected rows as observations and the blocks of the terms as generators. Mapping has preserved the two list lengths. Thus the length of the index list is at most that of the arbitrary presentation, exactly the claimed lower certificate. To select rows in the second direction, apply this result to the rotation of $`T` and transport the lower bound back by Theorem 5.1.

*Lean.* flatLower, secondLower.
-/

theorem flatLower (T : Cube I J K) (xs : List I)
    (h : independent (xs.map (row T))) :
    lower T xs.length := by
  rintro ps rfl
  have all : ∀ v ∈ xs.map (row (expand ps)),
      span (ps.map block ++ []) v := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    rw [List.append_nil]
    exact rowSpan ps i
  simpa using exchangeCount _ [] (ps.map block) h all

theorem secondLower (T : Cube I J K) (ys : List J)
    (h : independent (ys.map (row (rotate.arr T)))) :
    lower T ys.length :=
  changeLower rotate T _ (flatLower _ ys h)

/-!
## A triangular witness

How might one prove the independence hypothesis? Assign a column $`c(i)` to each selected row $`i`. Require a nonzero entry of that row at $`c(i)` and zero entries at all columns assigned to later rows. We call these the pivot conditions. With rows and columns read in their list orders, the pattern is lower triangular. The definition puts no condition on what a later row does in an earlier column.

The direction of the zeros matters. Exercise 6.2 needs every generator in the existing span to vanish at a proposed new pivot. When extending the list of accepted rows, it is thus the earlier rows that must have been tested on the new column.
-/

def pivots (f : I → Vec X) (c : I → X) : List I → Prop
  | [] => True
  | i :: xs =>
    f i (c i) ≠ 0 ∧ (∀ j ∈ xs, f i (c j) = 0) ∧
      pivots f c xs

/-!
*Theorem 7.3.* For any vector family the pivot conditions on an index list imply independence of the corresponding vector list. In particular a list of $`m` first rows of an array with such pivots certifies a lower bound of $`m` on its tensor rank.

*Proof.* Strengthen the first claim to independence after an arbitrary fixed list whose members vanish on all the assigned columns. For no observations this is immediate. For the first observation $`i`, all fixed generators vanish at $`c(i)` but the observation is nonzero there. Exercise 6.2 gives freshness. After prepending that observation to the fixed list, every fixed vector still vanishes at all later columns, by the second pivot condition for the newly added vector and the original hypothesis for the others. Induct on the remaining list. Starting with no fixed vectors gives independence and Theorem 7.2 finishes the rank assertion.

*Lean.* pivotsAfter, pivotIndependent, pivotBound.
-/

theorem pivotsAfter (f : I → Vec X) (c : I → X)
    (xs : List I) (bs : List (Vec X)) (h : pivots f c xs)
    (z : ∀ b ∈ bs, ∀ j ∈ xs, b (c j) = 0) :
    independentAfter bs (xs.map f) := by
  induction xs generalizing bs with
  | nil => exact True.intro
  | cons i xs ih =>
    obtain ⟨nz,zeros,rest⟩ := h
    refine ⟨outsideAt bs (f i) (c i) ?_ nz,?_⟩
    · exact fun b hb => z b hb i List.mem_cons_self
    · apply ih _ rest
      intro b hb j hj
      rcases List.mem_cons.mp hb with rfl | hb
      · exact zeros j hj
      · exact z b hb j (List.mem_cons_of_mem i hj)

theorem pivotIndependent (f : I → Vec X) (c : I → X)
    (xs : List I) (h : pivots f c xs) :
    independent (xs.map f) :=
  pivotsAfter f c xs [] h (by simp)

theorem pivotBound (T : Cube I J K) (xs : List I)
    (c : I → J × K) (h : pivots (row T) c xs) :
    lower T xs.length :=
  flatLower T xs (pivotIndependent _ _ xs h)

/-!
*Example 7.4.* Use two first coordinates, a singleton second coordinate and two third coordinates. With the false coordinate first in both Boolean modes, take the rows $`(1,0)` and $`(1,1)`. The tensor has rank two.

*Proof.* Give the first row the first column and the second row the second column. Both selected entries equal one and the first row vanishes on the second column. The extra one in the second row is permitted. Theorem 7.3 gives a lower bound of two. The two first coordinates and the unique second coordinate give the upper bound of two by Exercise 2.1.

*Lean.* boolCover, unitCover, stepRank.
-/

def stepTable (i : Bool) (_ : Unit) (k : Bool) : Rat :=
  if i || !k then 1 else 0

theorem boolCover (i : Bool) : i ∈ [false,true] := by
  cases i <;> simp

theorem unitCover (x : Unit) : x ∈ [()] := by
  cases x
  simp

theorem stepRank : hasRank stepTable 2 := by
  refine ⟨finiteBound stepTable [false,true] [()]
    (by decide) (by decide) boolCover unitCover,?_⟩
  apply pivotBound stepTable [false,true] (fun i => ((),i))
  simp [pivots, row, stepTable]

/-!
*Figure 7. Zeros required by a pivot certificate.*

Rows are in the order tested. Columns are the selected pivots in the same order. Earlier observations must vanish in the columns reserved for later pivots.

## Exercises

*Exercise 7.1.* Give a version of the triangular test using distinct selected rows and a diagonal pattern on their assigned columns. The hypotheses should refer only to membership in the list, without comparing positions.

*Hint.* Induct on a duplicate-free list and use absence of the head from its tail.

*Solution 7.1.* Require that each selected vector is nonzero at its own column and vanishes at every other selected index's column. The head of a nonempty duplicate-free list differs from each later index, so the required zeros follow. Both membership hypotheses restrict to the tail. Induction gives the remaining pivot conditions and the empty list has none. Thus the test may be applied to any ordering that lists those indices without repetition.

*Lean.* diagonalPivots.
-/

theorem diagonalPivots (f : I → Vec X) (c : I → X)
    (xs : List I) (nd : xs.Nodup)
    (nz : ∀ i ∈ xs, f i (c i) ≠ 0)
    (off : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → f i (c j) = 0) :
    pivots f c xs := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    have sub : ∀ j ∈ xs, j ∈ i :: xs :=
      fun _ hj => List.mem_cons_of_mem _ hj
    refine ⟨nz i List.mem_cons_self,?_,ih tail ?_ ?_⟩
    · intro j hj
      apply off i List.mem_cons_self j (sub j hj)
      intro eq
      exact miss (eq.symm ▸ hj)
    · exact fun j hj => nz j (sub j hj)
    · exact fun j hj k hk => off j (sub j hj) k (sub k hk)

/-!
*Exercise 7.2.* Show that using just the first direction can miss the exact rank. Give a rank two array whose independent lists of first rows all have length at most one. Exhibit two independent rows in a different direction.

*Hint.* Rotate Example 7.4 so that the singleton mode comes first.

*Solution 7.2.* Rotating preserves exact rank by Proposition 5.2. In a list of two or more first indices the first two must both be the unique point, so the corresponding rows coincide. Exercise 6.1 excludes independence. The new second index is the old third one. In that direction use true before false and choose columns $`(1,*)` and $`(0,*)`, respectively. The first of these rows is nonzero at its own column and vanishes at the second column. The remaining diagonal entry is one. Apply the pivot test.

*Lean.* singletonRows, rotatedExample.
-/

theorem singletonRows (T : Cube Unit J K) (xs : List Unit)
    (h : independent (xs.map (row T))) : xs.length ≤ 1 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      cases x
      cases y
      exact (noTwins (row T ()) (ys.map (row T)) [] h).elim

theorem rotatedExample :
    hasRank (rotate.arr stepTable) 2 ∧
    independent ([true,false].map
      (row (rotate.arr (rotate.arr stepTable)))) := by
  refine ⟨rotatedRank _ _ stepRank,?_⟩
  apply pivotIndependent _ (fun i => (i,()))
  simp [pivots, row, rotate, stepTable]

/-!
# 8. Weighted diagonals and the edge of finite rank

A diagonal array isolates the main issue in this part of the book. The obvious presentation gives one term for each nonzero diagonal entry. Could an inventive choice of factors use fewer terms by arranging cancellation everywhere else? This question cannot be settled by assuming the shortest presentation is itself supported term by term on the diagonal. We will allow every possible presentation in the lower bound and impose diagonal support only on the target.

Let all three index types be the same type $`I` with decidable equality. Fix weights $`w:I\to\mathbb Q`. Define the weighted diagonal by

$$`D_w(i,j,k)= \begin{cases} w(i)&i=j,\ i=k,\\ 0&\text{otherwise}. \end{cases}`

For a list of indices we can ask whether it records the entire support of the weights, or just some known nonzero weights. For upper and lower bounds the two questions lead to different hypotheses. We will retain that distinction until the exact rank statement.

## One supported term per index

For $`a` use the three pulses of Chapter 2 and absorb $`w(a)` in the first factor. Denote by $`P(w,A)` the resulting list of terms in the order given by the index list $`A`. The output format of this construction is the original ambient array even if the list is very short relative to that format.
-/

section
variable [DecidableEq I]

def diagonal (w : I → Rat) : Cube I I I :=
  fun i j k => if i = j ∧ i = k then w i else 0

def diagTerm (w : I → Rat) (a : I) : Term I I I :=
  ⟨fun i => w a * pulse a i,pulse a,pulse a⟩

def diagList (w : I → Rat) (xs : List I) :=
  xs.map (diagTerm w)

/-!
*Lemma 8.1.* For a duplicate-free list $`A`, the realization of $`P(w,A)` agrees with $`D_w` on every first row indexed by $`A` and vanishes in all other rows. If every weight outside $`A` is zero, this yields an upper bound $`|A|`.

*Proof.* First evaluate a single term. It gives zero off the row $`a` because of the first pulse. On that row the other two pulses force the two remaining indices to equal $`a`, giving exactly the desired diagonal entry. Induct on $`A`. The empty list gives zero everywhere. A new first index contributes its entire row and lies outside the remaining list, so the tail gives nothing on that row. Every other row is determined by the tail. If all omitted weights vanish, every omitted row of $`D_w` is zero anyway. The term list has the same length as $`A`.

*Lean.* diagEntry, diagRows, diagUpper.
-/

theorem diagEntry (w : I → Rat) (a i j k : I) :
    atom (diagTerm w a) i j k =
    if i = a then diagonal w i j k else 0 := by
  by_cases e : i = a
  · subst i
    simp only [atom,diagTerm,pulse,diagonal]
    grind
  · simp [atom,diagTerm,pulse,e]

theorem diagRows (w : I → Rat) (xs : List I)
    (nd : xs.Nodup) (i j k : I) :
    expand (diagList w xs) i j k =
    if i ∈ xs then diagonal w i j k else 0 := by
  induction xs with
  | nil => simp [diagList,expand,blank]
  | cons a xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    change plus (atom (diagTerm w a))
      (expand (diagList w xs)) i j k = _
    rw [plus,diagEntry,ih tail]
    by_cases e : i = a
    · subst i
      simp [miss] <;> grind
    · simp [e] <;> grind

theorem diagUpper (w : I → Rat) (xs : List I)
    (nd : xs.Nodup) (out : ∀ i, i ∉ xs → w i = 0) :
    upper (diagonal w) xs.length := by
  refine ⟨diagList w xs,?_,by simp [diagList]⟩
  funext i j k
  rw [diagRows w xs nd]
  split
  · rfl
  · next h => simp [diagonal,out i h]

/-!
## Weights that force generators

*Theorem 8.2.* A duplicate-free list $`A` of indices with nonzero weights certifies $`L(D_w,|A|)`. If $`A` lists precisely the indices with nonzero weights, each once, then $`D_w` has rank $`|A|`. In particular on a finite enumeration the rank is the length of the list obtained by filtering out zero weights.

*Proof.* Use column $`(i,i)` for row $`i`. Its value there is $`w(i)`, nonzero on the chosen list, and at every other chosen column its value is zero. Exercise 7.1 and Theorem 7.3 supply the lower bound. If membership is equivalent to a nonzero weight then weights outside the list vanish, so Lemma 8.1 gives the matching upper bound. Finally filtering an enumeration without duplicates preserves absence of duplicates. Membership in the filtered list means that the index occurs in the original list and its weight is nonzero. Completeness of the enumeration removes the first condition.

*Lean.* diagLower, diagRank, filteredRank.
-/

theorem diagLower (w : I → Rat) (xs : List I)
    (nd : xs.Nodup) (nz : ∀ i ∈ xs, w i ≠ 0) :
    lower (diagonal w) xs.length := by
  apply pivotBound _ xs (fun i => (i,i))
  apply diagonalPivots _ _ xs nd
  · intro i hi
    simpa [row,diagonal] using nz i hi
  · intro i _ j _ ne
    simp [row,diagonal,ne]

theorem diagRank (w : I → Rat) (xs : List I)
    (nd : xs.Nodup) (support : ∀ i, i ∈ xs ↔ w i ≠ 0) :
    hasRank (diagonal w) xs.length := by
  refine ⟨diagUpper _ _ nd ?_,diagLower _ _ nd ?_⟩
  · intro i hi
    by_cases e : w i = 0
    · exact e
    · exact (hi ((support i).mpr e)).elim
  · exact fun i hi => (support i).mp hi

theorem filteredRank (w : I → Rat) (xs : List I)
    (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    hasRank (diagonal w)
      (xs.filter fun i => decide (w i ≠ 0)).length := by
  apply diagRank
  · exact nd.filter _
  · intro i
    simp [all i]

/-!
## Restriction to a diagonal

In research on subrank a basic question is how large a unit diagonal can be obtained from a given tensor by allowed linear operations in its modes. See the definitions in \[A-Gap\]. Here a unit diagonal means weights all equal to one. For our lower certificate we only need the forward implication below. The change in the theorem is any operation satisfying the laws of Chapter 5. No assertion is made that every such operation belongs to the usual class of tensor restrictions.

*Corollary 8.3.* Suppose a change $`F` sends $`T` to $`D_w`. If a duplicate-free list of $`m` indices has nonzero weights, then $`L(T,m)`. If $`T` also admits a presentation using at most $`m` terms, it has rank $`m`.

*Proof.* Apply the lower half of Theorem 8.2 to the image and then the lower bound transfer of Theorem 5.1. A matching upper bound supplies the other conjunct of the rank predicate. Recovery of $`T` from the diagonal plays no role.

*Lean.* viaDiagonal, exactViaDiagonal.
-/

theorem viaDiagonal (F : Change A B C I I I)
    (T : Cube A B C) (w : I → Rat) (xs : List I)
    (e : F.arr T = diagonal w)
    (nd : xs.Nodup) (nz : ∀ i ∈ xs, w i ≠ 0) :
    lower T xs.length := by
  apply changeLower F
  rw [e]
  exact diagLower w xs nd nz

theorem exactViaDiagonal (F : Change A B C I I I)
    (T : Cube A B C) (w : I → Rat) (xs : List I)
    (e : F.arr T = diagonal w)
    (nd : xs.Nodup) (nz : ∀ i ∈ xs, w i ≠ 0)
    (h : upper T xs.length) : hasRank T xs.length :=
  ⟨h,viaDiagonal F T w xs e nd nz⟩

end

/-!
## Beyond finite presentations

*Theorem 8.4.* On three copies of the natural numbers the unit diagonal admits no finite presentation. In particular there is no natural $`r` for which it has rank $`r` in the sense of Chapter 3.

*Proof.* Given a proposed upper bound $`r`, take the first $`r+1` natural numbers. They are distinct and each has weight one. The lower half of Theorem 8.2 gives a bound of $`r+1`, contradicting Proposition 3.1. Any rank claim would include an upper bound, so is excluded as well.

*Lean.* noFiniteBound, noFiniteRank.
-/

def endless : Cube Nat Nat Nat := diagonal (fun _ => 1)

theorem noFiniteBound (r : Nat) : ¬ upper endless r := by
  intro u
  have lo : lower endless (List.range (r+1)).length :=
    diagLower _ _ List.nodup_range (by intros; grind)
  have le := compareBounds _ _ _ lo u
  rw [List.length_range] at le
  omega

theorem noFiniteRank (r : Nat) : ¬ hasRank endless r :=
  fun h => noFiniteBound r h.1

/-!
This is why the existence theorem for rank carried a hypothesis. A raw array on infinite index types can still be queried at any individual triple. Our definition of a presentation asks for a single finite list whose realization agrees at every triple. It puts no cutoff on the locations at which equality is required. One could study other models involving limits or infinite sums, but that would require specifying which sums are meaningful and what it means for a sequence of partial realizations to converge.

## A characterization by finite support

For an arbitrary weight function, a finite support list means a list without duplicates containing precisely the indices where the weight is nonzero. The definition is existential. It requires no procedure for finding such a list by reading a function on a possibly infinite type.

How much can be deduced if a finite presentation of a diagonal has already been found? Inspecting the individual terms is tempting. But the upper certificate permits arbitrary rational-valued factors. Nothing in its specification requires their supports to be finite. To address this question we will work with the nonzero entries of the target and use only the length of the supplied presentation.
-/

def records (w : I → Rat) (xs : List I) : Prop :=
  xs.Nodup ∧ ∀ i, i ∈ xs ↔ w i ≠ 0

/-!
*Lemma 8.5.* Suppose no finite support list exists for $`w`. For every natural $`n` there exists a list of $`n` distinct indices with nonzero weights.

*Proof.* The empty list suffices at zero. Given a list for $`n`, there must be some nonzero weight outside it. Indeed, suppose no such weight exists. Any index with nonzero weight would then belong to our list, for otherwise it would witness the excluded possibility. In the opposite direction every listed weight is nonzero by induction. This would make the list a finite support list, a contradiction. Prepend an index carrying a nonzero weight outside the current list. Absence from the tail ensures distinctness and the extended list has length $`n+1`.

*Lean.* longSupport.
-/

theorem longSupport (w : I → Rat)
    (missing : ¬ ∃ xs, records w xs) (n : Nat) :
    ∃ xs : List I, xs.length = n ∧ xs.Nodup ∧
      ∀ i ∈ xs, w i ≠ 0 := by
  induction n with
  | zero => exact ⟨[],by simp⟩
  | succ n ih =>
    obtain ⟨xs,len,nd,weights⟩ := ih
    have fresh : ∃ i, i ∉ xs ∧ w i ≠ 0 := by
      by_cases e : ∃ i, i ∉ xs ∧ w i ≠ 0
      · exact e
      · apply False.elim
        apply missing
        refine ⟨xs,nd,fun i => ⟨weights i,?_⟩⟩
        intro nz
        by_cases hi : i ∈ xs
        · exact hi
        · exact (e ⟨i,hi,nz⟩).elim
    obtain ⟨a,absent,nz⟩ := fresh
    refine ⟨a :: xs,by simp [len],?_,?_⟩
    · exact List.nodup_cons.mpr ⟨absent,nd⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact nz
      · exact weights i hi

/-!
*Theorem 8.6.* For any index type with decidable equality, $`D_w` admits a finite upper bound $`r` if and only if there exists a finite support list of length at most $`r`.

*Proof.* Suppose the upper bound holds. First establish existence of some finite support list. If none existed, Lemma 8.5 would provide $`r+1` distinct nonzero positions. The lower bound in Theorem 8.2 would contradict the given upper bound. Now choose a finite support list. The exact rank assertion of Theorem 8.2 gives a lower certificate equal to its length. By comparison with the given upper certificate its length cannot exceed $`r`.

Conversely take a support list of length at most $`r`. The same exact rank assertion yields an upper certificate at that length. Transitivity of the two length inequalities supplies the requested budget.

*Lean.* finiteSupportTest.
-/

theorem finiteSupportTest [DecidableEq I]
    (w : I → Rat) (r : Nat) :
    upper (diagonal w) r ↔
    ∃ xs, records w xs ∧ xs.length ≤ r := by
  constructor
  · intro u
    by_cases h : ∃ xs, records w xs
    · obtain ⟨xs,nd,supp⟩ := h
      have lo := (diagRank w xs nd supp).2
      exact ⟨xs,⟨nd,supp⟩,compareBounds _ _ _ lo u⟩
    · obtain ⟨xs,len,nd,nz⟩ := longSupport w h (r+1)
      have lo := diagLower w xs nd nz
      have le := compareBounds _ _ _ lo u
      omega
  · rintro ⟨xs,⟨nd,supp⟩,le⟩
    obtain ⟨ps,e,a⟩ := (diagRank w xs nd supp).1
    exact ⟨ps,e,Nat.le_trans a le⟩

/-!
The forward direction explains why an argument phrased entirely in terms of arbitrary competing presentations can reveal a property of the support itself. The intervening lists in Lemma 8.5 are finite witnesses to failure of a proposed budget. No infinite family of coefficients or simultaneous choice of an infinite sequence of indices was needed for the contradiction.

*Figure 8. A diagonal seen by a flattening.*

The marked entries lie along a body diagonal. On the right keep the columns indexed by equal pairs. Stars represent the chosen nonzero weights.

## Exercises

*Exercise 8.1.* Give an exact rank formula for the sum of two weighted diagonals on the same finite index set. Include possible cancellation on a shared support.

*Hint.* Determine the new weights before counting anything.

*Solution 8.1.* At a diagonal entry the sum is $`w(i)+v(i)`. Elsewhere both entries vanish. Hence the sum is $`D_{w+v}` by extensionality. Apply Theorem 8.2 with the new weight function. In a duplicate-free enumeration count precisely the indices whose summed weight is nonzero. The test excludes a position with opposite weights even if both were nonzero individually.

*Lean.* diagSum, sumSupport.
-/

theorem diagSum [DecidableEq I] (w v : I → Rat) :
    plus (diagonal w) (diagonal v) =
    diagonal (fun i => w i + v i) := by
  funext i j k
  simp only [plus,diagonal]
  split <;> grind

theorem sumSupport [DecidableEq I] (w v : I → Rat)
    (xs : List I) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    hasRank (plus (diagonal w) (diagonal v))
      (xs.filter fun i =>
        decide (w i + v i ≠ 0)).length := by
  rw [diagSum]
  exact filteredRank _ xs nd all

/-!
*Exercise 8.2.* Show that every restriction of the infinite unit diagonal to the first $`n` coordinates in all modes has rank $`n`. Use the type of natural numbers strictly below $`n` as the new index type.

*Hint.* Select by the underlying natural value of each bounded index. Use the list of all bounded indices in order.

*Solution 8.2.* Equality of the underlying natural values is equivalent to equality of the bounded indices by extensionality. The selection is therefore the unit diagonal on the bounded indices. The standard list of these indices has length $`n`, has no duplicates and includes every such index. Since every weight is one it is a complete support list. Apply Theorem 8.2, including when $`n=0`.

*Lean.* finitePiece.
-/

theorem finitePiece (n : Nat) :
    hasRank ((select (@Fin.val n) (@Fin.val n)
      (@Fin.val n)).arr endless) n := by
  have e : (select (@Fin.val n) (@Fin.val n)
      (@Fin.val n)).arr endless =
      diagonal (fun _ : Fin n => 1) := by
    funext i j k
    simp [select,endless,diagonal,Fin.val_inj]
  rw [e]
  have h := diagRank (fun _ : Fin n => 1) (List.finRange n)
    (List.nodup_finRange n) (by intro i; simp)
  simpa using h

end A28.Rank

/-!
# 9. Reading a decomposition as a program
-/

namespace A28.Bilinear

/-!
Suppose a device accepts two arrays of scalars. It may form linear combinations of the first array and separately of the second. It pays for multiplying one result of each kind. A final linear stage can send a paid product to many output coordinates. What precisely does an upper bound on the number of such products certify?

We will use a coordinate model over the rationals. For finite index sets $`I,J,K`, the array $`T_{ijk}` specifies how much of $`x_i y_j` belongs in output $`k`. We call this the coefficient tensor. Its first two slots describe inputs and its third slot describes outputs. When using trilinear notation one would pair these outputs with a third array. We keep the output index visible in this chapter so that sharing a product across outputs is part of the problem.

The cost model is deliberately narrow. Coefficients can be arbitrary rationals. There is no price on additions, scalar multiplications by constants, or moving data. We count neither bit operations nor the memory needed to store the linear forms. See \[B-Bil\] for the relation of bilinear complexity to research on matrix multiplication. Here our goal is to check an exact finite certificate, including the interpretation of its input and output slots.

## Gates and their accounting

A gate is a triple $`(a,b,c)` of coefficient functions. Its tensor has entry $`a_i b_j c_k`. A program is a list of gates. Write $`[P]` for the sum of their tensors. We write $`R(T)\le r` to mean there is a program of length at most $`r` with $`[P]=T`. This notation is a witness predicate. It makes no demand for a procedure that finds a shortest program.
-/

variable {I J K P Q R U V W : Type}

abbrev Arr (I J K : Type) := I → J → K → Rat

structure Gate (I J K : Type) where
  left : I → Rat
  right : J → Rat
  out : K → Rat

abbrev Prog (I J K : Type) := List (Gate I J K)

def coeff : Prog I J K → Arr I J K
  | [], _, _, _ => 0
  | g :: gs, i, j, k =>
    g.left i * g.right j * g.out k + coeff gs i j k

def AtMost (T : Arr I J K) (r : Nat) :=
  ∃ p : Prog I J K, p.length ≤ r ∧ coeff p = T

/-!
## A sparse input convention

Represent a vector by a finite list of pairs $`(i,s)`, each contributing $`s` to coordinate $`i`. Indices may repeat. Given this list $`x`, let $`L_x(f)` add $`s f(i)` for all its pairs. This representation lets the same proofs handle symbolic index types with no enumeration. The rank interpretation in this part concerns finite arrays. The identities also apply to arbitrary index types tested on finite lists.

The specification at output $`k` is the iterated sum

$$`B_T(x,y)_k=L_x(i\mapsto L_y(j\mapsto T_{ijk})).`

Execution visits each gate and contributes $`L_x(a)L_y(b)c_k`. The two evaluators have different recursion structures. One walks input coordinates and the other walks the program.
-/

abbrev Input (I : Type) := List (I × Rat)

def lin : Input I → (I → Rat) → Rat
  | [], _ => 0
  | (i,s) :: xs, f => s*f i + lin xs f

def applyArr (T : Arr I J K)
    (x : Input I) (y : Input J) (k : K) :=
  lin x (fun i => lin y (fun j => T i j k))

def run : Prog I J K → Input I → Input J → K → Rat
  | [], _, _, _ => 0
  | g :: gs, x, y, k =>
    lin x g.left * lin y g.right * g.out k +
    run gs x y k

/-!
*Lemma 9.1.* For fixed $`x`, the functional $`L_x` preserves zero, sums and scalar multiples. In particular, if $`f` is a coefficient function, $`g` an arbitrary remainder and $`s,t` constants, then

$$`L_x(i\mapsto s f(i)t+g(i)) =s L_x(f)t+L_x(g).`

*Proof.* For the empty list all terms are zero. On adding $`(i,c)` the left side acquires $`c(s f(i)t+g(i))`. Distribute $`c` and move constants outside the summands. Together with the tail identity this gives the displayed law. The separate zero, sum and scaling claims use the corresponding scalar identities at each head in exactly the same induction.

*Lean.* linZero, linAdd, linScale, linTerm.
-/

theorem linZero (x : Input I) :
    lin x (fun _ => 0) = 0 := by
  induction x with
  | nil => rfl
  | cons h x ih => cases h; rw [lin, ih]; grind

theorem linAdd (x : Input I) (f g : I → Rat) :
    lin x (fun i => f i + g i) = lin x f + lin x g := by
  induction x with
  | nil => simp only [lin]; grind
  | cons h x ih => cases h; rw [lin, ih, lin, lin]; grind

theorem linScale (x : Input I) (f : I → Rat) (a : Rat) :
    lin x (fun i => a*f i) = a * lin x f := by
  induction x with
  | nil => simp only [lin]; grind
  | cons h x ih => cases h; rw [lin, ih, lin]; grind

theorem linTerm (x : Input I) (f g : I → Rat)
    (a b : Rat) :
    lin x (fun i => a*f i*b + g i) =
    a*lin x f*b + lin x g := by
  induction x with
  | nil => simp only [lin]; grind
  | cons h x ih => cases h; rw [lin, ih, lin, lin]; grind

/-!
*Theorem 9.2.* A program computes $`B_T` for every pair of sparse inputs and every output index if and only if its coefficient tensor is $`T`.

*Proof.* First execute any program $`P` against its own tensor. For the empty program both evaluators return zero. At a new gate, apply Lemma 9.1 in the inner input to extract $`a_i L_y(b)c_k`. Apply the lemma again in the outer input, using commutativity of the rational product. This produces exactly $`L_x(a)L_y(b)c_k`. The rest of the expression is the evaluation of the tail tensor, equal by induction to the tail execution. Thus coefficient equality suffices for correctness.

For necessity take the singleton inputs $`[(i,1)]` and $`[(j,1)]`. The specification at $`k` gives precisely $`T_{ijk}`. By the first direction execution on those inputs gives $`[P]_{ijk}`. Arbitrary choices of the three indices prove equality of functions.

*Lean.* pullGate, execution, probe, correct.
-/

theorem pullGate (g : Gate I J K) (gs : Prog I J K)
    (x : Input I) (y : Input J) (k : K) :
    applyArr (coeff (g::gs)) x y k =
    lin x g.left * lin y g.right * g.out k +
    applyArr (coeff gs) x y k := by
  unfold applyArr
  simp only [coeff, linTerm]
  have he (i : I) :
      g.left i * lin y g.right * g.out k =
      lin y g.right * g.left i * g.out k := by grind
  simp only [he, linTerm]
  grind

theorem execution (p : Prog I J K)
    (x : Input I) (y : Input J) (k : K) :
    run p x y k = applyArr (coeff p) x y k := by
  induction p with
  | nil => simp only [run, applyArr, coeff, linZero]
  | cons g gs ih => rw [run, pullGate, ih]

theorem probe (T : Arr I J K) (i : I) (j : J) (k : K) :
    applyArr T [(i,1)] [(j,1)] k = T i j k := by
  simp only [applyArr, lin]
  grind

theorem correct (p : Prog I J K) (T : Arr I J K) :
    (∀ x y k, run p x y k = applyArr T x y k) ↔
    coeff p = T := by
  constructor
  · intro h
    funext i j k
    have hh := h [(i,1)] [(j,1)] k
    rw [execution, probe, probe] at hh
    exact hh
  · intro h x y k
    rw [execution, h]

/-!
*Corollary 9.3.* The predicate $`R(T)\le r` is equivalent to the existence of a correct program with at most $`r` paid products.

*Proof.* Keep the same list and the same length bound. In either direction replace the remaining requirement using Theorem 9.2. The list, including the output routing of every gate, is unchanged.

*Lean.* costMeaning.
-/

theorem costMeaning (T : Arr I J K) (r : Nat) :
    AtMost T r ↔ ∃ p : Prog I J K, p.length ≤ r ∧
      ∀ x y k, run p x y k = applyArr T x y k := by
  simp only [AtMost, correct]

/-!
*Figure 9. One charged multiplication.*

Linear forms act on the two sparse inputs. The product of their evaluations multiplies an entire output vector. Count the centrally marked operation when measuring the length of a program.

## Exercises

*Exercise 9.1.* The sparse representation allows cancellation among repeated indices. Prove that adding adjacent contributions $`(i,s)` and $`(i,t)` at the front of an input is equivalent to adding $`(i,s+t)`. Show also how to extend this observation to a pair of contributions occurring after an arbitrary prefix.

*Hint.* Separate evaluation on a concatenation into two rational sums.

*Solution 9.1.* Induction on the first list gives $`L_{u v}(f)=L_u(f)+L_v(f)` for concatenation. At the front, the two terms add to $`(s+t)f(i)`. For an arbitrary prefix apply the concatenation identity on both sides and replace only the suffix. Taking $`f` to be the inner evaluator of the specification gives the asserted equivalence for the first input of any tensor.

*Lean.* linAppend, mergeInput.
-/

theorem linAppend (x z : Input I) (f : I → Rat) :
    lin (x ++ z) f = lin x f + lin z f := by
  induction x with
  | nil => simp only [List.nil_append, lin]; grind
  | cons h x ih =>
    cases h
    rw [List.cons_append, lin, ih, lin]
    grind

theorem mergeInput (T : Arr I J K) (x z : Input I)
    (y : Input J) (i : I) (s t : Rat) (k : K) :
    applyArr T (x ++ (i,s)::(i,t)::z) y k =
    applyArr T (x ++ (i,s+t)::z) y k := by
  unfold applyArr
  rw [linAppend, linAppend, lin, lin, lin]
  grind

/-!
*Exercise 9.2.* Characterize zero cost. In particular, give a test on a single entry which rules out a zero-length certificate.

*Hint.* Examine the length inequality before trying to reason about any input values.

*Solution 9.2.* A list of length at most zero must be empty. Its coefficients are all zero. Conversely, if each entry is zero, function extensionality identifies the tensor with the empty program. Thus a nonzero value at even one specified triple contradicts a zero-cost certificate. The characterization requires no nonemptiness assumptions on the three index sets.

*Lean.* zeroCost, positiveWitness.
-/

theorem zeroCost (T : Arr I J K) :
    AtMost T 0 ↔ ∀ i j k, T i j k = 0 := by
  constructor
  · rintro ⟨p,h,rfl⟩
    cases p with
    | nil => intro i j k; rfl
    | cons g gs => simp at h
  · intro h
    refine ⟨[], by simp, ?_⟩
    funext i j k
    exact (h i j k).symm

theorem positiveWitness (T : Arr I J K) (i : I)
    (j : J) (k : K) (h : T i j k ≠ 0) :
    ¬ AtMost T 0 := fun hz => h ((zeroCost T).mp hz i j k)

/-!
*Exercise 9.3.* Scale every weight of a sparse vector by the same rational. Prove a formula for the transformed linear measurement. Use it to establish simultaneous scaling of both inputs of the tensor specification.

*Hint.* Scale the weights themselves, without changing or comparing their indices. Handle the inner input before extracting its scale from the outer measurement.

*Solution 9.3.* Scaling the weights by $`s` turns each head contribution $`a f(i)` into $`s a f(i)`. Induction factors out $`s` from the whole measurement. Thus scaling the second input by $`t` introduces a factor $`t` in each inner result. The linearity of the outer functional moves it outside. Scaling the first input contributes another factor $`s`. The resulting output is $`st B_T(x,y)_k`, including when either input contains canceling entries.

*Lean.* linWeights, inputScale.
-/

def weights (s : Rat) (x : Input I) : Input I :=
  x.map (fun p => (p.1, s*p.2))

theorem linWeights (s : Rat) (x : Input I) (f : I → Rat) :
    lin (weights s x) f = s*lin x f := by
  unfold weights
  induction x with
  | nil => simp only [List.map_nil, lin]; grind
  | cons h x ih =>
    cases h
    simp only [List.map_cons, lin]
    rw [ih]
    grind

theorem inputScale (T : Arr I J K)
    (x : Input I) (y : Input J) (k : K) (s t : Rat) :
    applyArr T (weights s x) (weights t y) k =
    s*t*applyArr T x y k := by
  simp only [applyArr, linWeights, linScale]
  grind

/-!
# 10. Changing coordinates without buying gates

A published multiplication scheme often uses a different choice of coordinates from the application at hand. The discrepancy can be much larger than a permutation of entries. A single input coordinate of the new problem might feed several old inputs with different weights. Several old outputs might be combined into one. This chapter records the exact condition that lets us reuse the paid part of the old program.

Think of a coefficient transform as three families of sparse lists. For each new first index $`u`, the list $`A_u` tells how its unit input contributes to old input coordinates. Use $`B_v` similarly in the second slot. In the output slot $`C_w` is the functional reading the desired new output from the old answers. Thus the formal recipes all go from new indices to lists of old ones. Their operational interpretations differ on the input and output sides.

## Compiling the linear changes

Our new tensor is

$$`T'_{uvw}=L_{C_w}(k\mapsto B_T(A_u,B_v)_k).`

Call this transformation a restriction. It need not be invertible. A coordinate erased by the transformation is permitted to have carried information in the old problem. The name does not mean that all three changes have to be deletions.
-/

abbrev Recipe (U I : Type) := U → Input I

def transform (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (T : Arr I J K) : Arr U V W :=
  fun u v w => lin (C w) (applyArr T (A u) (B v))

def recode (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (g : Gate I J K) : Gate U V W :=
  ⟨fun u => lin (A u) g.left,
   fun v => lin (B v) g.right,
   fun w => lin (C w) g.out⟩

/-!
*Theorem 10.1.* Replacing each gate $`(a,b,c)` by the three functions

$$`u\mapsto L_{A_u}(a),\quad v\mapsto L_{B_v}(b),\quad w\mapsto L_{C_w}(c)`

gives the transformed coefficient tensor, with unchanged list length. In particular $`R(T)\le r` implies $`R(T')\le r`.

*Proof.* For the empty program every intermediate result vanishes. For a head gate, apply the extraction identity of Theorem 9.2 to the two input recipes. We get the product of the first two transformed functions times $`c_k`, plus the evaluation of the old tail. The output functional distributes over this sum. Its first term is the product of the three new functions. Its second term is the transformed tail tensor, which agrees with the recoded tail by induction. Mapping a list preserves length, so the resulting certificate has the old budget. Zero gates created by the transformation are harmless.

*Lean.* compiled, transformCost.
-/

theorem compiled (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (p : Prog I J K) :
    coeff (p.map (recode A B C)) =
    transform A B C (coeff p) := by
  induction p with
  | nil =>
    funext u v w
    change 0 = lin (C w)
      (fun k => applyArr (coeff []) (A u) (B v) k)
    simp only [applyArr, coeff, linZero]
  | cons g p ih =>
    funext u v w
    have he : applyArr (coeff (g::p)) (A u) (B v) =
        (fun k => lin (A u) g.left * lin (B v) g.right
          * g.out k + applyArr (coeff p) (A u) (B v) k) :=
      funext (pullGate g p (A u) (B v))
    rw [List.map_cons, coeff, ih]
    unfold transform
    rw [he, linAdd, linScale]
    rfl

theorem transformCost {T : Arr I J K} {r : Nat}
    (A : Recipe U I) (B : Recipe V J) (C : Recipe W K)
    (h : AtMost T r) : AtMost (transform A B C T) r := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨p.map (recode A B C), ?_, compiled A B C p⟩
  rwa [List.length_map]

/-!
## Composition by substitution

To compose recipes $`A` and $`D`, expand each entry $`(u,s)` of $`D_p` into the whole list $`A_u` with all weights multiplied by $`s`, and concatenate these expansions. We write $`D*A` for the resulting recipe. This can make the linear stage long. The following statement concerns exact equivalence of the paid programs.

*Lemma 10.2.* For every $`f` we have

$$`L_{(D*A)_p}(f)=L_{D_p}(u\mapsto L_{A_u}(f)).`

*Proof.* Induct on the outer list. For its head $`(u,s)`, the expanded block contributes $`s L_{A_u}(f)` by Exercise 9.3. Split this block off with the concatenation identity of Exercise 9.1. Induction evaluates the remaining blocks, giving precisely the recursion on the right.

*Lean.* expansion, substitution.
-/

def expand (A : Recipe U I) (x : Input U) : Input I :=
  x.flatMap (fun p => weights p.2 (A p.1))

def composeR (A : Recipe U I) (D : Recipe P U) :
    Recipe P I := fun i => expand A (D i)

theorem expansion (A : Recipe U I) (x : Input U)
    (f : I → Rat) :
    lin (expand A x) f = lin x (fun u => lin (A u) f) := by
  unfold expand
  induction x with
  | nil => rfl
  | cons h x ih =>
    cases h
    rw [List.flatMap_cons, linAppend, linWeights, ih, lin]

theorem substitution (A : Recipe U I) (D : Recipe P U)
    (f : I → Rat) (i : P) :
    lin (composeR A D i) f =
    lin (D i) (fun u => lin (A u) f) := expansion _ _ _

/-!
*Proposition 10.3.* Recoding a program twice gives exactly the list obtained by a single recoding with the three composite recipes. On a tensor supplied as a program this also gives equality of the two tensor transformations.

*Proof.* For a single gate apply Lemma 10.2 in each of its three fields. Function extensionality identifies the resulting coefficient functions, hence the gates. Composition of list maps gives equality of programs gate by gate in the original order. Apply the coefficient evaluator to this equality and use Theorem 10.1 to translate both sides into tensor expressions. This proof avoids any need to specify an order for six nested sums.

*Lean.* singleRecode, doubleRecode, transformTwice.
-/

theorem singleRecode (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (D : Recipe P U) (E : Recipe Q V)
    (F : Recipe R W) (g : Gate I J K) :
    recode D E F (recode A B C g) =
    recode (composeR A D) (composeR B E) (composeR C F)
      g := by
  unfold recode
  simp only [substitution]

theorem doubleRecode (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (D : Recipe P U) (E : Recipe Q V)
    (F : Recipe R W) (p : Prog I J K) :
    (p.map (recode A B C)).map (recode D E F) =
    p.map (recode (composeR A D) (composeR B E)
      (composeR C F)) := by
  rw [List.map_map]
  exact congrArg (fun f => p.map f)
    (funext (singleRecode A B C D E F))

theorem transformTwice (A : Recipe U I) (B : Recipe V J)
    (C : Recipe W K) (D : Recipe P U) (E : Recipe Q V)
    (F : Recipe R W) (p : Prog I J K) :
    transform D E F (transform A B C (coeff p)) =
    transform (composeR A D) (composeR B E)
      (composeR C F) (coeff p) := by
  rw [← compiled, ← compiled, doubleRecode, compiled]

/-!
## Exercises

*Exercise 10.1.* Given functions $`a,b,c` from new to old index sets, define the tensor obtained by reading $`T_{a(u)b(v)c(w)}`. Prove that it fits every old budget. Determine whether your proof needs injectivity of the functions.

*Hint.* Use unit singleton recipes in all three slots.

*Solution 10.1.* The two input singletons read a single coefficient by the probe identity of Theorem 9.2. The output singleton uses weight one at its requested coordinate, so the transformed tensor agrees with the indicated read at every triple. Apply Theorem 10.1. Repeated readings simply reuse the same coefficient function values. The argument allows arbitrary functions, including constant functions when those are available.

*Lean.* readCost.
-/

def readAt (a : U → I) (b : V → J) (c : W → K)
    (T : Arr I J K) : Arr U V W :=
  fun i j k => T (a i) (b j) (c k)

def singleR (a : U → I) : Recipe U I := fun i => [(a i,1)]

theorem readCost {T : Arr I J K} {r : Nat}
    (a : U → I) (b : V → J) (c : W → K)
    (h : AtMost T r) : AtMost (readAt a b c T) r := by
  have he : readAt a b c T =
      transform (singleR a) (singleR b) (singleR c) T := by
    funext u v w
    simp only [readAt, transform, singleR, lin, probe]
    grind
  rw [he]
  exact transformCost _ _ _ h

/-!
*Exercise 10.2.* Suppose every old coordinate can be recovered from the read tensor by choosing one of its copies in each slot. Give a condition on the index functions that expresses this requirement, and prove equality of feasible budgets. Distinguish this from assuming mere injectivity of the reading maps.

*Hint.* Write the recovery rule on each old index before applying the previous exercise a second time.

*Solution 10.2.* Choose functions $`a',b',c'` with $`a(a'(i))=i` and the analogous equations for $`b,c`. Reading the new tensor along these functions recovers $`T` entry by entry. Exercise 10.1 in the forward direction transfers every original budget to the read tensor. Applying it to the recovery rule transfers every new budget back. The required condition specifies that all original indices are covered. It places no limit on how many copies of a covered index appear.

*Lean.* recoverCost.
-/

theorem recoverCost (T : Arr I J K) (r : Nat)
    (a : U → I) (b : V → J) (c : W → K)
    (f : I → U) (g : J → V) (h : K → W)
    (ha : ∀ i, a (f i) = i) (hb : ∀ j, b (g j) = j)
    (hc : ∀ k, c (h k) = k) :
    AtMost (readAt a b c T) r ↔ AtMost T r := by
  constructor
  · intro hp
    have ht := readCost f g h hp
    have he : readAt f g h (readAt a b c T) = T := by
      funext i j k
      simp only [readAt, ha, hb, hc]
    rwa [he] at ht
  · exact readCost a b c

/-!
*Exercise 10.3.* A change of units multiplies every output by a common rational $`s`. Show that it preserves all upper certificates in the forward direction. Give a reverse certificate if a rational $`t` satisfies $`ts=1`. Explain exactly what happens for $`s=0`.

*Hint.* Change only the singleton weight on the output side. The two input probes should still have weight one.

*Solution 10.3.* Each new coefficient is the original coefficient multiplied by $`s` because the output list reads the index with weight $`s`. Thus Theorem 10.1 gives a certificate at the same budget. If $`ts=1`, repeat this operation with $`t` and use associativity to recover the original coefficient. This proves equality of budgets for such a pair of scales. At scale zero every entry vanishes irrespective of the original coefficients. Exercise 9.2 therefore supplies a zero-cost program. This last certificate uses the empty list even when the generic compiler would have retained several zero gates.

*Lean.* scaleCost, undoScale, eraseOutput.
-/

def times (s : Rat) (T : Arr I J K) : Arr I J K :=
  fun i j k => s*T i j k

theorem scaleCost {T : Arr I J K} {r : Nat} (s : Rat)
    (h : AtMost T r) : AtMost (times s T) r := by
  have he : times s T = transform (singleR id)
      (singleR id) (fun k => [(k,s)]) T := by
    funext i j k
    simp only [transform, singleR, lin, probe, times, id]
    grind
  rw [he]
  exact transformCost _ _ _ h

theorem undoScale {T : Arr I J K} {r : Nat}
    (s t : Rat) (h : t*s = 1) :
    AtMost (times s T) r ↔ AtMost T r := by
  refine ⟨?_, scaleCost s⟩
  intro hp
  have he : times t (times s T) = T := by
    funext i j k
    unfold times
    rw [← Rat.mul_assoc, h]
    grind
  have hh := scaleCost t hp
  rwa [he] at hh

theorem eraseOutput (T : Arr I J K) :
    AtMost (times 0 T) 0 := by
  apply (zeroCost _).mpr
  intro i j k
  unfold times
  grind

/-!
# 11. Batching and the direct sum

When a client requests two products, a missing detail can completely change the tensor. Perhaps the two computations use the same inputs and only their sum is returned. Perhaps the inputs are independent and both answers must remain available. A third possibility is that a single pair of inputs is supplied but both output vectors are wanted. We set up exact constructions for these interfaces. The aim is to make the cost of a particular construction visible without assuming that every program must follow it.

## Combining answers on the same coordinates

For arrays on the same three index sets let $`T+S` denote entrywise addition. Concatenation appends all the gates of the second program to the first. Both programs read the same input lists.
-/

def total (T S : Arr I J K) : Arr I J K :=
  fun i j k => T i j k + S i j k

/-!
*Proposition 11.1.* Concatenation realizes $`T+S` from any two certificates for $`T` and $`S`. In particular the budgets $`r` and $`s` give budget $`r+s`.

*Proof.* Induct on the first list. The empty list contributes zero to each coefficient. Removing a head gate from a nonempty list leaves the concatenation of its tail with the second list. By induction the latter has coefficient equal to the tail coefficient plus the second coefficient. Reassociate the rational sum to incorporate the head. List length is additive under concatenation, giving the budget claim.

*Lean.* appendCoeff, sumCost.
-/

theorem appendCoeff (p q : Prog I J K) :
    coeff (p ++ q) = total (coeff p) (coeff q) := by
  induction p with
  | nil =>
    funext i j k
    simp only [List.nil_append, total, coeff]
    grind
  | cons g p ih =>
    funext i j k
    rw [List.cons_append, coeff, ih]
    simp only [total, coeff]
    grind

theorem sumCost {T S : Arr I J K} {r s : Nat}
    (ht : AtMost T r) (hs : AtMost S s) :
    AtMost (total T S) (r+s) := by
  obtain ⟨p,hp,rfl⟩ := ht
  obtain ⟨q,hq,rfl⟩ := hs
  refine ⟨p ++ q, ?_, appendCoeff p q⟩
  rw [List.length_append]
  exact Nat.add_le_add hp hq

/-!
## Keeping the interfaces separate

Use a tagged union in each slot. The left tags describe $`T` and the right tags describe $`S`. Set $`T\oplus S` equal to $`T` on the all-left block, to $`S` on the all-right block, and to zero on every mixed block. Even when the two input types are identical, tagging ensures that the positions remain distinct.

The two padding recipes read a unit coordinate on their own side and the empty list on the opposite side. Thus a candidate program can be built out of two recodings followed by concatenation. The zero conditions at the mixed triples are part of the specification of correctness.
-/

def block (T : Arr I J K) (S : Arr P Q R) :
    Arr (I ⊕ P) (J ⊕ Q) (K ⊕ R)
  | .inl i, .inl j, .inl k => T i j k
  | .inr p, .inr q, .inr r => S p q r
  | _, _, _ => 0

def takeL : Recipe (I ⊕ P) I
  | .inl i => [(i,1)]
  | .inr _ => []

def takeR : Recipe (I ⊕ P) P
  | .inl _ => []
  | .inr p => [(p,1)]

/-!
*Theorem 11.2.* Given $`R(T)\le r` and $`R(S)\le s`, we have $`R(T\oplus S)\le r+s`. Conversely, any budget for $`T\oplus S` is a budget for each of $`T` and $`S` separately.

*Proof.* Sum the two transformed arrays built with the padding recipes. At an all-left triple the first array reproduces $`T` by the probe calculation. The second array vanishes because the output list is empty. At an all-right triple the roles reverse. At a mixed triple each evaluation encounters an empty list in at least one slot and is zero. These eight tag patterns exhaust the product. Theorem 10.1 and Proposition 11.1 now give the upper certificate.

In the reverse direction read the full tensor along the left injections in all three slots. This produces $`T` and preserves the budget by Exercise 10.1. The right injections do the same for $`S`. These are two separate readings of the entire certificate.

*Lean.* padded, blockCost, blockRead.
-/

theorem padded (T : Arr I J K) (S : Arr P Q R) :
    block T S =
    total (transform takeL takeL takeL T)
      (transform takeR takeR takeR S) := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp only [block, total, transform, takeL,
      takeR, lin, applyArr] <;> grind

theorem blockCost {T : Arr I J K} {S : Arr P Q R}
    {r s : Nat} (ht : AtMost T r) (hs : AtMost S s) :
    AtMost (block T S) (r+s) := by
  rw [padded]
  exact sumCost (transformCost _ _ _ ht)
    (transformCost _ _ _ hs)

theorem blockRead {T : Arr I J K} {S : Arr P Q R}
    {r : Nat} (h : AtMost (block T S) r) :
    AtMost T r ∧ AtMost S r :=
  ⟨readCost Sum.inl Sum.inl Sum.inl h,
   readCost Sum.inr Sum.inr Sum.inr h⟩

/-!
It is tempting to partition an arbitrary certificate into two lists and argue that one pays for the left problem and the other for the right. Our construction only produces certificates of this form in the upper-bound direction. For the research history of the stronger additivity question and the importance of unrestricted decompositions see Shitov \[B-Sum\]. We use no counterexample or additivity theorem here.

## Iterated batches

Let $`D_n(I)` be a recursively tagged family with no indices for zero requests and one fresh copy of $`I` followed by $`D_n(I)` at the successor. For $`n` requests use the zero tensor at zero, adjoining one copy of $`T` by direct sum at each successor. Call the resulting tensor $`T^{\oplus n}`.
-/

def Tags (I : Type) : Nat → Type
  | 0 => Empty
  | n+1 => I ⊕ Tags I n

def batch (T : Arr I J K) :
    (n : Nat) → Arr (Tags I n) (Tags J n) (Tags K n)
  | 0 => fun _ _ _ => 0
  | n+1 => block T (batch T n)

/-!
*Corollary 11.3.* A budget $`r` for one task gives budget $`nr` for $`n` independent copies. Every budget for a positive batch also works for the original task.

*Proof.* The empty batch uses the empty list. At each successor apply Theorem 11.2 with the new task on the left and the previously constructed batch on the right. The cost is $`r+nr=(n+1)r`. For a positive batch use its first left injection to recover the original.

*Lean.* batchCost, unbatch.
-/

theorem batchCost {T : Arr I J K} {r : Nat}
    (h : AtMost T r) (n : Nat) :
    AtMost (batch T n) (n*r) := by
  induction n with
  | zero => exact ⟨[], by simp, rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*r) r]
    exact blockCost h ih

theorem unbatch {T : Arr I J K} {n r : Nat}
    (h : AtMost (batch T (n+1)) r) : AtMost T r :=
  (blockRead (T := T) (S := batch T n) h).1

/-!
*Figure 11. Two tasks kept disjoint.*

Fix an output block and compare the block labels on the two inputs. The schematic grid marks the two regions which can contribute across the two tasks. A mixed pair must produce zero.

## Exercises

*Exercise 11.1.* Suppose both maps have the same inputs but unrelated output spaces. Build the tensor that returns both answers at budget $`r+s`. Specialize to two identical maps and improve this budget by routing instead of duplicating the computation.

*Hint.* Use a common input recipe that writes into both tagged blocks. For identical maps it suffices to copy the output coordinates.

*Solution 11.1.* Send input $`i` to the two tagged copies with weight one each, and do likewise for $`j`. At a left output only the left-left contribution survives and at a right output only the right-right contribution survives. Applying this change to Theorem 11.2 yields the sum budget. In the identical case read one original output for either tag by forgetting the tag. This is a reading in the sense of Exercise 10.1, so the original budget $`r` suffices. The reduction rests on equality of the requested inputs as well as of the maps.

*Lean.* jointCost, duplicated.
-/

def joint (T : Arr I J K) (S : Arr I J R) :
    Arr I J (K ⊕ R)
  | i, j, .inl k => T i j k
  | i, j, .inr k => S i j k

def both : Recipe I (I ⊕ I) :=
  fun i => [(Sum.inl i,1),(Sum.inr i,1)]

theorem jointCost {T : Arr I J K} {S : Arr I J R}
    {r s : Nat} (ht : AtMost T r) (hs : AtMost S s) :
    AtMost (joint T S) (r+s) := by
  have he : joint T S =
      transform both both (singleR id) (block T S) := by
    funext i j k
    cases k <;> simp only [joint, transform, both,
      singleR, id, lin, applyArr, block] <;> grind
  rw [he]
  exact transformCost _ _ _ (blockCost ht hs)

theorem duplicated {T : Arr I J K} {r : Nat}
    (h : AtMost T r) : AtMost (joint T T) r := by
  have he : joint T T =
      readAt id id (Sum.elim id id) T := by
    funext i j k
    cases k <;> rfl
  rw [he]
  exact readCost _ _ _ h

/-!
*Exercise 11.2.* Compare returning the sum of $`T` and its negative with computing them on independent inputs. Give a concrete obstruction to zero cost in the second problem whenever $`T` has a nonzero entry.

*Hint.* Use the same scalar negation in both problems. Change only the interface.

*Solution 11.2.* For the shared sum every coefficient is $`a+(-1)a=0`, so the zero-cost test applies. For the independent problem read the left summand from a hypothetical zero-budget certificate. This would give a zero-budget certificate for $`T`, contrary to the specified nonzero entry. Cancellation in the first problem does not entail cancellation in a tagged union.

*Lean.* cancelSum, independentNonzero.
-/

theorem cancelSum (T : Arr I J K) :
    AtMost (total T (times (-1) T)) 0 := by
  apply (zeroCost _).mpr
  intro i j k
  unfold total times
  grind

theorem independentNonzero (T : Arr I J K)
    (i : I) (j : J) (k : K) (h : T i j k ≠ 0) :
    ¬ AtMost (block T (times (-1) T)) 0 :=
  fun hz => positiveWitness T i j k h (blockRead hz).1

/-!
# 12. Multiplication with two coefficients

A multiplication table is a useful place to study sharing. Each entry prescribes a product of two basis elements. The task is to compute all the coefficients of a product of arbitrary linear combinations. We will begin with two polynomials $`a+bX` and $`c+dX`. There are three output positions, including the quadratic coefficient. Then we will impose a relation on $`X^2`, changing the output space while keeping both input spaces fixed.

The two-part product trick is historically associated with fast integer multiplication. For the original computational setting see Karatsuba and Ofman \[B-KO\]. The objects here are coefficient arrays. We make no claim about digit carries, asymptotic bit operations or the cost of additions in an implementation with finite precision.

## Three scalar products

The input tags are the two Boolean values, with false standing for the constant coefficient and true for the linear coefficient. The output tags are low, middle and high, denoted by $`L,M,H`. Define the polynomial multiplication tensor $`P` on a pair of Boolean tags to return the corresponding unit vector. Two constants give $`L`, two linear terms give $`H` and mixed tags give $`M`.

Our proposed gates compute $`p=ac`, $`q=bd` and $`r=(a+b)(c+d)`. Route $`p` to $`(1,-1,0)`, $`q` to $`(0,-1,1)` and $`r` to $`(0,1,0)`. It is important to specify all three routing vectors. Computing a short list of useful intermediate products alone does not say how to recover the requested answer.
-/

inductive Degree where
  | low | mid | high

def bits (a b : Rat) : Bool → Rat
  | false => a
  | true => b

def triple (a b c : Rat) : Degree → Rat
  | .low => a
  | .mid => b
  | .high => c

def poly : Arr Bool Bool Degree
  | false, false => triple 1 0 0
  | true, true => triple 0 0 1
  | _, _ => triple 0 1 0

def three : Prog Bool Bool Degree :=
  [⟨bits 1 0, bits 1 0, triple 1 (-1) 0⟩,
   ⟨bits 0 1, bits 0 1, triple 0 (-1) 1⟩,
   ⟨bits 1 1, bits 1 1, triple 0 1 0⟩]

def pairIn (a b : Rat) : Input Bool :=
  [(false,a),(true,b)]

/-!
*Theorem 12.1.* The three gates certify $`R(P)\le3`. On the displayed polynomial inputs their execution returns the vector $`(ac,ad+bc,bd)`.

*Proof.* Check the gate coefficients on four input tag pairs. On a constant pair the first and third gates have input factor one, and their output vectors add to the low unit vector. On a linear pair the second and third combine to the high unit vector. On either mixed pair only the third contributes. This checks the full tensor, and the list length is three. On general inputs the three contributions add to $`(p,r-p-q,q)`. Distributing the two sums in $`r` and removing $`p,q` leaves $`ad+bc`, as required.

*Lean.* threeTable, polyCost, polynomialProduct.
-/

theorem threeTable : coeff three = poly := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp only [three, coeff, bits, triple, poly] <;> grind

theorem polyCost : AtMost poly 3 :=
  ⟨three, by decide, threeTable⟩

theorem polynomialProduct (a b c d : Rat) :
    run three (pairIn a b) (pairIn c d) =
      triple (a*c) (a*d+b*c) (b*d) := by
  funext k
  cases k <;> simp only [three, run, pairIn, lin,
    bits, triple] <;> grind

/-!
## Changing the multiplication law

Fix two rational constants $`s,t` and prescribe $`X^2=s+tX`. In the basis $`1,X` the product table has columns of output coefficients $`(1,0)` on the constant pair, $`(0,1)` on both mixed pairs, and $`(s,t)` on the linear pair. Call this tensor $`A_{s,t}`. The input dimension has stayed fixed and the output now has only two coordinates. For a uniform algorithm we would like to reuse a program checked before the parameters were specified.
-/

def algebra (s t : Rat) : Arr Bool Bool Bool
  | false, false => bits 1 0
  | true, true => bits s t
  | _, _ => bits 0 1

def reduceOut (s t : Rat) : Recipe Bool Degree
  | false => [(.low,1),(.high,s)]
  | true => [(.mid,1),(.high,t)]

/-!
*Proposition 12.2.* Every $`A_{s,t}` has a three-product certificate. More precisely its multiplication on the input pairs is

$$`(ac+sbd,\ ad+bc+tbd).`

*Proof.* Apply the output recipes $`L+sH` and $`M+tH` to $`P`, using unchanged input coordinates. Their images of the three unit vectors are exactly the three output vectors of the new multiplication table. This proves tensor equality. Theorem 10.1 gives the cost at once. For the displayed multiplication, each pair of input terms contributes the product of its coefficients times its table vector. Collecting those four terms gives the result, including the two uses of $`bd`.

*Lean.* quotientTable, quotientCost, quotientProduct.
-/

theorem quotientTable (s t : Rat) :
    algebra s t = transform (singleR id) (singleR id)
      (reduceOut s t) poly := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp only [algebra, transform, singleR, id, reduceOut,
      lin, probe, poly, triple, bits] <;> grind

theorem quotientCost (s t : Rat) :
    AtMost (algebra s t) 3 := by
  rw [quotientTable]
  exact transformCost _ _ _ polyCost

theorem quotientProduct (s t a b c d : Rat) :
    applyArr (algebra s t) (pairIn a b) (pairIn c d) =
    bits (a*c+s*b*d) (a*d+b*c+t*b*d) := by
  funext k
  cases k <;> simp only [applyArr, pairIn, lin,
    algebra, bits] <;> grind

/-!
## The split case

When $`X^2=1`, the two evaluations at $`1` and $`-1` are natural candidates for the paid products. Let $`h` be a rational with $`2h=1`. Use one gate with input coefficients $`(1,1)` on both sides and output $`(h,h)`. The second gate uses $`(1,-1)` on both sides and output $`(h,-h)`.

*Theorem 12.3.* The split algebra $`A_{1,0}` admits a certificate of length two.

*Proof.* On matching input tags both gate input products are one, so the output is $`(2h,0)`. On unequal tags the second input product is negative one, giving $`(0,2h)`. These are the required entries since $`2h=1`. The rational value $`1/2` supplies the scalar. This refines the uniform construction for one particular choice of multiplication law.

*Lean.* splitTable, splitCost.
-/

def splitProg (h : Rat) : Prog Bool Bool Bool :=
  [⟨bits 1 1, bits 1 1, bits h h⟩,
   ⟨bits 1 (-1), bits 1 (-1), bits h (-h)⟩]

theorem splitTable (h : Rat) (hh : 2*h = 1) :
    coeff (splitProg h) = algebra 1 0 := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp only [splitProg, coeff, bits, algebra] <;> grind

theorem splitCost : AtMost (algebra 1 0) 2 :=
  ⟨splitProg (1/2), by decide, splitTable _ (by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind))⟩

/-!
*Figure 12. Recovering the middle coefficient.*

The outer products feed their own outputs and enter the middle coefficient with negative signs. The center product carries both of the mixed terms needed for that coefficient.

## Exercises

*Exercise 12.1.* Prove that no choice of $`s,t` permits the table $`A_{s,t}` to be computed by a single gate. Conclude that the two-product protocol in the split case is optimal within our model.

*Hint.* Fix the first input to the constant basis element. Inspect two output coordinates of the remaining one-input map.

*Solution 12.1.* For any single gate, write $`m_{jk}=a_0 b_j c_k`. Then

$$`m_{00}m_{11}=m_{01}m_{10}`

by commutativity of scalar products. The empty program satisfies the same equation. For $`A_{s,t}` at first input tag zero the remaining table has diagonal entries one and off-diagonal entries zero. It violates the equation independently of the reduction law for $`X^2`. Therefore budget one is impossible. Together with Theorem 12.3 this certifies exact budget two for the split case.

*Lean.* oneRelation, notOne, splitExact.
-/

theorem oneRelation (p : Prog Bool Bool Bool)
    (h : p.length ≤ 1) :
    let m := coeff p false
    m false false * m true true =
    m false true * m true false := by
  cases p with
  | nil => rfl
  | cons g q =>
    cases q with
    | nil => simp only [coeff]; grind
    | cons k r => simp at h

theorem notOne (s t : Rat) :
    ¬ AtMost (algebra s t) 1 := by
  rintro ⟨p,hp,he⟩
  have hh := oneRelation p hp
  rw [he] at hh
  simp only [algebra, bits] at hh
  grind

theorem splitExact :
    AtMost (algebra 1 0) 2 ∧ ¬ AtMost (algebra 1 0) 1 :=
  ⟨splitCost, notOne _ _⟩

/-!
*Exercise 12.2.* The split gates rely on evaluating at two points compatible with the imposed relation. Characterize a compatible rational evaluation at $`u` for the general table $`A_{s,t}`. Require multiplication to be preserved for every pair of inputs.

*Hint.* First test the pair $`X,X`. For sufficiency distribute the product of the two scalar evaluations.

*Solution 12.2.* Evaluating the output of $`X` times $`X` gives $`s+tu`. Evaluating each input first and then multiplying gives $`u^2`. Hence $`s+tu=u^2` is necessary. Conversely in the general evaluated output the coefficient of $`bd` is $`s+tu`. Replacing it by $`u^2` gives exactly $`(a+bu)(c+du)`. This distinguishes a linear evaluation from one that also respects the multiplication. Only the latter automatically gives a scalar product compatible with this quotient.

*Lean.* evaluationRule.
-/

theorem evaluationRule (s t u : Rat) :
    (∀ a b c d : Rat,
      a*c+s*b*d + u*(a*d+b*c+t*b*d) =
      (a+b*u)*(c+d*u)) ↔ s+t*u = u*u := by
  constructor
  · intro h
    have hh := h 0 1 0 1
    grind
  · intro h a b c d
    have hh := congrArg (fun z => z*b*d) h
    grind

/-!
# 13. Seven products for two by two matrices

We turn to the matrix multiplication tensor. Our first task is to settle an index convention that will serve both ordinary multiplication and the permutation arguments of Chapter 15. Let $`I` label rows of the first matrix, $`J` the shared dimension and $`K` the columns of the second matrix. The three slots are labeled by

$$`I\times J,\qquad J\times K,\qquad K\times I.`

In particular the output coordinate for entry $`(i,k)` is tagged $`(k,i)`. Think of three arrows forming a directed triangle. A coefficient is one precisely when successive endpoints match, and zero otherwise. Write $`M(I,J,K)` for this array. We use decidable equality on each indexing type to perform the tests.

Volker Strassen's original short paper \[B-Str\] is an instructive companion to this chapter. We will verify an explicit seven-product formula, with the output routing adapted to the triangle convention. This is an upper certificate. We do not prove minimality or count the additions required by any particular straight-line implementation.

## Two descriptions of square multiplication
-/

def eqBit [DecidableEq I] (a b : I) : Rat :=
  if a = b then 1 else 0

def mm (I J K : Type) [DecidableEq I] [DecidableEq J]
    [DecidableEq K] : Arr (I × J) (J × K) (K × I) :=
  fun x y z =>
    eqBit x.2 y.1 * eqBit y.2 z.1 * eqBit z.2 x.1

abbrev Cell := Bool × Bool
abbrev Square := Cell → Rat

def quad (a b c d : Rat) : Square
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

def dense (A : Square) : Input Cell :=
  [((false,false), A (false,false)),
   ((false,true), A (false,true)),
   ((true,false), A (true,false)),
   ((true,true), A (true,true))]

def product2 (A B : Square) : Square := fun z =>
  A (z.2,false)*B (false,z.1) +
  A (z.2,true)*B (true,z.1)

/-!
Let $`A,B` be arbitrary functions on pairs of Boolean tags. We use the order $`00,01,10,11` when writing four entries as a list. A dense input supplies the four values in this order, including any zero values. Define the desired output at $`(k,i)` as $`A_{i0}B_{0k}+A_{i1}B_{1k}`.

*Lemma 13.1.* The coefficient array $`M` on Boolean indices evaluates to this desired output on all dense inputs. Moreover any two arrays on the same three spaces that agree on every dense input pair have identical coefficients.

*Proof.* For each output label, the three equality tests keep precisely two contributions in the double sum. The two possible internal labels give the two displayed products. For the second assertion fill a dense vector with zeros except for a one at a requested label. A linear form evaluated on this input gives its coefficient at that label. Using two such dense inputs extracts the requested tensor entry. Since the output label was arbitrary, equality on the tests implies equality everywhere.

*Lean.* denseProduct, denseUnit, denseProbe, denseEnough.
-/

theorem denseProduct (A B : Square) :
    applyArr (mm Bool Bool Bool) (dense A) (dense B) =
    product2 A B := by
  funext ⟨k,i⟩
  cases k <;> cases i <;>
    simp [applyArr, mm, eqBit, dense, lin, product2] <;>
    grind

theorem denseUnit (u : Cell) (f : Square) :
    lin (dense (eqBit u)) f = f u := by
  obtain ⟨i,j⟩ := u
  cases i <;> cases j <;>
    simp [dense, eqBit, lin] <;> grind

theorem denseProbe (T : Arr Cell Cell Cell) (i j k : Cell) :
    applyArr T (dense (eqBit i)) (dense (eqBit j)) k =
    T i j k := by
  simp only [applyArr, denseUnit]

theorem denseEnough (T S : Arr Cell Cell Cell)
    (h : ∀ A B, applyArr T (dense A) (dense B) =
      applyArr S (dense A) (dense B)) : T = S := by
  funext i j k
  rw [← denseProbe T i j k, ← denseProbe S i j k,
    h (eqBit i) (eqBit j)]

/-!
## A routing table inside the gates

Write the first matrix entries as $`a,b,c,d` and the second as $`e,f,g,h`, both in row order. Use the following seven products in the order shown.

$$`\begin{aligned} p_1&=(a+d)(e+h),\\ p_2&=(c+d)e,\\ p_3&=a(f-h),\\ p_4&=d(g-e),\\ p_5&=(a+b)h,\\ p_6&=(c-a)(e+f),\\ p_7&=(b-d)(g+h). \end{aligned}`

The last vector in each gate below gives its four output coefficients. Its second position is the lower-left matrix entry and its third position is the upper-right entry. These two positions are easy to interchange if the output is treated as another input.
-/

def seven : Prog Cell Cell Cell :=
  [⟨quad 1 0 0 1, quad 1 0 0 1, quad 1 0 0 1⟩,
   ⟨quad 0 0 1 1, quad 1 0 0 0, quad 0 1 0 (-1)⟩,
   ⟨quad 1 0 0 0, quad 0 1 0 (-1), quad 0 0 1 1⟩,
   ⟨quad 0 0 0 1, quad (-1) 0 1 0, quad 1 1 0 0⟩,
   ⟨quad 1 1 0 0, quad 0 0 0 1, quad (-1) 0 1 0⟩,
   ⟨quad (-1) 0 1 0, quad 1 1 0 0, quad 0 0 0 1⟩,
   ⟨quad 0 1 0 (-1), quad 0 0 1 1, quad 1 0 0 0⟩]

/-!
*Theorem 13.2.* The seven gates compute the two by two matrix product. In particular $`R(M)\le7` for Boolean indices.

*Proof.* The top-left entry collects $`p_1+p_4-p_5+p_7`. Expanding yields

$$`\begin{aligned} &ae+ah+de+dh+dg-de\\ &\quad-ah-bh+bg+bh-dg-dh\\ &=ae+bg. \end{aligned}`

The bottom-left entry uses $`p_2+p_4=ce+dg` because the terms in $`de` cancel. The top-right entry uses $`p_3+p_5=af+bh` because the terms in $`ah` cancel. Finally $`p_1-p_2+p_3+p_6` retains $`dh+cf`. In that expression the $`ae,de,ce,af,ah` terms all occur with opposite signs. This proves the claimed identity on arbitrary dense inputs. The execution theorem of Chapter 9 and Lemma 13.1 convert it to equality of coefficient tensors. Counting the listed gates finishes the bound.

*Lean.* sevenRun, sevenCoeff, sevenCost.
-/

theorem sevenRun (A B : Square) :
    run seven (dense A) (dense B) = product2 A B := by
  funext ⟨k,i⟩
  cases k <;> cases i <;>
    simp only [run, seven, dense, lin, quad, product2] <;>
    grind

theorem sevenCoeff : coeff seven = mm Bool Bool Bool := by
  apply denseEnough
  intro A B
  rw [denseProduct, ← sevenRun]
  funext k
  exact (execution _ _ _ _).symm

theorem sevenCost : AtMost (mm Bool Bool Bool) 7 :=
  ⟨seven, by decide, sevenCoeff⟩

/-!
*Figure 13. Where each product goes.*

Columns are numbered by the products in Theorem 13.2. Each row lists the signs for one output. A blank cell means zero. Read the entry names when converting to the order used in the gate vectors.

## Exercises

*Exercise 13.1.* A proposed simplification drops a gate from an otherwise unchanged program. Give a certificate of failure using a single triple of indices. Then exhibit such a certificate for deleting the first gate of the seven-product scheme.

*Hint.* Write the surrounding program as a prefix and a suffix. Compare the same coefficient before and after the proposed edit.

*Solution 13.1.* The two coefficients differ by $`a_i b_j c_k` for the removed gate. This follows by applying the append identity from Chapter 11 to the common prefix. A nonzero value at one triple prevents equality of the two tensors. In the first gate of the displayed scheme all three factors at the all-zero label are one. The shortened list gives coefficient zero there while $`M` requires one. This rules out the particular deletion. It says nothing about programs that also change the remaining gates.

*Lean.* dropWitness, dropFirst.
-/

theorem dropWitness (p q : Prog I J K) (g : Gate I J K)
    (i : I) (j : J) (k : K)
    (h : g.left i * g.right j * g.out k ≠ 0) :
    coeff (p ++ g::q) ≠ coeff (p ++ q) := by
  intro he
  rw [appendCoeff, appendCoeff] at he
  have hh := congrFun (congrFun (congrFun he i) j) k
  simp only [total, coeff] at hh
  grind

theorem dropFirst :
    coeff seven.tail (false,false) (false,false)
      (false,false) = 0 ∧
    mm Bool Bool Bool (false,false) (false,false)
      (false,false) = 1 := by
  simp [seven, coeff, quad, mm, eqBit] <;> grind

/-!
*Exercise 13.2.* Transposing both matrices and reversing their order should reverse the arrows of the triangle. Formulate this as a budget transfer from $`M(I,J,K)` to $`M(K,J,I)`. Record the change of slots as well as the change of labels.

*Hint.* Exchanging the two inputs swaps gate forms. Reversing an individual arrow swaps the coordinates inside a pair.

*Solution 13.2.* Given an arbitrary program swap the first two gate fields and keep the third fixed. Commutativity of scalar multiplication gives the transposed coefficient array in those two slots with no change of length. Then read each pair backwards using Exercise 10.1. The three equality tests of the old array are precisely the tests of the new triangle in reverse order, with their arguments interchanged. Equality is symmetric and the three indicator factors commute. This proves the requested budget transfer for arbitrary rectangular labels.

*Lean.* exchangeCoeff, exchangeCost, eqFlip, transposeCost.
-/

def exchange (g : Gate I J K) : Gate J I K :=
  ⟨g.right,g.left,g.out⟩

theorem exchangeCoeff (p : Prog I J K)
    (i : I) (j : J) (k : K) :
    coeff (p.map exchange) j i k = coeff p i j k := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons, coeff, ih, coeff]
    unfold exchange
    grind

theorem exchangeCost {T : Arr I J K} {r : Nat}
    (h : AtMost T r) : AtMost (fun j i k => T i j k) r := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨p.map exchange, ?_, ?_⟩
  · rwa [List.length_map]
  · funext j i k
    exact exchangeCoeff p i j k

theorem eqFlip [DecidableEq I] (x y : I) :
    eqBit x y = eqBit y x := by
  unfold eqBit
  grind

theorem transposeCost [DecidableEq I] [DecidableEq J]
    [DecidableEq K] {r : Nat} (h : AtMost (mm I J K) r) :
    AtMost (mm K J I) r := by
  have hc := readCost Prod.swap Prod.swap Prod.swap
    (exchangeCost h)
  have he : readAt Prod.swap Prod.swap Prod.swap
      (fun y x z => mm I J K x y z) = mm K J I := by
    funext ⟨k,j⟩ ⟨l,i⟩ ⟨p,q⟩
    change eqBit l j * eqBit k q * eqBit p i =
      eqBit j l * eqBit i p * eqBit q k
    rw [eqFlip l j, eqFlip k q, eqFlip p i]
    grind
  rwa [he] at hc

/-!
*Exercise 13.3.* An implementation agrees with the formula on the identity matrix squared but reports its answers in the wrong order. Design a test separating the two off-diagonal output labels. Can any comparison confined to the two diagonal positions detect the same output swap?

*Hint.* Give the first matrix one nonzero entry in its upper-right position. Use the identity on the right. Inspect the actual outputs with the reversed labels.

*Solution 13.3.* For the first matrix use entries $`(0,1,0,0)` and for the second $`(1,0,0,1)`. The seven gates give one at the output label $`(1,0)` and zero at $`(0,1)` by the dense formula. Reversing those labels exchanges the two different values. By contrast every diagonal label $`(i,i)` is fixed by reversal for every input pair. Thus a diagonal-only test cannot detect the swap. This example is a test of the interface in addition to an arithmetic check.

*Lean.* orderingTest, diagonalBlind.
-/

theorem orderingTest :
    let A := dense (quad 0 1 0 0)
    let B := dense (quad 1 0 0 1)
    run seven A B (true,false) = 1 ∧
    run seven A B (false,true) = 0 := by
  dsimp only
  rw [sevenRun]
  simp only [product2, quad]
  grind

theorem diagonalBlind (A B : Square) (i : Bool) :
    run seven (dense A) (dense B) (Prod.swap (i,i)) =
    run seven (dense A) (dense B) (i,i) := rfl

/-!
# 14. Tensor products and repeated programs

Consider two bilinear computations with the same pattern of three slots but possibly unrelated coordinate sets. In a direct sum the new inputs were separate arrays. Here a new input has one coordinate for every pair of old coordinates. We allow an arbitrary value at each pair. In particular we will never require this input itself to be an outer product.

For $`T` on $`I,J,K` and $`S` on $`P,Q,R`, define $`T\boxtimes S` on $`I\times P,J\times Q,K\times R` by

$$`(T\boxtimes S)_{(i,p)(j,q)(k,r)} =T_{ijk}S_{pqr}.`

This operation is often called the Kronecker product of the arrays. Our pairing convention groups like slots immediately. A calculation with six slots and a subsequent regrouping would need to specify which pairs are combined. The convention here is chosen to preserve the two-input interpretation.

## A rectangular list of gates

For two gates form a paired gate by multiplying their left coefficient functions on pairs of indices, and do the same for right and output functions. For two lists $`P,Q`, visit each gate of $`P` in turn and append all its pairings against $`Q` in the order of $`Q`. Denote the resulting list by $`P*Q`. The definition does not test whether some of these gates vanish or combine.
-/

def kron (T : Arr I J K) (S : Arr P Q R) :
    Arr (I × P) (J × Q) (K × R) :=
  fun i j k => T i.1 j.1 k.1 * S i.2 j.2 k.2

def partner (g : Gate I J K) (h : Gate P Q R) :
    Gate (I × P) (J × Q) (K × R) :=
  ⟨fun i => g.left i.1 * h.left i.2,
   fun j => g.right j.1 * h.right j.2,
   fun k => g.out k.1 * h.out k.2⟩

def gridProg (p : Prog I J K) (q : Prog P Q R) :
    Prog (I × P) (J × Q) (K × R) :=
  p.flatMap (fun g => q.map (partner g))

/-!
*Lemma 14.1.* Fix one gate $`g=(a,b,c)` and a second list $`Q`. The row of pairings for $`g` has coefficient

$$`a_i b_j c_k [Q]_{pqr}`

at the indicated triple of paired indices.

*Proof.* For an empty second list both sides are zero. If $`h` is its head, the first new gate multiplies the three factors of $`g` with the corresponding factors of $`h`. Commutativity allows us to group these six scalars as the coefficient of $`g` times that of $`h`. The induction hypothesis factors the same coefficient of $`g` from the rest of the row. Distribution gives the assertion.

*Lean.* partnerRow.
-/

theorem partnerRow (g : Gate I J K) (q : Prog P Q R)
    (i : I × P) (j : J × Q) (k : K × R) :
    coeff (q.map (partner g)) i j k =
    g.left i.1*g.right j.1*g.out k.1 *
      coeff q i.2 j.2 k.2 := by
  induction q with
  | nil => simp only [List.map_nil, coeff]; grind
  | cons h q ih =>
    rw [List.map_cons, coeff, ih, coeff]
    unfold partner
    grind

/-!
*Theorem 14.2.* The paired list satisfies

$$`[P*Q]=[P]\boxtimes[Q],\qquad |P*Q|=|P|\,|Q|.`

Consequently budgets $`r,s` for the factors yield budget $`rs` for the product.

*Proof.* Induct over the first list. The first row contributes the coefficient from Lemma 14.1. By the append formula its contribution adds to the rectangular list for the tail. Induction expresses the latter as the product of the tail coefficient and the second coefficient. Factoring out that second coefficient gives exactly the desired entry. The empty first list gives zero even when the second list is nonempty.

Each row has length $`|Q|` because it is a list map. The same induction on rows gives the length identity. Apply monotonicity of multiplication of natural numbers to the two budgets. The result is an array equality. Theorem 9.2 therefore gives correctness for all sparse lists of paired input coordinates, without a separability hypothesis on either input.

*Lean.* gridCoeff, gridLength, kronCost, gridExecution.
-/

theorem gridCoeff (p : Prog I J K) (q : Prog P Q R) :
    coeff (gridProg p q) = kron (coeff p) (coeff q) := by
  unfold gridProg
  induction p with
  | nil =>
    funext i j k
    simp only [List.flatMap_nil, kron, coeff]
    grind
  | cons g p ih =>
    rw [List.flatMap_cons, appendCoeff, ih]
    funext i j k
    unfold total kron
    rw [partnerRow, coeff]
    grind

theorem gridLength (p : Prog I J K) (q : Prog P Q R) :
    (gridProg p q).length = p.length*q.length := by
  unfold gridProg
  induction p with
  | nil => simp
  | cons g p ih =>
    rw [List.flatMap_cons, List.length_append,
      List.length_map, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem kronCost {T : Arr I J K} {S : Arr P Q R}
    {r s : Nat} (ht : AtMost T r) (hs : AtMost S s) :
    AtMost (kron T S) (r*s) := by
  obtain ⟨p,hp,rfl⟩ := ht
  obtain ⟨q,hq,rfl⟩ := hs
  refine ⟨gridProg p q, ?_, gridCoeff p q⟩
  rw [gridLength]
  exact Nat.mul_le_mul hp hq

theorem gridExecution (p : Prog I J K) (q : Prog P Q R)
    (x : Input (I × P)) (y : Input (J × Q)) (k : K × R) :
    run (gridProg p q) x y k =
    applyArr (kron (coeff p) (coeff q)) x y k := by
  rw [execution, gridCoeff]

/-!
## Powers with an explicit unit

For the zeroth power take one index in each slot and coefficient one. A word of length zero is the unit value. A word of length $`n+1` is a letter followed by a word of length $`n`. The tensor power $`T^{\boxtimes(n+1)}` is defined as $`T\boxtimes T^{\boxtimes n}` in precisely that association. Nothing here silently identifies products with different parenthesizations.
-/

def Word (I : Type) : Nat → Type
  | 0 => Unit
  | n+1 => I × Word I n

def tensorPow (T : Arr I J K) :
    (n : Nat) → Arr (Word I n) (Word J n) (Word K n)
  | 0 => fun _ _ _ => 1
  | n+1 => kron T (tensorPow T n)

/-!
*Corollary 14.3.* A certificate of budget $`r` gives a certificate of budget $`r^n` for every tensor power. In particular the two-coefficient polynomial multiplication tensor has a power certificate of budget $`3^n`.

*Proof.* One gate with all three factors constant one realizes the unit array at cost one. This initializes the recursion even for $`r=0`. At each successor use the original certificate in the first factor of Theorem 14.2 and the previous power certificate in the second, giving $`r r^n=r^{n+1}`. Apply the result to Theorem 12.1.

*Lean.* unitCost, powerCost, polynomialPowers.
-/

theorem unitCost :
    AtMost (fun (_ _ _ : Unit) => (1 : Rat)) 1 := by
  let g : Gate Unit Unit Unit :=
    ⟨fun _ => 1, fun _ => 1, fun _ => 1⟩
  refine ⟨[g], by decide, ?_⟩
  funext i j k
  simp only [coeff, g]
  grind

theorem powerCost {T : Arr I J K} {r : Nat}
    (h : AtMost T r) (n : Nat) :
    AtMost (tensorPow T n) (r^n) := by
  induction n with
  | zero => exact unitCost
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (r^n) r]
    exact kronCost h ih

theorem polynomialPowers (n : Nat) :
    AtMost (tensorPow poly n) (3^n) :=
  powerCost polyCost n

/-!
## Exercises

*Exercise 14.1.* Suppose $`S` has a specified nonzero entry $`S_{pqr}`. Show how to recover a certificate for $`T` from one for $`T\boxtimes S` without increasing the budget. Account explicitly for the normalization. Why should the nonzero-entry condition be visible in the statement?

*Hint.* Hold the second coordinates constant in the reading theorem. Inspect the scalar multiplying every surviving entry.

*Solution 14.1.* Read the product along $`i\mapsto(i,p)` and the analogous functions in the other slots. The resulting entries are $`T_{ijk}S_{pqr}`. Commutativity puts them in the scaled form of Exercise 10.3. The inverse scale $`1/S_{pqr}` recovers the old entries, preserving the budget. If $`S` is identically zero, the product always has zero cost regardless of $`T`. A recovery theorem without a nonzero hypothesis would then fail for any $`T` with a nonzero coefficient.

*Lean.* recoverFactor, zeroPartner.
-/

theorem recoverFactor {T : Arr I J K} {S : Arr P Q R}
    {n : Nat} (p : P) (q : Q) (r : R)
    (hs : S p q r ≠ 0) (h : AtMost (kron T S) n) :
    AtMost T n := by
  have he : readAt (fun i => (i,p)) (fun j => (j,q))
      (fun k => (k,r)) (kron T S) = times (S p q r) T := by
    funext i j k
    exact Rat.mul_comm _ _
  apply (undoScale _ (1/S p q r)
    (Rat.div_mul_cancel hs)).mp
  rw [← he]
  exact readCost _ _ _ h

theorem zeroPartner (T : Arr I J K) (S : Arr P Q R)
    (hs : ∀ p q r, S p q r = 0) :
    AtMost (kron T S) 0 := by
  apply (zeroCost _).mpr
  intro i j k
  unfold kron
  rw [hs]
  grind

/-!
*Exercise 14.2.* Exchange the two factors of a product in all three slots. Show that the entire set of feasible budgets is invariant. Pay attention to the difference between exchanging the factors and exchanging the two inputs of the underlying bilinear map.

*Hint.* Read each coordinate pair in the opposite order without moving any coordinate between slots.

*Solution 14.2.* The three pair reversals turn the product coefficient into the same two scalar factors in reverse multiplication order. This equals the coefficient of $`S\boxtimes T` by commutativity. Hence a reading transfers the budget from $`T\boxtimes S` to $`S\boxtimes T`. Applying the transfer with the arguments reversed proves the converse. In particular no exchange between the left and right input functions of an individual program is involved. The first new slot still uses only the two old first slots.

*Lean.* kronFlip, factorSymmetry.
-/

theorem kronFlip {T : Arr I J K} {S : Arr P Q R}
    {n : Nat} (h : AtMost (kron T S) n) :
    AtMost (kron S T) n := by
  have he : kron S T =
      readAt Prod.swap Prod.swap Prod.swap (kron T S) := by
    funext i j k
    exact Rat.mul_comm _ _
  rw [he]
  exact readCost _ _ _ h

theorem factorSymmetry (T : Arr I J K) (S : Arr P Q R)
    (n : Nat) :
    AtMost (kron T S) n ↔ AtMost (kron S T) n :=
  ⟨kronFlip, kronFlip⟩

/-!
# 15. From rectangular products to squares

A short formula for a small product is valuable if it can be reused at larger dimensions. The tensor product from Chapter 14 produces pairs of matrix entries. The matrix multiplication problem at the new scale expects entries whose row and column labels are themselves pairs. We must move from one description to the other without introducing or losing any equality constraints.

There is a second problem of shape. Repeated use of a rectangular algorithm can favor some dimensions over others. We will balance three copies by rotating their roles before taking products. This gives a finite certificate with equal index sets in all three positions, suitable for further iteration. We stay with exact budgets and finite powers throughout. Extracting asymptotic exponents and counting all arithmetic operations would require additional arguments. See \[B-Bil\] for the broader use of tensor powers in studying matrix multiplication.

## Regrouping the indices

Let $`A,B,C` be the three axis types of the first multiplication, and $`D,E,F` those of the second. The combined row type should be $`A\times D`, the shared type $`B\times E` and the column type $`C\times F`. On the first slot, the new label $`((a,d),(b,e))` reads the old product at $`((a,b),(d,e))`. Use the corresponding rule on each of the other two slots.
-/

def weave (x : (I × P) × (J × Q)) :
    (I × J) × (P × Q) :=
  ((x.1.1,x.2.1),(x.1.2,x.2.2))

section MatrixAxes

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
variable [DecidableEq P] [DecidableEq Q] [DecidableEq R]

/-!
*Theorem 15.1.* If $`M(A,B,C)` and $`M(D,E,F)` admit budgets $`r,s`, then

$$`R(M(A\times D,B\times E,C\times F))\le rs.`

*Proof.* The equality indicator for two pairs is the product of the equality indicators for their components. If either comparison fails both descriptions are zero, and if both succeed both give one. Apply this factorization to all three edges of the new triangle. Collect the first components of the three tests and then the second components. These are exactly the two old matrix coefficients under the displayed reading. Thus the new array is a reading of the product of the old arrays. Apply Theorem 14.2 and Exercise 10.1.

*Lean.* pairBit, regroup, matrixProduct.
-/

theorem pairBit (x y : I × P) :
    eqBit x y = eqBit x.1 y.1 * eqBit x.2 y.2 := by
  unfold eqBit
  split <;> split <;> split <;> grind

theorem regroup :
    mm (I × P) (J × Q) (K × R) =
    readAt weave weave weave
      (kron (mm I J K) (mm P Q R)) := by
  funext i j k
  unfold mm readAt kron weave
  rw [pairBit, pairBit, pairBit]
  grind

theorem matrixProduct {r s : Nat}
    (ht : AtMost (mm I J K) r)
    (hs : AtMost (mm P Q R) s) :
    AtMost (mm (I × P) (J × Q) (K × R)) (r*s) := by
  rw [regroup]
  exact readCost _ _ _ (kronCost ht hs)

/-!
## Multiplication indexed by binary words

Use words over the Boolean alphabet from Chapter 14. Let $`B_n` denote the indexing type of words of length $`n`. At each step we prepend one letter in every axis. The equality test for two words is implemented recursively on these pairs, terminating in the singleton type.

*Corollary 15.2.* Any budget $`r` for Boolean matrix multiplication gives budget $`r^n` for multiplication indexed by $`B_n` on all three axes. In particular $`7^n` suffices.

*Proof.* At length zero all three equality tests compare the unique value with itself, so the matrix tensor is the unit tensor. For a successor the axis is a Boolean value paired with the previous axis. Combine the original budget with the inductive certificate by Theorem 15.1. The resulting budget $`r\cdot r^n` is $`r^{n+1}`. Insert the specific certificate from Theorem 13.2 to obtain the last claim. This step uses the multiplication tensor with the regrouped indices and allows arbitrary inputs on them.

*Lean.* singletonMM, booleanPower, binaryMatrix.
-/

abbrev Binary (n : Nat) := Word Bool n

instance wordEquality : (n : Nat) → DecidableEq (Binary n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n+1 =>
    letI := wordEquality n
    inferInstanceAs (DecidableEq (Bool × Binary n))

theorem singletonMM : AtMost (mm Unit Unit Unit) 1 := by
  have he : mm Unit Unit Unit =
      (fun (_ _ _ : Unit × Unit) => (1 : Rat)) := by
    funext i j k
    simp [mm, eqBit] <;> grind
  rw [he]
  exact readCost (fun _ => ()) (fun _ => ())
    (fun _ => ()) unitCost

theorem booleanPower {r : Nat}
    (h : AtMost (mm Bool Bool Bool) r) (n : Nat) :
    AtMost (mm (Binary n) (Binary n) (Binary n)) (r^n) := by
  induction n with
  | zero => exact singletonMM
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (r^n) r]
    exact matrixProduct h ih

theorem binaryMatrix (n : Nat) :
    AtMost (mm (Binary n) (Binary n) (Binary n)) (7^n) :=
  booleanPower sevenCost n

/-!
## Rotating the triangle

*Proposition 15.3.* Any budget for $`M(I,J,K)` also works for $`M(J,K,I)`.

*Proof.* Cycle every gate from $`(a,b,c)` to $`(b,c,a)`. At a triple of indices in the rotated order, its coefficient is the same product of three scalars in cyclic order. Induction proves this for the entire list. The product of the three triangle tests also stays unchanged under the same cyclic shift. The length of the list is preserved. Operationally this allows an old output factor to become an input form.

*Lean.* cycleValue, cycleCost.
-/

def cycleGate (g : Gate I J K) : Gate J K I :=
  ⟨g.right,g.out,g.left⟩

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem cycleValue (p : Prog I J K)
    (i : I) (j : J) (k : K) :
    coeff (p.map cycleGate) j k i = coeff p i j k := by
  induction p with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons, coeff, ih, coeff]
    unfold cycleGate
    grind

theorem cycleCost {r : Nat} (h : AtMost (mm I J K) r) :
    AtMost (mm J K I) r := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p.map cycleGate, ?_, ?_⟩
  · rwa [List.length_map]
  · funext j k i
    rw [cycleValue, he]
    unfold mm
    grind

/-!
We will also need a reading principle for matrix axes. Reading an arbitrary tensor at repeated indices is always allowed by Exercise 10.1. To identify a read matrix tensor with a new matrix tensor, however, we want the original equality tests to agree exactly with the new ones.

*Lemma 15.4.* Injective maps $`P\to I`, $`Q\to J` and $`R\to K` transfer every budget from $`M(I,J,K)` to $`M(P,Q,R)`.

*Proof.* Apply each map consistently at the two ends carrying its axis label. Equality of new labels implies equality of their images, and injectivity gives the converse. Thus all three equality tests are unchanged. Apply the reading theorem.

*Lean.* injectedBit, axesCost.
-/

theorem injectedBit (f : P → I)
    (hf : ∀ a b, f a = f b → a = b) (u v : P) :
    eqBit (f u) (f v) = eqBit u v := by
  unfold eqBit
  grind

theorem axesCost (f : P → I) (g : Q → J) (l : R → K)
    (hf : ∀ a b, f a = f b → a = b)
    (hg : ∀ a b, g a = g b → a = b)
    (hl : ∀ a b, l a = l b → a = b)
    {r : Nat} (h : AtMost (mm I J K) r) :
    AtMost (mm P Q R) r := by
  have he : mm P Q R =
      readAt (Prod.map f g) (Prod.map g l) (Prod.map l f)
        (mm I J K) := by
    funext ⟨u,v⟩ ⟨w,x⟩ ⟨y,z⟩
    simp only [readAt, mm, Prod.map, injectedBit f hf,
      injectedBit g hg, injectedBit l hl]
  rw [he]
  exact readCost _ _ _ h

/-!
*Theorem 15.5.* Given budget $`r` for $`M(I,J,K)` and $`D=I\times(J\times K)`, the square tensor $`M(D,D,D)` has budget $`r^3`.

*Proof.* Use the original orientation and its two cyclic rotations. The product of the last two algorithms, preceded by the original one, gives axes

$$`I\times(J\times K),\quad J\times(K\times I),\quad K\times(I\times J).`

They have the required common label type after rotating the components in the second and third axes. Each rotation has an inverse by two more rotations. Lemma 15.4 applies, preserving the product budget $`r(rr)=r^3`.

*Lean.* rotateBack, squareFromRectangle.
-/

def turn (x : I × (J × K)) : J × (K × I) :=
  (x.2.1,x.2.2,x.1)

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem rotateBack (x : I × (J × K)) :
    turn (turn (turn x)) = x := rfl

theorem squareFromRectangle {r : Nat}
    (h : AtMost (mm I J K) r) :
    let D := I × (J × K)
    AtMost (mm D D D) (r^3) := by
  have hc := cycleCost h
  have hp := matrixProduct h
    (matrixProduct hc (cycleCost hc))
  have he : r^3 = r*(r*r) := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  rw [he]
  exact axesCost id turn (fun x => turn (turn x))
    (fun _ _ h => h)
    (fun _ _ h => congrArg (fun x => turn (turn x)) h)
    (fun _ _ h => congrArg turn h) hp

/-!
*Figure 15. Three cyclic orientations.*

For each new axis take one component from each orientation. The resulting component lists are cyclic permutations. The reindexing in Theorem 15.5 makes their formats agree.

## Exercises

*Exercise 15.1.* Justify the numerical interpretation of the binary indexing type. Produce a list of all its words with no repetitions and prove the list has length $`2^n`.

*Hint.* Use a false prefix for the first copy of the shorter list and a true prefix for the second.

*Solution 15.1.* At length zero the list consists of the empty word. Each copy at the next step has the old length and retains distinctness because its words have distinct tails. The two copies are disjoint since their heads differ. Every nonempty word occurs in the copy determined by its head, using induction for its tail. The length doubles at each step, giving $`2^n`.

*Lean.* binaryCount, binaryComplete, binaryDistinct.
-/

def enumerate : (n : Nat) → List (Binary n)
  | 0 => [()]
  | n+1 =>
    (enumerate n).map (Prod.mk false) ++
    (enumerate n).map (Prod.mk true)

theorem binaryCount (n : Nat) :
    (enumerate n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((enumerate n).map (Prod.mk false) ++
      (enumerate n).map (Prod.mk true)).length = _
    rw [List.length_append, List.length_map,
      List.length_map, ih, Nat.pow_succ]
    omega

theorem binaryComplete (n : Nat) :
    ∀ x : Binary n, x ∈ enumerate n := by
  induction n with
  | zero => change ∀ x : Unit, x ∈ [()]; simp
  | succ n ih =>
    intro ⟨i,x⟩
    change (i,x) ∈ (enumerate n).map (Prod.mk false) ++
      (enumerate n).map (Prod.mk true)
    cases i <;> simp [ih]

theorem binaryDistinct (n : Nat) :
    (enumerate n).Nodup := by
  induction n with
  | zero => change [()].Nodup; simp
  | succ n ih =>
    change ((enumerate n).map (Prod.mk false) ++
      (enumerate n).map (Prod.mk true)).Nodup
    rw [List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simpa [List.Nodup, List.pairwise_map] using ih
    · simp

/-!
*Exercise 15.2.* A rectangular problem has explicit injections from each axis into $`B_n`. Give a certificate for it without assigning values to unused rows or columns in the output. In particular, is a compatible ordering of the three embeddings necessary?

*Hint.* Use only equality of labels along each axis.

*Solution 15.2.* Apply Lemma 15.4 to Corollary 15.2. The resulting budget is $`7^n`. The reading selects outputs only at requested coordinates. Since the three injections enter three different equality tests, no relation between their orders is part of the proof. The maps need only be consistent at the two occurrences of each individual axis.

*Lean.* paddedRectangle.
-/

theorem paddedRectangle (n : Nat)
    (f : I → Binary n) (g : J → Binary n)
    (l : K → Binary n)
    (hf : ∀ a b, f a = f b → a = b)
    (hg : ∀ a b, g a = g b → a = b)
    (hl : ∀ a b, l a = l b → a = b) :
    AtMost (mm I J K) (7^n) :=
  axesCost f g l hf hg hl (binaryMatrix n)

end MatrixAxes

/-!
# 16. A group algebra as a host for matrix multiplication

A different strategy for obtaining a matrix algorithm starts with an operation whose multiplication table is already understood. The challenge is to use that table without admitting unwanted terms into the requested outputs. We will build a small example in which the host tensor is a convolution. The example can be audited completely, including the absence of spurious products.

The group approach of Cohn and Umans \[B-CU\] uses three subsets satisfying the triple product property. In their formulation right quotients from the three sets must obey a condition at the identity. Here we work at the level of the actual labels assigned to matrix entries and test the resulting identity equation directly. We do not require an abstract theory of representations of groups, a decomposition over the complex field or a conversion between different coefficient fields. The decomposition used below is rational and explicit.

## A condition on edge labels

Let $`G` carry an operation written as multiplication, with a distinguished element $`e`. Define $`H(x,y,z)` as the indicator of $`(xy)z=e`. We will insist on the indicated association even when no group laws have been specified. In a group one uses this convention to read the coefficient selected by the third argument through an inverse. Our concrete group will have every element equal to its own inverse. We verify its laws below.

Assign labels $`a(i,j)`, $`b(l,k)` and $`c(r,t)` to the three kinds of matrix entries. Say the labeling is exact when

$$`\begin{aligned} &(a(i,j)b(l,k))c(r,t)=e\\ &\qquad\Longleftrightarrow j=l,\quad k=r,\quad t=i. \end{aligned}`

One implication requires every intended triangle to contribute. The other prohibits unmatched triples from contributing. Testing the formula only on the intended products would leave half of the condition unchecked.
-/

def host [DecidableEq U] (op : U → U → U) (e : U) :
    Arr U U U :=
  fun x y z => eqBit (op (op x y) z) e

def exactLabels (op : U → U → U) (e : U)
    (a : I × J → U) (b : J × K → U) (c : K × I → U) :=
  ∀ i j l k r t,
    op (op (a (i,j)) (b (l,k))) (c (r,t)) = e ↔
    j = l ∧ k = r ∧ t = i

/-!
*Theorem 16.1.* Exact labels identify the matrix multiplication tensor with the reading of $`H` along $`a,b,c`. Every certificate for the host gives a matrix multiplication certificate at the same budget.

*Proof.* On an arbitrary triple of matrix labels the read coefficient is one when the displayed equation holds and zero otherwise. By exactness it is one precisely when the three endpoint equalities hold. This is the product of the equality indicators in $`M(I,J,K)`. The identification is pointwise, so Exercise 10.1 transfers the budget. Notice that neither associativity nor the existence of inverses is required for this implication.

*Lean.* labelReading, hostCost.
-/

theorem labelReading [DecidableEq U] [DecidableEq I]
    [DecidableEq J] [DecidableEq K]
    {op : U → U → U} {e : U}
    {a : I × J → U} {b : J × K → U} {c : K × I → U}
    (h : exactLabels op e a b c) :
    mm I J K = readAt a b c (host op e) := by
  funext ⟨i,j⟩ ⟨l,k⟩ ⟨r,t⟩
  have he := h i j l k r t
  simp only [mm, readAt, host, eqBit]
  grind

theorem hostCost [DecidableEq U] [DecidableEq I]
    [DecidableEq J] [DecidableEq K]
    {op : U → U → U} {e : U} {n : Nat}
    {a : I × J → U} {b : J × K → U} {c : K × I → U}
    (h : exactLabels op e a b c)
    (hp : AtMost (host op e) n) : AtMost (mm I J K) n := by
  rw [labelReading h]
  exact readCost _ _ _ hp

/-!
## Constructing a host from parity

The carrier of the small example is the set of triples of Boolean values. Write $`0` for false and $`1` for true. The operation in each component is addition modulo two. We write $`\oplus` for this scalar operation in this chapter. Define the product operation on any pair of carriers componentwise. The identity candidate on triples is $`(0,0,0)`.
-/

def component (f : U → U → U) (g : V → V → V)
    (x y : U × V) : U × V :=
  (f x.1 y.1, g x.2 y.2)

def laws (op : U → U → U) (e : U) :=
  (∀ x, op e x = x) ∧ (∀ x, op x e = x) ∧
  (∀ x, op x x = e) ∧
  (∀ x y z, op (op x y) z = op x (op y z))

abbrev Trio := Bool × (Bool × Bool)

def parity : Trio → Trio → Trio :=
  component Bool.xor (component Bool.xor Bool.xor)

def origin : Trio := (false,false,false)

/-!
*Lemma 16.2.* Parity on triples is associative with the indicated two-sided identity. Each element is its own inverse. For this operation the coefficient test $`H(x,y,z)=1` is equivalent to $`xy=z`.

*Proof.* In one coordinate, test the two possible letters for the identity and inverse equations and all eight triples for associativity. Pairing two operations with these properties preserves each equation because equality of pairs is componentwise. Apply this twice. For the last assertion, if $`(xy)z=e`, multiply on the right by $`z` and use associativity, $`zz=e` and the two identity laws. The result is $`xy=z`. Conversely substitute $`z` for $`xy` and use the inverse equation. The rational indicator is one exactly on this equality.

*Lean.* bitLaws, pairLaws, parityLaws, ordinaryTable.
-/

theorem bitLaws : laws Bool.xor false := by
  unfold laws
  decide

theorem pairLaws {f : U → U → U} {g : V → V → V}
    {e : U} {a : V} (hf : laws f e) (hg : laws g a) :
    laws (component f g) (e,a) := by
  obtain ⟨hf1,hf2,hf3,hf4⟩ := hf
  obtain ⟨hg1,hg2,hg3,hg4⟩ := hg
  refine ⟨?_,?_,?_,?_⟩
  · intro x; simp [component, hf1, hg1]
  · intro x; simp [component, hf2, hg2]
  · intro x; simp [component, hf3, hg3]
  · intro x y z; simp only [component, hf4, hg4]

theorem parityLaws : laws parity origin :=
  pairLaws bitLaws (pairLaws bitLaws bitLaws)

theorem ordinaryTable [DecidableEq U]
    {f : U → U → U} {e : U} (h : laws f e) (x y z : U) :
    host f e x y z = 1 ↔ f x y = z := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  unfold host eqBit
  constructor
  · intro hh
    have hs : f (f x y) z = e := by split at hh <;> grind
    have he := congrArg (fun u => f u z) hs
    change f (f (f x y) z) z = f e z at he
    rwa [h4 (f x y), h3, h2, h1] at he
  · intro he
    rw [he, h3]
    simp

/-!
## Paying for the table

*Proposition 16.3.* The parity host on triples admits a program of budget eight.

*Proof.* For one bit the host is exactly the table $`A_{1,0}` of Chapter 12. Matching inputs give the zero tag and different inputs give the one tag. Check both output coefficients. Thus Theorem 12.3 gives a two-gate program. For two component operations the condition of returning to the distinguished pair is the conjunction of the two component tests. By the paired equality indicator of Chapter 15 its rational coefficient is their product. The host tensor for a pair is therefore the Kronecker product. Apply Theorem 14.2 twice, paying $`2(2\cdot2)=8`.

*Lean.* bitTable, pairedTable, trioCost.
-/

theorem bitTable : host Bool.xor false = algebra 1 0 := by
  funext x y z
  cases x <;> cases y <;> cases z <;>
    simp [host, eqBit, algebra, bits] <;> grind

theorem pairedTable [DecidableEq U] [DecidableEq V]
    (f : U → U → U) (g : V → V → V) (e : U) (a : V) :
    host (component f g) (e,a) = kron (host f e) (host g a)
    := by
  funext x y z
  exact pairBit _ _

theorem trioCost : AtMost (host parity origin) 8 := by
  unfold parity origin
  rw [pairedTable, pairedTable, bitTable]
  exact kronCost splitCost (kronCost splitCost splitCost)

/-!
*Theorem 16.4.* For the Boolean matrix problem the following labels are exact,

$$`\begin{aligned} a(i,j)&=(i,j,0),\\ b(l,k)&=(0,l,k),\\ c(r,t)&=(t,0,r). \end{aligned}`

Consequently the parity construction gives a matrix multiplication program with at most eight products.

*Proof.* The three components of the combined label are $`i\oplus t`, $`j\oplus l` and $`k\oplus r`. They vanish simultaneously exactly when the required endpoints match. This checks all patterns, including those with more than one mismatch. Apply Theorem 16.1 to Proposition 16.3.

*Lean.* parityLabels, viaParity.
-/

def edgeA (x : Cell) : Trio := (x.1,x.2,false)
def edgeB (x : Cell) : Trio := (false,x.1,x.2)
def edgeC (x : Cell) : Trio := (x.2,false,x.1)

theorem parityLabels :
    exactLabels parity origin edgeA edgeB edgeC := by
  unfold exactLabels
  decide

theorem viaParity : AtMost (mm Bool Bool Bool) 8 :=
  hostCost parityLabels trioCost

/-!
The seven-gate scheme is a better upper certificate here. The point of the parity example is to isolate two research tasks. One concerns the placement of labels so that only matched products survive. The other concerns the price of the host multiplication. Either part of the construction can be revisited without assuming that the other one improves. We have given no lower bound for the cost of this host and no conclusion about the asymptotic value of a general group construction.

*Figure 16. Labels in the parity host.*

Read each row as an equation modulo two. The three rows test the three index matches for multiplication. The output label uses the reversed convention of this chapter.

## Exercises

*Exercise 16.1.* Suppose a third-axis index $`k` is available. Show that the first labeling of an exact triple cannot send two different matrix entries to the same host element. Do not assume group laws.

*Hint.* Complete one proposed edge to a valid triangle and use the same completion for the other edge.

*Solution 16.1.* Suppose $`a(i,j)=a(p,q)`. Exactness applied to $`a(i,j),b(j,k),c(k,i)` gives a product equal to $`e`. Replace the first factor by $`a(p,q)` and apply the reverse implication of exactness. Its endpoints must match the retained edges, so $`q=j` and $`i=p`. This proves equality of the two entries. The availability of $`k` supplies the completion and is part of the hypothesis.

*Lean.* noCollision.
-/

theorem noCollision {op : U → U → U} {e : U}
    {a : I × J → U} {b : J × K → U} {c : K × I → U}
    (h : exactLabels op e a b c) (k : K) (x y : I × J)
    (he : a x = a y) : x = y := by
  obtain ⟨i,j⟩ := x
  obtain ⟨p,q⟩ := y
  have hh := (h i j j k k i).mpr ⟨rfl,rfl,rfl⟩
  rw [he] at hh
  have hm := (h p q j k k i).mp hh
  grind

/-!
*Exercise 16.2.* In the parity example erase the shared-coordinate bit from the first and second edges. Show that all intended triangles still give the origin. Exhibit an unwanted contribution and conclude that the modified labeling fails the exactness test.

*Hint.* Keep the row and column labels fixed but change just one of the two shared indices.

*Solution 16.2.* The new labels are $`(i,0,0)` and $`(0,0,k)`, with the third unchanged. On a valid triangle the bits in positions one and three still cancel and the second position is always zero. But the same calculation holds when one shared index is zero and the other one. Taking all remaining indices zero gives a specific false positive. The reverse implication in the equality test fails. This is why testing only matching products may certify a wrong embedding.

*Lean.* intendedOnly, unwantedLabel.
-/

def shortA (x : Cell) : Trio := (x.1,false,false)
def shortB (x : Cell) : Trio := (false,false,x.2)

theorem intendedOnly (i j k : Bool) :
    parity (parity (shortA (i,j)) (shortB (j,k)))
      (edgeC (k,i)) = origin := by
  cases i <;> cases k <;> rfl

theorem unwantedLabel :
    ¬ exactLabels parity origin shortA shortB edgeC := by
  intro h
  have hh := (h false false true false false false).mp rfl
  cases hh.1

/-!
*Exercise 16.3.* Compare the two routes to a certificate when the three matrix axes consist of all binary words of length $`n`. One route starts with the parity host and the other starts with the seven gates. Which budget is smaller? In your comparison distinguish the size of an exhibited budget from the least possible number of scalar products.

*Hint.* Carry out the comparison on exactly the same matrix tensor, using the regrouping theorem at each scale. Examine length zero separately before applying strict monotonicity of natural powers.

*Solution 16.3.* The parity argument gives the Boolean certificate of Theorem 16.4. Applying the general statement of Corollary 15.2 to it gives budget $`8^n` on the word axes. Applying that corollary to the seven gates gives budget $`7^n` on the very same axes. At $`n=0` both numbers equal one. At every positive length the second number is strictly smaller, since raising positive integers to a fixed positive power preserves strict order. Both inequalities concern available certificates. Neither number has been proved to be the minimum. A lower bound on programs would have to apply also to lists that never use the chosen host, and to lists that have no recursive structure at all.

*Lean.* parityPower, compareRoutes.
-/

theorem parityPower (n : Nat) :
    AtMost (mm (Binary n) (Binary n) (Binary n)) (8^n) :=
  booleanPower viaParity n

theorem compareRoutes (n : Nat) :
    (n = 0 → 7^n = (8 : Nat)^n) ∧
    (n ≠ 0 → 7^n < (8 : Nat)^n) := by
  constructor
  · intro h; rw [h]
  · exact Nat.pow_lt_pow_left (by decide)

end A28.Bilinear

/-!
# 17. Charging for a single separated variable
-/

namespace A28.Slice

/-!
A three-dimensional table of measurements comes with three possible choices of what to hold apart. Fix a subject, for instance, and consider the matrix of responses across stimuli and times. A model might use a common response matrix and give each subject a different multiplier. A second effect could depend on stimulus through just one scalar and allow completely unrestricted interaction between subject and time. It is natural to charge one unit for each such effect.

This is the accounting convention of slice rank. We study its algebra before turning to a discrete application where the tables encode relations. The definition follows the three-variable case of the framework discussed by Gowers \[C-Gowers\]. We retain the direction of each piece as part of a proposed decomposition. In particular, we know which variable was isolated, even when the same function admits several descriptions.

## Oriented pieces

Use a label type $`V` and a rational table $`T` on $`V^3`. A piece consists of a direction, a function $`a` of one variable and a function $`b` of two. The three evaluations, in cyclic order, are

$$`\begin{aligned} X(a,b)(i,j,k)&=a(i)b(j,k),\\ Y(a,b)(i,j,k)&=a(j)b(k,i),\\ Z(a,b)(i,j,k)&=a(k)b(i,j). \end{aligned}`

The order in the second line is intentional. When an axis is renamed we want to know which argument of a possibly asymmetric matrix receives the old first coordinate. No symmetry of $`b` is assumed.

Write $`[P]` for the pointwise sum of a finite list $`P` of pieces. Say that $`T` fits budget $`r` when there exists such a list of length at most $`r` whose sum equals $`T` everywhere. Say that the rank is exactly $`r` when the budget fits and every fitting budget is at least $`r`. This formulation makes sense without assuming a finite ambient label type or proving in advance that a finite budget exists. For finite tables we will construct a general budget in Chapter 21.

A cost belongs to a certificate. In particular we allow a zero contribution in a list and charge it one unit like any other entry. The rank question quantifies over all choices of certificate.
-/

abbrev Vec (V : Type) := V → Rat
abbrev Mat (V : Type) := V → Vec V
abbrev Table (V : Type) := V → Mat V

inductive Piece (V : Type) where
  | x (a : Vec V) (b : Mat V)
  | y (a : Vec V) (b : Mat V)
  | z (a : Vec V) (b : Mat V)

variable {V U : Type}

def value : Piece V → Table V
  | .x a b => fun i j k => a i * b j k
  | .y a b => fun i j k => a j * b k i
  | .z a b => fun i j k => a k * b i j

def pack : List (Piece V) → Table V
  | [] => fun _ _ _ => 0
  | s :: p => fun i j k => value s i j k + pack p i j k

def Fits (T : Table V) (r : Nat) : Prop :=
  ∃ p, p.length ≤ r ∧ pack p = T

def Exact (T : Table V) (r : Nat) : Prop :=
  Fits T r ∧ ∀ d, Fits T d → r ≤ d

def plus (S T : Table V) : Table V :=
  fun i j k => S i j k + T i j k

def times (c : Rat) (T : Table V) : Table V :=
  fun i j k => c * T i j k

variable {S T : Table V} {r d : Nat}

/-!
An implementation can supply a witness even if it has no procedure for comparing it with every possible shorter list. We separate those two mathematical tasks throughout this part. The witness lives in a data type with three constructors and can be evaluated on any supplied indices. The budget assertion lives in the language of propositions. Its quantifier asks only whether some list works. To prove a lower bound, we will open an arbitrary such witness and reason about its structure.

## From lists to bounds

Two operations will reappear frequently. One is the addition of independently designed tables, as in the example of subject and stimulus effects. The other is scaling, which lets us adjust the units of a contribution. We first establish rules giving sufficient budgets for the outputs. Exactness of those budgets is a separate problem, even when both input costs are known exactly.

*Proposition 17.1.* A fitting budget can be increased. A zero budget fits precisely the identically zero table. A single piece fits budget one, and its rank is exactly one if its value is nonzero at some triple.

*Proof.* Retain a witnessing list when increasing a budget. For a zero budget the only possible list is empty. Its sum is identically zero, which also supplies the converse. A singleton list evaluates to the piece plus zero. For the last assertion any smaller natural budget would have to be zero, contradicting the specified evaluation.

*Lean.* weaken, zeroFits, oneFits, oneExact.
-/

theorem weaken (h : Fits T r) (e : r ≤ d) :
    Fits T d := by
  obtain ⟨p,hp,a⟩ := h
  exact ⟨p, Nat.le_trans hp e, a⟩

theorem zeroFits :
    Fits T 0 ↔ T = (fun _ _ _ => 0) := by
  constructor
  · rintro ⟨p,h,e⟩
    cases p with
    | nil => exact e.symm
    | cons s q => simp at h
  · intro e
    exact ⟨[],Nat.le_refl 0,e.symm⟩

theorem oneFits (s : Piece V) : Fits (value s) 1 := by
  refine ⟨[s],Nat.le_refl 1,?_⟩
  funext i j k
  exact Rat.add_zero _

theorem oneExact (s : Piece V) (i j k : V)
    (e : value s i j k ≠ 0) : Exact (value s) 1 := by
  refine ⟨oneFits s,?_⟩
  intro d h
  cases d with
  | zero =>
    rw [zeroFits.mp h] at e
    exact False.elim (e rfl)
  | succ d => omega

/-!
*Theorem 17.2.* If $`S` fits $`r` and $`T` fits $`d`, then $`S+T` fits $`r+d`. For every rational $`c`, the table $`cT` fits $`d`.

*Proof.* Concatenate the lists. Induction on the first list evaluates the concatenation as the sum of the two tables. The empty case adds zero and each step reassociates the leading summand. List lengths add. For scaling, multiply each isolated factor by $`c`. In each direction the resulting entry is the old one multiplied by $`c` by associativity. Distributing over a list by induction gives the scaled sum. The number of entries is unchanged.

*Lean.* packAppend, addFits, scaleValue, scalePack, scaleFits.
-/

theorem packAppend (p q : List (Piece V)) :
    pack (p ++ q) = plus (pack p) (pack q) := by
  funext i j k
  induction p with
  | nil => exact (Rat.zero_add _).symm
  | cons a p ih =>
    simp only [List.cons_append, pack, plus] at *
    rw [ih, Rat.add_assoc]

theorem addFits (h : Fits S r) (g : Fits T d) :
    Fits (plus S T) (r + d) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := g
  refine ⟨p ++ q, ?_, packAppend p q⟩
  rw [List.length_append]
  omega

def scale (c : Rat) : Piece V → Piece V
  | .x a b => .x (fun i => c * a i) b
  | .y a b => .y (fun i => c * a i) b
  | .z a b => .z (fun i => c * a i) b

theorem scaleValue (c : Rat) (s : Piece V) :
    value (scale c s) = times c (value s) := by
  funext i j k
  cases s <;> exact Rat.mul_assoc _ _ _

theorem scalePack (c : Rat) (p : List (Piece V)) :
    pack (p.map (scale c)) = times c (pack p) := by
  funext i j k
  induction p with
  | nil => exact (Rat.mul_zero _).symm
  | cons s p ih =>
    simp only [List.map_cons, pack, scaleValue, times] at *
    rw [ih, Rat.mul_add]

theorem scaleFits (h : Fits T d) (c : Rat) :
    Fits (times c T) d := by
  obtain ⟨p,hp,rfl⟩ := h
  refine ⟨p.map (scale c), ?_, scalePack c p⟩
  rw [List.length_map]
  exact hp

/-!
*Figure 17. Choosing a separated direction.*

A colored line follows the factor that depends on only one index. The remaining two indices jointly address a matrix. A decomposition may use all three orientations.

## Exercises

*Exercise 17.1.* A colleague supplies a sum of fully separated products $`a(i)b(j)c(k)`. Give a slice certificate with at most one entry per supplied product. Account for an empty input.

*Hint.* Choose the isolated variable uniformly across the list.

*Solution 17.1.* Group the two factors $`b(j)c(k)` into the matrix belonging to a first-direction piece. The empty sum uses an empty list. For a longer sum, the new first product fits one and the remaining products fit their count by induction. Add the budgets and use commutativity of natural addition. The construction uses no assumption on the matrices that could appear in other certificates.

*Lean.* productBudget.
-/

abbrev Triple (V : Type) := Vec V × Vec V × Vec V

def products : List (Triple V) → Table V
  | [] => fun _ _ _ => 0
  | (a,b,c) :: q => fun i j k =>
      a i * (b j * c k) + products q i j k

theorem productBudget (p : List (Triple V)) :
    Fits (products p) p.length := by
  induction p with
  | nil => exact zeroFits.mpr rfl
  | cons t p ih =>
    obtain ⟨a,b,c⟩ := t
    let s := Piece.x a (fun j k => b j * c k)
    rw [List.length_cons, Nat.add_comm]
    exact addFits (oneFits s) ih

/-!
*Exercise 17.2.* Two first-direction effects share exactly the same isolated factor. Replace them by one piece, then give a condition on the matrices under which even that expense is unnecessary.

*Hint.* Add the matrices before multiplying.

*Solution 17.2.* Use the original isolated vector and the pointwise sum of the matrices. Left distributivity verifies the new value at all triples. If the sum of the matrices vanishes everywhere, every entry of this piece is zero. The empty list then suffices. This condition is sufficient regardless of possible zeros of the shared factor.

*Lean.* combineFirst, deletePair.
-/

theorem combineFirst (a : Vec V) (b c : Mat V) :
    plus (value (.x a b)) (value (.x a c)) =
    value (.x a (fun j k => b j k + c j k)) := by
  funext i j k
  exact (Rat.mul_add _ _ _).symm

theorem deletePair (a : Vec V) (b c : Mat V)
    (h : ∀ j k, b j k + c j k = 0) :
    Fits (plus (value (.x a b)) (value (.x a c))) 0 := by
  rw [combineFirst, zeroFits]
  funext i j k
  simp only [value, h, Rat.mul_zero]

/-!
*Exercise 17.3.* Suppose a table has exact rank $`r`. Show that multiplying it by any nonzero rational preserves the exact rank. State where nonvanishing enters.

*Hint.* Recover the input from any certificate for the output.

*Solution 17.3.* Scaling gives the forward bound. Scale a certificate for the output by the reciprocal without increasing its length. The resulting multiplier on the input is the product of the rational with its reciprocal. Nonvanishing makes this product one. Thus every budget for the output is also a budget for the input and must be at least $`r`.

*Lean.* scaleExact.
-/

theorem scaleExact (h : Exact T r) (c : Rat)
    (e : c ≠ 0) : Exact (times c T) r := by
  refine ⟨scaleFits h.1 c,?_⟩
  intro d hd
  have a : times c⁻¹ (times c T) = T := by
    funext i j k
    unfold times
    rw [← Rat.mul_assoc, Rat.mul_comm c⁻¹,
        Rat.mul_inv_cancel c e, Rat.one_mul]
  apply h.2
  exact a ▸ scaleFits hd c⁻¹

/-!
# 18. Restricting a table and rotating its axes

A three-part relation often comes with many more labels than are needed for a particular argument. Suppose we have found an interesting pattern on a few selected labels in each part. What is the direction of the resulting inequality for slice rank? It is easy to confuse selecting a subtensor with extending an expression for that subtensor to the original table.

We will separate two operations. In the first, each axis keeps its role but receives a new indexing. In the second, the roles themselves change cyclically. Both operations are defined on the entries of the table first. The proof obligation is to translate each operation into a transformation of arbitrary witnesses. This order of work avoids a subtle restriction on the class of lower bounds one can obtain. A decomposition chosen by the observer might use only one direction, while a better decomposition on the same table might use all three.

## Three indexing maps

For functions $`f,g,h` from $`U` to $`V`, define the pulled back table

$$`T[f,g,h](i,j,k)=T(f(i),g(j),h(k)).`

Subtable selection corresponds to maps listing the desired labels. We also allow multiple occurrences of a label, or an axis entirely collapsed to one label. The domain $`U` is common to the three maps to facilitate later tests of whether the three input indices coincide. Images of the three maps need not coincide.

*Theorem 18.1.* Every fitting budget for $`T` also fits $`T[f,g,h]`. If two tables are related by such an indexing in each direction, then they have the same fitting budgets.

*Proof.* In direction $`X`, replace $`a` by $`a` composed with $`f` and evaluate $`b` on $`g(j),h(k)`. In direction $`Y`, compose with $`g` and evaluate the matrix on $`h(k),f(i)`. In direction $`Z`, compose with $`h` and evaluate on $`f(i),g(j)`. These replacements give the indexed entry of every piece. Induct on the list to pass from a single entry to its sum. The empty sum stays zero and the head and tail give the desired two summands. Mapping preserves length. Apply the resulting budget implication in both directions when both indexings exist.

*Lean.* pullValue, pullPack, pullFits, mutualFits.
-/

def pull (T : Table V) (f g h : U → V) : Table U :=
  fun i j k => T (f i) (g j) (h k)

def reindex (f g h : U → V) : Piece V → Piece U
  | .x a b => .x (a ∘ f) (fun j k => b (g j) (h k))
  | .y a b => .y (a ∘ g) (fun k i => b (h k) (f i))
  | .z a b => .z (a ∘ h) (fun i j => b (f i) (g j))

theorem pullValue (f g h : U → V) (s : Piece V) :
    value (reindex f g h s) = pull (value s) f g h := by
  cases s <;> rfl

theorem pullPack (f g h : U → V) (p : List (Piece V)) :
    pack (p.map (reindex f g h)) = pull (pack p) f g h := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    funext i j k
    rw [List.map_cons, pack, pullValue, ih]
    rfl

theorem pullFits (a : Fits T r) (f g h : U → V) :
    Fits (pull T f g h) r := by
  obtain ⟨p,hp,rfl⟩ := a
  refine ⟨p.map (reindex f g h),?_,pullPack f g h p⟩
  rw [List.length_map]
  exact hp

theorem mutualFits (D : Table U) (f g h : U → V)
    (u v w : V → U) (a : pull T f g h = D)
    (b : pull D u v w = T) : Fits T r ↔ Fits D r := by
  constructor
  · intro e
    exact a ▸ pullFits e f g h
  · intro e
    exact b ▸ pullFits e u v w

/-!
Consider a proposed strategy for proving that a relation table cannot have a short expression. One may look for a pattern on which the restricted table has a known lower bound, then use Theorem 18.1 to transport that obstruction back to the full table. The effort belongs in the choice of the three lists of labels and in the proof about the smaller table. There is no need to guess which directions occur in an optimal decomposition on the larger domain.

An important distinction in designing such a test is between absence of a relation and an entry we have chosen to ignore. Indexing keeps every mixed triple of the three lists. Treating unwanted combinations as zero would change the operation under discussion. We will enforce explicit checks on those combinations in the matching argument of Chapter 20.

## Moving the isolated coordinate

Define rotation by $`\rho T(i,j,k)=T(k,i,j)`. Read this formula as a rule for where to send the arguments supplied by the caller. The isolated first argument of the old table receives the third argument of the new one. That convention will matter when we try to eliminate a piece in a specified direction.

*Theorem 18.2.* Rotation leaves the fitting budgets unchanged. The associated operation on pieces sends $`X` to $`Z`, $`Y` to $`X` and $`Z` to $`Y`, leaving both factors as functions unchanged.

*Proof.* Substitute $`k,i,j` for the old arguments in each of the three evaluation formulas. Their remaining two arguments occur in the order required by the new direction. Applying the replacement across a list commutes with taking the sum, by induction from the empty sum. This gives the forward budget implication. Three successive rotations evaluate a table at its original arguments, so two further forward implications applied to the rotated table give the reverse implication.

*Lean.* turnValue, turnPack, turnFits, turnIff.
-/

def turn (T : Table V) : Table V :=
  fun i j k => T k i j

def spin : Piece V → Piece V
  | .x a b => .z a b
  | .y a b => .x a b
  | .z a b => .y a b

theorem turnValue (s : Piece V) :
    value (spin s) = turn (value s) := by
  cases s <;> rfl

theorem turnPack (p : List (Piece V)) :
    pack (p.map spin) = turn (pack p) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    funext i j k
    rw [List.map_cons, pack, turnValue, ih]
    rfl

theorem turnFits (e : Fits T r) : Fits (turn T) r := by
  obtain ⟨p,hp,rfl⟩ := e
  refine ⟨p.map spin,?_,turnPack p⟩
  rw [List.length_map]
  exact hp

theorem turnIff : Fits (turn T) r ↔ Fits T r :=
  ⟨fun e => turnFits (turnFits e),turnFits⟩

/-!
*Figure 18. Rotation acts on the piece types.*

The arrow leaving a label gives the orientation of that piece after rotation. The factors themselves stay in place in the representation of the piece.

## Exercises

*Exercise 18.1.* The label selection is done in two stages. Write a single choice of maps that has the same effect. Then compare the results of first rotating and first indexing. Which maps must change places?

*Hint.* Work with a single entry. Record the destination of each supplied argument in the original table.

*Solution 18.1.* If the second choices are $`u,v,w`, use $`f\circ u,g\circ v,h\circ w`. Each argument goes through its second choice and then its original choice. Rotating the indexed table sends the arguments to $`f(k),g(i),h(j)` in the old table. To obtain the same triple by indexing the rotated table, the new maps in order must be $`g,h,f` as a uniform substitution rule. This bookkeeping statement does not require uniqueness of index maps for special tables.

*Lean.* pullTwice, turnPull.
-/

theorem pullTwice {W : Type} (T : Table V)
    (f g h : U → V) (u v w : W → U) :
    pull (pull T f g h) u v w =
    pull T (f ∘ u) (g ∘ v) (h ∘ w) := by
  rfl

theorem turnPull (T : Table V) (f g h : U → V) :
    turn (pull T f g h) = pull (turn T) g h f := by
  rfl

/-!
*Exercise 18.2.* Suppose each indexing map has a right inverse. Prove preservation of exact rank even if some labels occur many times in the indexed table.

*Hint.* Make a second selection picking one occurrence of each original label on each axis.

*Solution 18.2.* Let $`u,v,w` pick occurrences, so $`f(u(i))=i` and similarly on the other axes. By the composition rule the second pullback agrees with the original table at every entry. Thus every budget for the new table works for the old one. A certificate at the original exact rank pulls forward, and the reverse implication excludes every smaller budget for the new table.

*Lean.* sectionExact.
-/

theorem sectionExact (e : Exact T r) (f g h : U → V)
    (u v w : V → U) (a : ∀ i, f (u i) = i)
    (b : ∀ i, g (v i) = i) (c : ∀ i, h (w i) = i) :
    Exact (pull T f g h) r := by
  have t : pull (pull T f g h) u v w = T := by
    funext i j k
    simp only [pull, a, b, c]
  refine ⟨pullFits e.1 f g h,?_⟩
  intro d hd
  apply e.2
  exact t ▸ pullFits hd u v w

/-!
*Exercise 18.3.* Give a strict decrease caused by a nonempty selection. Can this happen when the three selected maps are identical and injective?

*Hint.* Use a two-label table with a single active first coordinate. Select the other label.

*Solution 18.3.* Use Boolean labels. Isolate the first variable with factor one on true and zero on false, and take the constant one matrix. The entry at three true labels is one, giving exact rank one by Proposition 17.1. Map the sole element of a singleton type to false on every axis. The map is injective because any two inputs coincide. The pulled back table vanishes, so a zero budget suffices.

*Lean.* singlePick, strictSelection.
-/

def pick : Unit → Bool := fun _ => false

def beacon : Table Bool :=
  value (.x (fun b => if b then 1 else 0)
    (fun _ _ => 1))

theorem singlePick (a b : Unit) (_ : pick a = pick b) :
    a = b := by
  cases a
  cases b
  rfl

theorem strictSelection :
    Exact beacon 1 ∧
    Fits (pull beacon pick pick pick) 0 := by
  constructor
  · unfold beacon
    apply oneExact _ true true true
    simp only [value, ite_true, Rat.one_mul]
    grind
  · rw [zeroFits]
    funext i j k
    simp [pull, beacon, pick, value]

/-!
# 19. Eliminating one slice at a pivot

We want a lower bound on the number of pieces representing a diagonal table. A tempting argument is to count its nonzero entries and declare that a piece can account for at most one. That argument would need control of the entries away from the diagonal in every summand. Our definition places conditions on the sum and permits arbitrary cancellations.

The proof here follows another route. Take a specified piece out of a decomposition by subtracting suitable multiples of a plane of the full table. We need two guarantees. The remaining pieces must still admit their individual descriptions at no extra expense. Also, the transformed table should retain a large diagonal pattern. These requirements concern different objects, the individual summands and the full sum. Keeping them separate is the main device in this proof.

## A common subtraction rule

For a pivot label $`p` and coefficient function $`d`, put

$$`(ET)(i,j,k)=T(i,j,k)-d(i)T(p,j,k).`

Use exactly the same $`p` and $`d` on every summand. Think of the table as a family of matrices indexed by $`i`. We are subtracting multiples of the pivot matrix, even at the pivot index itself. The operation need not be reversible.

*Lemma 19.1.* The operator $`E` replaces each piece by a single piece of the same direction. Mapping these replacements over any list gives a decomposition of the transformed sum.

*Proof.* In direction $`X` replace $`a(i)` by $`a(i)-d(i)a(p)` and leave the matrix unchanged. In direction $`Y` change the matrix to $`b(k,i)-d(i)b(k,p)`. In direction $`Z` use $`b(i,j)-d(i)b(p,j)`. Distribute in each formula to recover the transformed entry. The zero sum transforms to itself. For a nonempty list the subtraction distributes over the contributions from the head and the tail, so induction gives the assertion.

*Lean.* sweepValue, sweepPack.
-/

def sweep (p : V) (d : Vec V) (T : Table V) : Table V :=
  fun i j k => T i j k - d i * T p j k

def adjust (p : V) (d : Vec V) : Piece V → Piece V
  | .x a b => .x (fun i => a i - d i * a p) b
  | .y a b => .y a (fun k i => b k i - d i * b k p)
  | .z a b => .z a (fun i j => b i j - d i * b p j)

theorem sweepValue (p : V) (d : Vec V) (s : Piece V) :
    value (adjust p d s) = sweep p d (value s) := by
  funext i j k
  cases s <;> simp only [adjust, value, sweep] <;> grind

theorem sweepPack (p : V) (d : Vec V)
    (q : List (Piece V)) :
    pack (q.map (adjust p d)) = sweep p d (pack q) := by
  induction q with
  | nil =>
    funext i j k
    simp only [List.map_nil, pack, sweep]
    grind
  | cons s q ih =>
    funext i j k
    rw [List.map_cons, pack, sweepValue, ih]
    simp only [pack, sweep]
    grind

/-!
*Proposition 19.2.* If the leading piece is $`X(a,b)` with $`a(p)\ne 0`, use $`d(i)=a(i)/a(p)`. The transformed sum is represented by the adjusted tail alone.

*Proof.* In the transformed first piece the isolated factor becomes

$$`a(i)-(a(i)/a(p))a(p)=0.`

This uses the nonzero pivot and no property of $`b`. Multiplication by the matrix therefore gives zero everywhere. Lemma 19.1 expresses the full transformed sum as this zero piece plus the adjusted tail. Removing that entry finishes the proof.

*Lean.* discard.
-/

def ratio (a : Vec V) (p : V) : Vec V :=
  fun i => a i / a p

theorem discard (a : Vec V) (b : Mat V)
    (q : List (Piece V)) (p : V) (h : a p ≠ 0) :
    sweep p (ratio a p) (pack (.x a b :: q)) =
    pack (q.map (adjust p (ratio a p))) := by
  rw [← sweepPack]
  funext i j k
  rw [List.map_cons, pack]
  simp only [adjust, value, ratio, Rat.div_mul_cancel h]
  grind

/-!
The direction restriction in this proposition is deliberate. A pivot is chosen using the factor belonging to the first variable. The other summands only need to survive as pieces, and for them the factor being modified may be a matrix. If the first summand isolates a different axis, rotation is available from Chapter 18.

## A local diagonal

For a finite list $`D` of labels write $`\mathcal D(T,D)` when

$$`T(i,j,k)\ne 0 \quad\Longleftrightarrow\quad i=j=k`

for every triple from $`D`. We impose no restrictions on values outside this cube. The definition itself permits repeated labels. When we count labels we will separately require that each occurs only once. It is useful to state the preservation result with an arbitrary smaller list rather than committing now to a particular operation for deleting a label.

*Lemma 19.3.* Suppose $`\mathcal D(T,D)`, the pivot $`p` belongs to $`D`, and $`B` is a list from $`D` omitting $`p`. For every coefficient function the transformed table agrees with $`T` on $`B^3`. Consequently $`\mathcal D(ET,B)`.

*Proof.* For $`j,k` in $`B`, the triple $`(p,j,k)` lies in the original test region and $`p\ne j`. The diagonal condition forces the pivot entry to vanish. Its multiple contributes nothing to the transformed value at any $`(i,j,k)` in the smaller cube. Replace the new value by the old one and use the original diagonal test there.

*Lean.* pivotVanish, sweepAgree, keepDiagonal.
-/

def Diag (T : Table V) (D : List V) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D,
    T i j k ≠ 0 ↔ i = j ∧ j = k

variable {D B : List V} {p : V}

theorem pivotVanish (h : Diag T D) (hp : p ∈ D)
    (sub : B ⊆ D) (out : p ∉ B) (j k : V)
    (hj : j ∈ B) (hk : k ∈ B) : T p j k = 0 := by
  apply Classical.byContradiction
  intro e
  have a := (h p hp j (sub hj) k (sub hk)).mp e
  exact out (a.1.symm ▸ hj)

theorem sweepAgree (h : Diag T D) (hp : p ∈ D)
    (sub : B ⊆ D) (out : p ∉ B) (d : Vec V)
    (i j k : V) (hj : j ∈ B) (hk : k ∈ B) :
    sweep p d T i j k = T i j k := by
  rw [sweep, pivotVanish h hp sub out j k hj hk]
  grind

theorem keepDiagonal (h : Diag T D) (hp : p ∈ D)
    (sub : B ⊆ D) (out : p ∉ B) (d : Vec V) :
    Diag (sweep p d T) B := by
  intro i hi j hj k hk
  rw [sweepAgree h hp sub out d i j k hj hk]
  exact h i (sub hi) j (sub hj) k (sub hk)

/-!
*Figure 19. What a pivot changes.*

The pivot row supplies the correction to each retained row. The coefficients depend on the first vector of the piece being eliminated. The red row is excluded from the next diagonal test.

## Exercises

*Exercise 19.1.* Suppose the leading first-direction piece has no usable pivot in $`D`. Prove that deleting this piece preserves the diagonal condition on the entire original list, even if the factor has nonzero values outside $`D`.

*Hint.* Test each entry only where the diagonal hypothesis is available.

*Solution 19.1.* On a test triple the first variable belongs to $`D`, so the leading isolated factor vanishes. Its contribution is zero at this triple regardless of the matrix. The full sum there equals its tail. Replacing the full value by the tail in the biconditional proves the claim. There is no assertion about the new representation outside the cube.

*Lean.* omitInactive.
-/

theorem omitInactive (a : Vec V) (b : Mat V)
    (q : List (Piece V)) (h : Diag (pack (.x a b :: q)) D)
    (e : ∀ i ∈ D, a i = 0) : Diag (pack q) D := by
  intro i hi j hj k hk
  have t := h i hi j hj k hk
  simp only [pack, value, e i hi, Rat.zero_mul,
    Rat.zero_add] at t
  exact t

/-!
*Exercise 19.2.* Apply the normalized pivot operation twice to an arbitrary table. Compare the outcomes of one and two applications. Explain why a diagonal test retaining the pivot can fail.

*Hint.* Inspect the entire pivot plane just after the first transformation.

*Solution 19.2.* Since $`a(p)` is nonzero, its quotient by itself is one. The first operation subtracts every pivot entry from itself. The second operation subtracts multiples of this now zero plane and therefore leaves the output unchanged. Any list retaining $`p` would require a nonzero entry at $`(p,p,p)`, so the diagonal condition on such a list fails for the output.

*Lean.* zeroPlane, sweepTwice, lostPivot.
-/

theorem zeroPlane (T : Table V) (a : Vec V)
    (h : a p ≠ 0) (j k : V) :
    sweep p (ratio a p) T p j k = 0 := by
  unfold sweep ratio
  have e : a p / a p = 1 := by
    have w := Rat.div_mul_cancel (a := a p) h
    grind
  rw [e]
  grind

theorem sweepTwice (T : Table V) (a : Vec V)
    (h : a p ≠ 0) :
    sweep p (ratio a p) (sweep p (ratio a p) T) =
    sweep p (ratio a p) T := by
  funext i j k
  rw [sweep, zeroPlane T a h]
  grind

theorem lostPivot (T : Table V) (a : Vec V)
    (h : a p ≠ 0) (hp : p ∈ D) :
    ¬ Diag (sweep p (ratio a p) T) D := by
  intro e
  have x := (e p hp p hp p hp).mpr ⟨rfl,rfl⟩
  exact x (zeroPlane T a h p p)

/-!
*Exercise 19.3.* Change the coefficient at the pivot to zero, leaving the other coefficients arbitrary. Show that the resulting operation has an inverse of the same form and preserves all fitting budgets. Why might such a modification be undesirable when trying to discard a piece?

*Hint.* Recover the matrix needed for a reverse subtraction from the transformed table itself.

*Solution 19.3.* The pivot plane now remains unchanged, since at that index we subtract zero times the pivot matrix. Apply the operation again with the negative of the coefficient vector. At every index the second subtraction adds back exactly the multiple removed in the first. Reversing the order has the same effect because the negative coefficient also vanishes at the pivot. Mapping each operation over a certificate preserves its length by Lemma 19.1, so the fitting budgets agree in both directions.

For a first-direction piece whose pivot plane contains a nonzero entry, this modified rule leaves that particular entry nonzero. In particular the operation no longer clears such a piece on the whole domain. The example explains the role of losing the pivot plane in the normalized construction.

*Lean.* unchangedPivot, undoSweep, sweepFits, reversibleSweep.
-/

theorem unchangedPivot (T : Table V) (d : Vec V)
    (h : d p = 0) (j k : V) :
    sweep p d T p j k = T p j k := by
  rw [sweep, h]
  grind

theorem undoSweep (T : Table V) (d : Vec V)
    (h : d p = 0) :
    sweep p (fun i => -d i) (sweep p d T) = T ∧
    sweep p d (sweep p (fun i => -d i) T) = T := by
  constructor <;> funext i j k <;>
    simp only [sweep, h] <;> grind

theorem sweepFits (e : Fits T r) (p : V) (d : Vec V) :
    Fits (sweep p d T) r := by
  obtain ⟨q,hq,rfl⟩ := e
  refine ⟨q.map (adjust p d), ?_, sweepPack p d q⟩
  rw [List.length_map]
  exact hq

theorem reversibleSweep (d : Vec V) (h : d p = 0) :
    Fits (sweep p d T) r ↔ Fits T r := by
  refine ⟨?_, fun e => sweepFits e p d⟩
  intro e
  have b := sweepFits e p (fun i => -d i)
  rw [(undoSweep T d h).1] at b
  exact b

/-!
# 20. A diagonal obstruction and induced matchings

Tao's diagonal lemma \[C-Tao\] is a reason that slice decompositions are effective in combinatorics. The lower bound we need is local. A table may be dense, irregular or even defined on infinitely many labels outside a finite test region. The certificate must reproduce the entries on that region, including all the zeros.

We now finish the pivot argument. The statement used in the induction should allow the ambient table to change. In particular, after a rotation and a plane subtraction, the induction hypothesis has to apply to the resulting table even when it is unrelated to the original one outside the surviving cube. This is why the proof will induct on a numerical budget and quantify over the table and test region at every stage.

## Spending one unit

*Lemma 20.1.* Let a nonempty list of pieces with tail length $`d` represent a table diagonal on a list $`D` without repetitions. There exist a list $`B` without repetitions and a table diagonal on $`B` which fits $`d`, with

$$`|D|\leq |B|+1.`

*Proof.* Rotation preserves the diagonal condition. Indeed evaluate the original condition on $`k,i,j` and rewrite $`k=i=j` as $`i=j=k`. Rotate the list zero, one or two times to put its first piece in direction $`X`, preserving the tail length by Theorem 18.2.

Write the new leading factor as $`a`. If $`a` vanishes throughout $`D`, discard its piece by Exercise 19.1 and keep $`D` unchanged. Otherwise pick a pivot $`p` in $`D` with $`a(p)\ne 0`. Delete it once to get $`B`. Since $`D` has no repetitions, $`B` has none, contains no $`p` and loses one label. Use Proposition 19.2 to discard the head after the normalized subtraction. The adjusted tail has the original tail length. Lemma 19.3 gives the required diagonal condition on $`B`.

*Lean.* rotateDiagonal, spinDiagonal, reduceFirst, reduceOne.
-/

theorem rotateDiagonal (e : Diag T D) :
    Diag (turn T) D := by
  intro i hi j hj k hk
  rw [turn, e k hk i hi j hj]
  grind

theorem spinDiagonal {q : List (Piece V)}
    (e : Diag (pack q) D) : Diag (pack (q.map spin)) D := by
  rw [turnPack]
  exact rotateDiagonal e

def Smaller (D : List V) (d : Nat) : Prop :=
  ∃ (B : List V) (T : Table V),
    B.Nodup ∧ D.length ≤ B.length + 1 ∧
    Diag T B ∧ Fits T d

theorem reduceFirst (a : Vec V) (b : Mat V)
    (q : List (Piece V)) (hd : D.Nodup)
    (e : Diag (pack (.x a b :: q)) D) :
    Smaller D q.length := by
  classical
  by_cases h : ∃ i ∈ D, a i ≠ 0
  · obtain ⟨x,hx,hp⟩ := h
    let R := sweep x (ratio a x) (pack (.x a b :: q))
    refine ⟨D.erase x,R,hd.erase x,?_,?_,?_⟩
    · rw [List.length_erase_of_mem hx]
      omega
    · exact keepDiagonal e hx
        (fun _ h => List.mem_of_mem_erase h)
        hd.not_mem_erase (ratio a x)
    · refine ⟨q.map (adjust x (ratio a x)),?_,?_⟩
      · rw [List.length_map]
        exact Nat.le_refl _
      · exact (discard a b q x hp).symm
  · have z : ∀ i ∈ D, a i = 0 := by
      intro i hi
      exact Classical.byContradiction
        (fun t => h ⟨i,hi,t⟩)
    exact ⟨D,pack q,hd,by omega,omitInactive a b q e z,
      q,Nat.le_refl _,rfl⟩

theorem reduceOne (s : Piece V) (q : List (Piece V))
    (hd : D.Nodup) (e : Diag (pack (s :: q)) D) :
    Smaller D q.length := by
  cases s with
  | x a b => exact reduceFirst a b q hd e
  | y a b =>
    simpa only [List.length_map] using
      reduceFirst a b (q.map spin) hd (spinDiagonal e)
  | z a b =>
    simpa only [List.length_map] using
      reduceFirst a b ((q.map spin).map spin) hd
        (spinDiagonal (spinDiagonal e))

/-!
*Theorem 20.2.* If $`\mathcal D(T,D)` and $`D` has no repetitions, then every fitting budget $`r` satisfies $`|D|\leq r`.

*Proof.* Use induction on $`r`. At zero the table vanishes, incompatible with any label in $`D` since the corresponding diagonal entry must be nonzero. At a successor budget $`r+1`, open a witnessing list. If empty, the same reasoning applies. Otherwise the tail has length at most $`r`. Use Lemma 20.1 and increase the new budget to $`r`. By induction the resulting diagonal list has length at most $`r`. The original length exceeds it by at most one, as required.

*Lean.* emptyTest, diagonalBound.
-/

theorem emptyTest (e : Diag (fun _ _ _ => 0) D) :
    D.length = 0 := by
  cases D with
  | nil => rfl
  | cons i q =>
    have h : i ∈ i :: q := .head _
    exact False.elim ((e i h i h i h).mpr ⟨rfl,rfl⟩ rfl)

theorem diagonalBound (hd : D.Nodup) (e : Diag T D)
    (a : Fits T r) : D.length ≤ r := by
  induction r generalizing T D with
  | zero =>
    rw [zeroFits.mp a] at e
    exact Nat.le_of_eq (emptyTest e)
  | succ r ih =>
    obtain ⟨q,hq,rfl⟩ := a
    cases q with
    | nil => rw [emptyTest e]; omega
    | cons s q =>
      rw [List.length_cons] at hq
      obtain ⟨B,S,hb,t,g,u⟩ := reduceOne s q hd e
      have v := ih hb g (weaken u (by omega))
      omega

/-!
## A pattern selected by three maps

Use the nonzero entries as the edges of a three-part relation. For a list $`D` of distinct indices and maps $`f,g,h` into the label set, an induced matching will mean that the triple $`f(i),g(j),h(k)` is an edge precisely when $`i=j=k` on the test list. Thus the input data include an ordering of which vertices in the three parts belong together. The condition tests mixed triples as well as matched ones. For a group relation compare the matching argument in \[C-Match\].

*Corollary 20.3.* An induced matching of size $`m` requires every fitting budget to be at least $`m`.

*Proof.* Pull the table back along the three maps. The definition of the matching gives exactly the local diagonal condition for the pulled back table. Theorem 18.1 keeps the budget and Theorem 20.2 bounds the length of the index list by that budget.

*Lean.* matchingBound.
-/

def Induced (T : Table V) (D : List U)
    (f g h : U → V) : Prop :=
  D.Nodup ∧ Diag (pull T f g h) D

theorem matchingBound {D : List U} {f g h : U → V}
    (e : Induced T D f g h) (a : Fits T r) :
    D.length ≤ r :=
  diagonalBound e.1 e.2 (pullFits a f g h)

/-!
*Figure 20. A matching can fail to be induced.*

Solid lines link three proposed triples. The dashed line uses different rows of the same catalogue. A nonzero entry at that mixed choice would invalidate the proposed witness.

## Exercises

*Exercise 20.1.* The definition did not separately require each map to be injective on $`D`. Derive all three injectivity assertions.

*Hint.* Take an existing edge and change just one of its indices.

*Solution 20.1.* Given $`i,j` in the list, start at the nonzero entry indexed by $`(j,j,j)`. If $`f(i)=f(j)` then the triple $`(i,j,j)` has the same nonzero value, forcing $`i=j`. An equality in the second map instead gives the triple $`(j,i,j)`, and an equality in the third map gives $`(j,j,i)`. Both triples must have all three indices equal. The proof uses only the diagonal condition, with no count of the number of distinct labels.

*Lean.* axesInjective.
-/

theorem axesInjective {D : List U} {f g h : U → V}
    (e : Diag (pull T f g h) D)
    (i j : U) (hi : i ∈ D) (hj : j ∈ D) :
    (f i = f j → i = j) ∧ (g i = g j → i = j) ∧
    (h i = h j → i = j) := by
  have a := (e j hj j hj j hj).mpr ⟨rfl,rfl⟩
  unfold pull at a
  simp only [Diag, pull] at e
  refine ⟨?_,?_,?_⟩
  · intro t
    exact ((e i hi j hj j hj).mp (by exact t.symm ▸ a)).1
  · intro t
    exact ((e j hj i hi j hj).mp (by exact t.symm ▸ a)).2
  · intro t
    have u := (e j hj j hj i hi).mp (by exact t.symm ▸ a)
    exact u.2.symm

/-!
*Exercise 20.2.* Can the hypothesis of distinct indices in Theorem 20.2 also be dropped? Test a two-entry list on a singleton type.

*Hint.* Membership in a list does not tell a predicate how many times an element occurs.

*Solution 20.2.* Use the constant one table on the singleton type and repeat its only element twice. Every tested triple has equal indices and nonzero value. One constant piece suffices and the entry is nonzero, giving exact rank one. Yet the test list has length two. Repetition makes the membership test unable to distinguish the two positions that were counted.

*Lean.* repeatedLabel.
-/

theorem repeatedLabel :
    let A : Table Unit := fun _ _ _ => 1
    let L := [(),()]
    Diag A L ∧ Exact A 1 ∧ 1 < L.length := by
  dsimp only
  refine ⟨?_,?_,by decide⟩
  · intro i _ j _ k _
    cases i
    cases j
    cases k
    grind
  · let s := Piece.x (V := Unit) (fun _ => 1)
      (fun _ _ => 1)
    have a : value s = fun _ _ _ => 1 := by
      funext i j k
      exact Rat.one_mul _
    rw [← a]
    apply oneExact _ () () ()
    rw [a]
    grind

/-!
*Exercise 20.3.* A database stores positive scores for recorded triples and zero for all others. A second database uses signed scores and disagrees on some entries. Give a sufficient condition on just the selected triples to transport the induced matching lower bound to the second database. Can the rank of the second table be compared with that of the first using this argument alone?

*Hint.* Track the predicate used in the test. Allow the entries of the two restricted tables to differ even on the matched triples.

*Solution 20.3.* On the entire cube of selected triples, require agreement of the predicate that the score is nonzero. Compose the biconditional for this predicate with the diagonal biconditional for the first table. The resulting condition is the diagonal test for the second table on the same indices. The list of indices is unchanged, so it is still free of repetitions. Corollary 20.3 gives the same lower bound for the second table. This gives only a common lower bound. To see the problem with ordering the budgets, take the Boolean table of Exercise 18.3 and the indicator that all three Boolean labels agree. Select just the true label. Both tables give one there. The former fits one, but the latter is diagonal on the full two-element list and hence cannot fit one by Theorem 20.2. The agreement condition itself is symmetric between the two tables.

*Lean.* replaceWeights, unequalBudgets.
-/

theorem replaceWeights {D : List U} {f g h : U → V}
    (e : Induced T D f g h)
    (w : ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D,
      S (f i) (g j) (h k) ≠ 0 ↔ T (f i) (g j) (h k) ≠ 0)
    (a : Fits S r) : D.length ≤ r := by
  apply matchingBound (T := S) (f := f) (g := g)
    (h := h) _ a
  refine ⟨e.1,?_⟩
  intro i hi j hj k hk
  exact (w i hi j hj k hk).trans (e.2 i hi j hj k hk)

def agreeBit : Table Bool :=
  fun i j k => if i = j ∧ j = k then 1 else 0

theorem unequalBudgets :
    beacon true true true = 1 ∧
    agreeBit true true true = 1 ∧
    Fits beacon 1 ∧ ¬ Fits agreeBit 1 := by
  have a : Diag agreeBit [false,true] := by
    intro i _ j _ k _
    unfold agreeBit
    split <;> grind
  refine ⟨?_,?_,strictSelection.1.1,?_⟩
  · simp [beacon, value]
  · simp [agreeBit]
  · intro e
    have u := diagonalBound (by decide) a e
    simp at u

/-!
# 21. Upper bounds from covers of the support

Imagine viewing each nonzero entry of a table as an edge with one endpoint in each of three parts. Choose some vertices in each part so that every edge meets at least one choice. This is a vertex cover. The lists need not be minimal, the parts need not be disjoint as label types, and the cover may contain vertices that meet no edge at all. We will build a slice decomposition whose budget is the number of chosen vertices, counting each choice in the part in which it is made.

A direct instruction to put a copy of each chosen plane in the decomposition poses a problem. If a triple meets several choices, which plane is supposed to contribute its value? The proof will assign strict priority among directions and then within a direction. This addresses both overlaps between different parts and repeated vertices within a part. There is no assumption on the signs of the entries.

## Copying selected planes

For lists $`A,B,C` write $`M_X(A,T)` for the table that copies $`T` at triples with $`i` in $`A` and is zero elsewhere. Use $`M_Y` and $`M_Z` for the other axes. In the code we take decidable equality on labels to evaluate list membership. Ordinary classical reasoning would also supply such a test for proofs restricted to existence.

*Lemma 21.1.* Copying selected planes along any one axis fits a budget equal to the length of the corresponding list.

*Proof.* For $`X` use induction on the list, allowing the input table to vary. The empty mask is zero. For a head $`x` use the piece with isolated factor the indicator of $`x` and matrix $`T(x,j,k)`. For the remaining list use the input table with its $`x` plane cleared. At $`i=x` the first piece contributes the desired entry and the rest contribute zero even if the label recurs. At $`i\ne x` the first piece vanishes and selection by the remaining list gives the desired value. Apply Theorem 17.2. Rotating $`Y` or $`Z` into the first position, selecting and rotating back gives the other two statements by Theorem 18.2.

*Lean.* maskFirst, maskSecond, maskThird.
-/

variable [DecidableEq V]

def maskX (A : List V) (T : Table V) : Table V :=
  fun i j k => if i ∈ A then T i j k else 0

def maskY (B : List V) (T : Table V) : Table V :=
  fun i j k => if j ∈ B then T i j k else 0

def maskZ (C : List V) (T : Table V) : Table V :=
  fun i j k => if k ∈ C then T i j k else 0

theorem maskFirst (A : List V) (T : Table V) :
    Fits (maskX A T) A.length := by
  induction A generalizing T with
  | nil =>
    apply zeroFits.mpr
    funext i j k
    simp [maskX]
  | cons x A ih =>
    let a : Vec V := fun i => if i = x then 1 else 0
    let s := Piece.x a (T x)
    let U : Table V := fun i j k =>
      if i = x then 0 else T i j k
    have e : maskX (x :: A) T =
        plus (value s) (maskX A U) := by
      funext i j k
      by_cases u : i = x
      · subst i
        simp [maskX, plus, value, s, a, U, Rat.add_zero]
      · simp [maskX, plus, value, s, a, U, u, Rat.zero_add]
    rw [e, List.length_cons, Nat.add_comm]
    exact addFits (oneFits s) (ih U)

theorem maskSecond (B : List V) (T : Table V) :
    Fits (maskY B T) B.length :=
  turnFits (turnFits (maskFirst B (turn T)))

theorem maskThird (C : List V) (T : Table V) :
    Fits (maskZ C T) C.length :=
  turnFits (maskFirst C (turn (turn T)))

/-!
## Charging each entry exactly once

Write $`\operatorname{Cov}(T,A,B,C)` for the condition that $`T(i,j,k)\ne 0` implies $`i\in A` or $`j\in B` or $`k\in C`.

*Theorem 21.2.* If $`\operatorname{Cov}(T,A,B,C)`, then $`T` fits budget $`|A|+|B|+|C|`.

*Proof.* First apply the $`X` mask to the original table. For the $`Y` mask clear every plane already selected by $`X`. For the $`Z` mask clear every plane selected by either of the preceding directions. At an entry covered in the first direction, the first term is the original entry and both later terms vanish. If the second direction is the first to cover it, only the middle term copies the entry. If only the third covers it, the last term copies it. An uncovered entry vanishes by the cover condition. The sum is therefore exactly $`T`. Add the three budgets from Lemma 21.1.

*Lean.* coverSplit, coverFits.
-/

def Covers (T : Table V) (A B C : List V) : Prop :=
  ∀ i j k, T i j k ≠ 0 → i ∈ A ∨ j ∈ B ∨ k ∈ C

def dropX (A : List V) (T : Table V) : Table V :=
  fun i j k => if i ∈ A then 0 else T i j k

def dropY (B : List V) (T : Table V) : Table V :=
  fun i j k => if j ∈ B then 0 else T i j k

variable {A C : List V}

theorem coverSplit (e : Covers T A B C) :
    plus (plus (maskX A T) (maskY B (dropX A T)))
      (maskZ C (dropY B (dropX A T))) = T := by
  funext i j k
  by_cases x : i ∈ A
  · simp [plus, maskX, maskY, maskZ, Rat.add_zero,
      dropX, dropY, x]
  by_cases y : j ∈ B
  · simp [plus, maskX, maskY, maskZ, Rat.add_zero,
      Rat.zero_add, dropX, dropY, x, y]
  by_cases z : k ∈ C
  · simp [plus, maskX, maskY, maskZ, Rat.add_zero,
      Rat.zero_add, dropX, dropY, x, y, z]
  have a : T i j k = 0 := by
    apply Classical.byContradiction
    intro h
    rcases e i j k h with hx | hy | hz
    · exact x hx
    · exact y hy
    · exact z hz
  simp [plus, maskX, maskY, maskZ, x, y, z, a,
    Rat.zero_add]

theorem coverFits (e : Covers T A B C) :
    Fits T (A.length + B.length + C.length) := by
  have a := addFits (maskFirst A T)
    (maskSecond B (dropX A T))
  have b := addFits a (maskThird C (dropY B (dropX A T)))
  rw [coverSplit e] at b
  exact b

/-!
## When lower and upper bounds meet

*Theorem 21.3.* If every nonzero entry of $`T` has its first coordinate in a finite list $`D`, then $`|D|` is a fitting budget. If in addition $`D` has no repetitions and $`\mathcal D(T,D)`, the rank is exactly $`|D|`.

*Proof.* Use the cover with $`D` on the first axis and empty lists elsewhere. The upper bound is Theorem 21.2. The additional hypotheses bring Theorem 20.2 into play, so no smaller budget can fit.

*Lean.* firstSupport, sharpDiagonal.
-/

theorem firstSupport (e : ∀ i j k, T i j k ≠ 0 → i ∈ D) :
    Fits T D.length := by
  have a : Covers T D [] [] :=
    fun i j k h => Or.inl (e i j k h)
  exact coverFits a

theorem sharpDiagonal (hd : D.Nodup) (e : Diag T D)
    (a : ∀ i j k, T i j k ≠ 0 → i ∈ D) :
    Exact T D.length :=
  ⟨firstSupport a,fun _ h => diagonalBound hd e h⟩

/-!
The sharpened hypothesis about the first coordinate is worth keeping in mind. We have no need for global vanishing at all off-diagonal entries. The diagonal test used for the lower bound looks only at the cube, while the upper bound looks only at which first-coordinate planes contain nonzero entries. This lets the two halves of the argument use quite different descriptions of a table.

## Exercises

*Exercise 21.1.* Make the diagonal result explicit for a coefficient function $`a`. Allow zero or undefined intended coefficients outside a finite list of interest, representing those by arbitrary rational values in the function. State the exact restriction on the listed coefficients that you use.

*Hint.* Gate the table itself by membership in the finite list.

*Solution 21.1.* On a triple with first coordinate listed and all three coordinates equal, return $`a(i)`. Else return zero. Assume the list is free of repetitions and each listed coefficient is nonzero. On the test cube the indicator condition reduces to equality of all three labels. Nonvanishing of the selected coefficient then gives the desired biconditional. The entry rule also certifies support in the listed first planes. Apply Theorem 21.3. No coefficient outside the list enters either check.

*Lean.* weightedDiagonal.
-/

def weighted (D : List V) (a : Vec V) : Table V :=
  fun i j k =>
    if i ∈ D ∧ i = j ∧ j = k then a i else 0

theorem weightedDiagonal (hd : D.Nodup) (a : Vec V)
    (e : ∀ i ∈ D, a i ≠ 0) :
    Exact (weighted D a) D.length := by
  apply sharpDiagonal hd
  · intro i hi j _ k _
    have z := e i hi
    unfold weighted
    split <;> grind
  · intro i j k u
    unfold weighted at u
    split at u <;> grind

/-!
*Exercise 21.2.* A cover and an induced matching have been supplied for the same support. Prove that the matching size cannot exceed the cost of the cover. What follows if they agree?

*Hint.* Use the cover directly as the hypothesis of the matching bound, through its slice certificate.

*Solution 21.2.* Apply Corollary 20.3 to the fitting budget from Theorem 21.2. This gives the stated inequality. If the numbers coincide, that certificate fits at the matching size. The matching also bounds every fitting budget from below, giving exact rank. The equality of the two supplied numbers is an additional assumption in this conclusion.

*Lean.* sandwich, meet.
-/

theorem sandwich {I : List U} {f g h : U → V}
    (a : Induced T I f g h) (e : Covers T A B C) :
    I.length ≤ A.length + B.length + C.length :=
  matchingBound a (coverFits e)

theorem meet {I : List U} {f g h : U → V}
    (a : Induced T I f g h) (e : Covers T A B C)
    (t : I.length = A.length + B.length + C.length) :
    Exact T I.length := by
  refine ⟨?_, fun _ u => matchingBound a u⟩
  rw [t]
  exact coverFits e

/-!
*Exercise 21.3.* Does the cover bound always recover exact rank if the cover has minimum size? Test the constant one table on two labels.

*Hint.* For a cover of cost less than two, attempt to choose one unselected label in each part.

*Solution 21.3.* A list of Boolean labels of length less than two misses at least one label. If the total cover cost were less than two, each part would miss a label. The three missing labels make an uncovered nonzero entry. Both labels on the first axis give a cover of cost two, hence the minimum cover cost is two. The constant one table itself has exact rank one by its constant factorization and a nonzero evaluation. Its support therefore illustrates a strict gap in the cover estimate.

*Lean.* missedBit, fullCosts.
-/

theorem missedBit (A : List Bool) (h : A.length < 2) :
    ∃ i, i ∉ A := by
  cases A with
  | nil => exact ⟨true,by simp⟩
  | cons x xs =>
    cases xs with
    | nil => exact ⟨!x,by cases x <;> simp⟩
    | cons y ys => simp at h; omega

def allBits : Table Bool := fun _ _ _ => 1

theorem fullCosts :
    Exact allBits 1 ∧ Covers allBits [true,false] [] [] ∧
    ∀ A B C, Covers allBits A B C →
      2 ≤ A.length + B.length + C.length := by
  refine ⟨?_,?_,?_⟩
  · let s := Piece.x (V := Bool) (fun _ => 1)
      (fun _ _ => 1)
    have e : value s = allBits := by
      funext i j k
      exact Rat.one_mul _
    rw [← e]
    apply oneExact _ true true true
    rw [e, allBits]
    grind
  · intro i j k _
    cases i <;> simp
  · intro A B C h
    apply Classical.byContradiction
    intro d
    obtain ⟨i,x⟩ := missedBit A (by omega)
    obtain ⟨j,y⟩ := missedBit B (by omega)
    obtain ⟨k,z⟩ := missedBit C (by omega)
    have u := h i j k (by unfold allBits; grind)
    exact u.elim x (fun a => a.elim y z)

/-!
# 22. A tensor for ordered partitions

Take a set of $`n` positions. In a three-way allocation each position should belong to exactly one of three recipients. Think of a proposal by one recipient as a binary word, with a one wherever that recipient claims ownership. A feasible triple of proposals is an ordered partition of the positions. An induced matching now asks for a catalogue of allocations with a special property. No new feasible allocation may be assembled by mixing proposals from different catalogue entries.

This problem is related to the integer digit triples used by Kleinberg, Sawin and Speyer \[C-KSS\]. We use the target one and binary digits. Our tensor has rational entries even though it is indexed by words. In particular, the equality of three digits summing to one is tested in the natural numbers before any table value is assigned. The parity test considered later is a separate relation.

## A coordinate test

Write $`w(x)` for the number of ones in a word $`x`. A scan reads the three words together from left to right. At each position it tests the sum of the three current digits. It accepts simultaneous exhaustion and rejects early exhaustion of any proper subset of the words. Define $`P_n(x,y,z)` to be one if $`x` has length $`n` and the scan accepts with the test that every sum is one. Define it to be zero otherwise. Thus words of every length can be present in the ambient type.

*Lemma 22.1.* If $`P_n(x,y,z)\ne 0`, all three words have length $`n` and

$$`w(x)+w(y)+w(z)=n.`

*Proof.* Unpack the nonzero test to obtain the length of $`x` and acceptance. Induct along $`x`. Exhaustion requires both other words to be empty and the three weights then sum to zero. With a first digit present, each of the other words must have a first digit too. Acceptance supplies a total of one at the current position and acceptance on the tails. By induction the tails have equal lengths and their weights sum to that common length. Adding the one position and the one unit of weight gives the result.

*Lean.* partTest, scanTotals, partTotals.
-/

abbrev Word := List Bool

def bit (x : Bool) : Nat := if x then 1 else 0

def weight : Word → Nat
  | [] => 0
  | x :: u => bit x + weight u

def scan (good : Nat → Bool) : Word → Word → Word → Bool
  | [], [], [] => true
  | a :: x, b :: y, c :: z =>
    good (bit a + bit b + bit c) && scan good x y z
  | _, _, _ => false

def once (s : Nat) : Bool := decide (s = 1)

def parts (n : Nat) : Table Word :=
  fun x y z => if x.length = n ∧ scan once x y z
    then 1 else 0

variable {n : Nat} {x y z : Word}

theorem partTest :
    parts n x y z ≠ 0 ↔
    x.length = n ∧ scan once x y z = true := by
  unfold parts
  split <;> grind

theorem scanTotals (e : scan once x y z = true) :
    y.length = x.length ∧ z.length = x.length ∧
    weight x + weight y + weight z = x.length := by
  induction x generalizing y z with
  | nil =>
    cases y <;> cases z <;> simp_all [scan, weight]
  | cons a x ih =>
    cases y with
    | nil => simp [scan] at e
    | cons b y =>
      cases z with
      | nil => simp [scan] at e
      | cons c z =>
        simp only [scan, Bool.and_eq_true, once,
          decide_eq_true_eq] at e
        obtain ⟨u,v,t⟩ := ih e.2
        simp only [List.length_cons, weight]
        omega

theorem partTotals (h : parts n x y z ≠ 0) :
    x.length = n ∧ y.length = n ∧ z.length = n ∧
    weight x + weight y + weight z = n := by
  obtain ⟨a,b⟩ := partTest.mp h
  rw [← a]
  exact ⟨rfl,scanTotals b⟩

/-!
## From total weight to a cheap cover

A word is light at size $`n` if it has length $`n` and weight at most $`\lfloor n/3\rfloor`. The cutoff is fixed across the three parts. There is no instruction to balance the sizes of the three recipients in any individual allocation.

*Theorem 22.2.* Let $`L` contain every light word at size $`n`. Then $`P_n` fits $`3|L|`. Any catalogue satisfying the induced matching condition has at most $`3|L|` entries.

*Proof.* At a nonzero entry at least one of the three weights is at most $`\lfloor n/3\rfloor`. Otherwise each weight would exceed $`n/3` and the sum would exceed $`n`, contrary to Lemma 22.1. Each word has length $`n`, so at least one belongs to $`L`. Use that list as the cover in each direction in Theorem 21.2, giving total cost $`3|L|`. Apply Corollary 20.3 to this budget.

*Lean.* lightCover, lightFits, catalogueBound.
-/

def ListsLight (L : List Word) (n : Nat) :=
  ∀ u : Word, u.length = n → weight u ≤ n / 3 → u ∈ L

variable {L : List Word}

theorem lightCover (e : ListsLight L n) :
    Covers (parts n) L L L := by
  intro x y z h
  obtain ⟨a,b,c,t⟩ := partTotals h
  by_cases i : weight x ≤ n / 3
  · exact Or.inl (e x a i)
  by_cases j : weight y ≤ n / 3
  · exact Or.inr (Or.inl (e y b j))
  exact Or.inr (Or.inr (e z c (by omega)))

theorem lightFits (e : ListsLight L n) :
    Fits (parts n) (3 * L.length) := by
  have t : 3 * L.length = L.length + L.length + L.length :=
    by omega
  rw [t]
  exact coverFits (lightCover e)

theorem catalogueBound (e : ListsLight L n)
    {I : List U} {f g h : U → Word}
    (a : Induced (parts n) I f g h) :
    I.length ≤ 3 * L.length :=
  matchingBound a (lightFits e)

/-!
*Figure 22. One owner per position.*

Each column displays the membership of a position in the three parts of a proposed partition. A single one is required in each column of the partition table.

## Exercises

*Exercise 22.1.* Find an induced matching with two entries on two positions. Give the three proposals as words for each entry. Check all mixed choices.

*Hint.* Let the first position move from recipient one to recipient two. Move the second position from recipient two to recipient three.

*Solution 22.1.* Use binary indices zero and one, with catalogue rows

$$`(10,01,00),\qquad (00,10,01).`

Here a proposal lists the first position before the second. At the first position exactly one claim occurs precisely when the first two row indices agree. At the second position the analogous requirement is agreement of the last two indices. Thus the two valid choices are the constant triples of indices. The finite check below evaluates all eight combinations, including the six other triples, and verifies distinctness of the index list.

*Lean.* twoAllocations.
-/

def firstBid (i : Bool) : Word := [!i,false]
def nextBid (i : Bool) : Word := [i,!i]
def lastBid (i : Bool) : Word := [false,i]

theorem twoAllocations :
    Induced (parts 2) [false,true] firstBid nextBid
      lastBid := by
  refine ⟨by decide,?_⟩
  intro i _ j _ k _
  simp only [pull, partTest]
  cases i <;> cases j <;> cases k <;> decide

/-!
*Exercise 22.2.* Replace the test of sum one by the test of odd sum. Does every ordered partition still pass? Exhibit an accepted triple which fails the original test. Prove that equality of total weight with the common length is enough to restore the implication back to the partition test.

*Hint.* For nonempty words, an accepted initial digit sum is positive. Keep a lower bound for the total weight of the tail when using induction.

*Solution 22.2.* A sum of one is odd at each position, so induction over the scan gives forward acceptance. Three one-letter words each equal to one pass parity with sum three and fail the exact test. In any accepted parity scan each initial sum contributes at least one. By induction total weight is at least the length of the first word. In the equality case the initial contribution must be one and the tail also has equality. Apply the induction conclusion to the tail and restore the initial digit. At simultaneous exhaustion the weight and length are both zero and both tests accept.

*Lean.* oddForward, oddException, oddTight.
-/

def oddSum (s : Nat) : Bool := decide (s % 2 = 1)

theorem oddForward (e : scan once x y z = true) :
    scan oddSum x y z = true := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [scan]
  | cons a x ih =>
    cases y with
    | nil => simp [scan] at e
    | cons b y =>
      cases z with
      | nil => simp [scan] at e
      | cons c z =>
        simp only [scan, Bool.and_eq_true, once,
          decide_eq_true_eq] at e
        rw [scan, e.1, ih e.2]
        rfl

theorem oddException :
    scan oddSum [true] [true] [true] = true ∧
    scan once [true] [true] [true] = false := by
  decide

theorem oddTight (e : scan oddSum x y z = true) :
    x.length ≤ weight x + weight y + weight z ∧
    (weight x + weight y + weight z = x.length →
      scan once x y z = true) := by
  induction x generalizing y z with
  | nil =>
    cases y <;> cases z <;> simp_all [scan, weight]
  | cons a x ih =>
    cases y with
    | nil => simp [scan] at e
    | cons b y =>
      cases z with
      | nil => simp [scan] at e
      | cons c z =>
        simp only [scan, Bool.and_eq_true, oddSum,
          decide_eq_true_eq] at e
        obtain ⟨u,v⟩ := ih e.2
        simp only [List.length_cons, weight]
        refine ⟨by omega,?_⟩
        intro t
        rw [scan, Bool.and_eq_true]
        exact ⟨decide_eq_true (by omega),v (by omega)⟩

/-!
*Exercise 22.3.* Consider a catalogue of triples of words. Suppose the first proposal of every row has length $`n`, the total weight within each row is $`n`, and a mixed triple passes the odd scan exactly when the three row indices coincide. Prove that distinct row indices give an induced matching for the partition table. Do we need the weight condition on mixed triples?

*Hint.* Use a different direction of the comparison between the two scans for each implication.

*Solution 22.3.* For any nonzero entry the exact scan passes. By Exercise 22.2 the odd scan passes too, forcing the indices to agree. Conversely, when the indices agree, the odd scan passes by hypothesis. Only now use equality of the weight sum with $`n`, which is the length of the first word. The equality case of Exercise 22.2 turns odd acceptance into exact acceptance. Together with the length test this gives a nonzero entry. Thus the proof needs the weight condition only on the given catalogue rows. No bound on the sum of weights of a mixed selection is needed.

*Lean.* oddCatalogue.
-/

def OddRows (n : Nat) (I : List U)
    (f g h : U → Word) : Prop :=
  I.Nodup ∧
  (∀ i ∈ I, (f i).length = n ∧
    weight (f i) + weight (g i) + weight (h i) = n) ∧
  ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
    scan oddSum (f i) (g j) (h k) = true ↔
    i = j ∧ j = k

theorem oddCatalogue {I : List U} {f g h : U → Word}
    (e : OddRows n I f g h) :
    Induced (parts n) I f g h := by
  refine ⟨e.1,?_⟩
  intro i hi j hj k hk
  have a := e.2.2 i hi j hj k hk
  rw [pull, partTest]
  constructor
  · exact fun d => a.mp (oddForward d.2)
  · rintro ⟨rfl,rfl⟩
    obtain ⟨len,t⟩ := e.2.1 i hi
    have h := oddTight (a.mpr ⟨rfl,rfl⟩)
    exact ⟨len,h.2 (t.trans len.symm)⟩

/-!
# 23. Counting light words with integer weights

The previous cover is only useful if the short list can be counted. At this stage a direct approach would classify words according to the number of positions occupied by ones, count every class and add the results through the threshold. We will instead evaluate one weighted sum over all words, then compare its terms with a common lower bound for the class of interest.

The method reflects an idea in the counting argument of Ellenberg and Gijswijt \[C-EG\], where an exponential weight is used to study a tail of a digit sum. Here all ingredients will be integers, and the comparison will hold at each finite length. No limiting distribution or real exponential estimate will be needed.

## Enumerating the cube

Let $`W_0` be the list containing the empty word. Build $`W_{n+1}` by concatenating two copies of $`W_n`, prefixing zero in the first copy and one in the second. We first need completeness of this enumeration. For the budget argument, completeness and a bound on the list length would suffice even if we had not checked uniqueness. Uniqueness also allows the list length to serve as a count of distinct words.

*Lemma 23.1.* A word belongs to $`W_n` exactly when it has length $`n`. The list has no repeated word.

*Proof.* At length zero only the empty word is listed. At the next length a nonempty word belongs precisely when its tail was listed, since its initial digit identifies one of the copies. This proves membership by induction. Prefixing a fixed digit preserves distinctness, because equal prefixed words have equal tails. The two copies cannot share a word since their first digits differ. Induction from the singleton list proves uniqueness.

*Lean.* wordsSpec, prefixDistinct, wordsDistinct.
-/

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (List.cons false) ++
           (words n).map (List.cons true)

theorem wordsSpec (n : Nat) (u : Word) :
    u ∈ words n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [words]
  | succ n ih =>
    cases u with
    | nil => simp [words]
    | cons a u =>
      cases a <;> simp [words, List.mem_map, ih]

theorem prefixDistinct (a : Bool) (L : List Word)
    (h : L.Nodup) : (L.map (List.cons a)).Nodup := by
  induction L with
  | nil => simp
  | cons u L ih =>
    obtain ⟨x,y⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_,ih y⟩
    simpa [List.mem_map] using x

theorem wordsDistinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    refine ⟨prefixDistinct _ _ ih,prefixDistinct _ _ ih,?_⟩
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hj
    simp

/-!
## A weighted census

Give a zero digit weight $`q` and a one digit weight one, for a natural parameter $`q`. The credit of a word is the product of its digit weights. Write $`B_q(L)` for the sum of credits over a list $`L`. The direction of weighting is deliberate. A light word has relatively many zeros, so we want to reward zeros when estimating how many light words there can be.

*Proposition 23.2.* For a word $`x` let $`z(x)` count its zero digits. Then $`z(x)+w(x)` is its length, and the credit of $`x` is $`q^{z(x)}`. The total credit satisfies

$$`B_q(W_n)=(q+1)^n.`

*Proof.* Induct on the word. A prefixed zero increases the zero count by one and multiplies credit by $`q`. A prefixed one increases only the weight $`w`. The empty word has both counts zero and credit one. For the total, summation distributes over concatenation by induction on the first list. Prefixing every word by a common digit multiplies the sum by that digit's weight, by distributivity at each step of the list. The two copies thus have combined credit $`(q+1)B_q(W_n)`. Iterate from credit one at length zero.

*Lean.* countDigits, sumAppend, sumPrefix, sumWords.
-/

def zeros : Word → Nat
  | [] => 0
  | a :: x => (if a then 0 else 1) + zeros x

def credit (q : Nat) : Word → Nat
  | [] => 1
  | a :: x => (if a then 1 else q) * credit q x

def bank (q : Nat) : List Word → Nat
  | [] => 0
  | x :: L => credit q x + bank q L

theorem countDigits (q : Nat) (x : Word) :
    zeros x + weight x = x.length ∧
    credit q x = q ^ zeros x := by
  induction x with
  | nil => simp [zeros, weight, credit]
  | cons a x ih =>
    obtain ⟨u,v⟩ := ih
    cases a <;>
      simp [zeros, weight, bit, credit, v, Nat.pow_add] <;>
      omega

theorem sumAppend (q : Nat) (L M : List Word) :
    bank q (L ++ M) = bank q L + bank q M := by
  induction L with
  | nil => simp [bank]
  | cons x L ih => simp [bank, ih, Nat.add_assoc]

theorem sumPrefix (q : Nat) (a : Bool) (L : List Word) :
    bank q (L.map (List.cons a)) =
    (if a then 1 else q) * bank q L := by
  induction L with
  | nil => simp [bank]
  | cons x L ih => simp [bank, ih, credit, Nat.mul_add]

theorem sumWords (q n : Nat) :
    bank q (words n) = (q+1)^n := by
  induction n with
  | zero => simp [words, bank, credit]
  | succ n ih =>
    rw [words, sumAppend, sumPrefix, sumPrefix, ih,
        Nat.pow_succ, Nat.mul_comm _ (q+1), Nat.add_mul]
    simp

/-!
## The tail inequality

Filter $`W_n` by keeping exactly the words with $`w(x)\leq k`, and denote the resulting list by $`L_{n,k}`. We use natural subtraction in the next formula, so $`n-k` is zero if $`k>n`.

*Theorem 23.3.* For every positive integer $`q`,

$$`|L_{n,k}|q^{n-k}\leq(q+1)^n.`

*Proof.* For every retained word, the digit count gives at least $`n-k` zeros. Since $`q\geq 1`, its credit is at least $`q^{n-k}`. Induct on the original list to sum this lower estimate. A kept entry pays for one extra copy of this common quantity. A rejected entry contributes a nonnegative credit and no extra copy. Thus the original list's credit bounds the filtered length times the common quantity. Apply Proposition 23.2 to the original list $`W_n`.

*Lean.* payFilter, tailBound.
-/

def low (k : Nat) (u : Word) : Bool :=
  decide (weight u ≤ k)

def light (n k : Nat) := (words n).filter (low k)

theorem payFilter (q n k : Nat) (hq : 0 < q)
    (L : List Word) (same : ∀ x ∈ L, x.length = n) :
    (L.filter (low k)).length * q^(n-k) ≤ bank q L := by
  induction L with
  | nil => simp [bank]
  | cons x L ih =>
    have r := ih (fun y h => same y (.tail _ h))
    rw [List.filter_cons, bank]
    split
    · rename_i u
      have t := same x (.head _)
      have a : weight x ≤ k := of_decide_eq_true u
      obtain ⟨b,c⟩ := countDigits q x
      have w : q^(n-k) ≤ q^(zeros x) :=
        Nat.pow_le_pow_right hq (by omega)
      rw [List.length_cons, Nat.succ_mul, c]
      omega
    · omega

theorem tailBound (q n k : Nat) (hq : 0 < q) :
    (light n k).length * q^(n-k) ≤ (q+1)^n := by
  rw [← sumWords]
  exact payFilter q n k hq (words n)
    (fun x h => (wordsSpec n x).mp h)

/-!
*Figure 23. Credit for a zero digit.*

Take the upper branch for zero and the lower branch for one. The upper edge multiplies the current credit by $`q`. The top terminal label denotes the product $`q^2`.

## Exercises

*Exercise 23.1.* Supply the precise coverage guarantee for the list required in Theorem 22.2. Check also the converse, so that no words with excessive weight or wrong length enter the list.

*Hint.* Separate initial membership from passing the filter.

*Solution 23.1.* Membership in the filtered list is equivalent to membership in the enumerated cube and acceptance by the weight test. The first predicate is length $`n` by Lemma 23.1. The second is the inequality $`w(x)\leq k` by definition. Take $`k=\lfloor n/3\rfloor` and use the implication from the two conditions to membership to obtain the coverage guarantee.

*Lean.* lightSpec, lightComplete.
-/

theorem lightSpec (n k : Nat) (x : Word) :
    x ∈ light n k ↔ x.length = n ∧ weight x ≤ k := by
  simp only [light, List.mem_filter, low,
    decide_eq_true_eq, wordsSpec]

theorem lightComplete (n : Nat) :
    ListsLight (light n (n / 3)) n :=
  fun x a b => (lightSpec _ _ x).mpr ⟨a,b⟩

/-!
*Exercise 23.2.* Evaluate the unweighted count and compare it with the bound at $`q=1`. What information about the threshold remains in the bound?

*Hint.* Specialize the credit function before taking the total.

*Solution 23.2.* At one every word receives unit credit, including the empty word. Induction on a list shows that its total credit equals its length. The full cube therefore has length $`2^n`. Substituting one in the tail inequality gives only $`|L_{n,k}|\leq 2^n` because the power multiplying the filtered length is one for every threshold. A nontrivial use of this particular estimate must take account of unequal credits.

*Lean.* unitBank, cubeCount, unitTail.
-/

theorem unitBank (L : List Word) : bank 1 L = L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [bank, ih, (countDigits 1 x).2, Nat.one_pow]
    simp [Nat.add_comm]

theorem cubeCount (n : Nat) : (words n).length = 2^n := by
  rw [← unitBank, sumWords]

theorem unitTail (n k : Nat) :
    (light n k).length ≤ 2^n := by
  have e := tailBound 1 n k (by decide)
  rw [Nat.one_pow, Nat.mul_one] at e
  exact e

/-!
*Exercise 23.3.* Evaluate the ledger for $`n=3`, $`k=1`, $`q=2`. Account separately for the loss from replacing all retained credits by their common lower bound and the loss from counting the credit of rejected words.

*Hint.* Compute the full sum, the retained sum and the common lower estimate in that order.

*Solution 23.3.* The retained list is $`000,001,010,100`. Its credits are $`8,4,4,4`, summing to twenty. Using four as the common lower bound leaves sixteen units, a loss of four. The full cube has credit twenty-seven, so the discarded contribution is seven. Both losses occur before the list length is multiplied by three to obtain a cover. This calculation distinguishes two sources of slack even when the choice of credit makes the common lower bound exact on most of the retained entries.

*Lean.* ledgerThree.
-/

theorem ledgerThree :
    let L := light 3 1
    L.map (credit 2) = [8,4,4,4] ∧
    bank 2 L = 20 ∧ bank 2 (words 3) = 27 ∧
    bank 2 L - L.length * 2^(3-1) = 4 ∧
    bank 2 (words 3) - bank 2 L = 7 := by
  decide

/-!
# 24. An exponential bound for mixed allocations

We now combine the weighted count with both sides of the slice argument. The object being bounded is a list of rows in a catalogue. Each row specifies one proposal in each of three positions. The defining condition is a biconditional on every selection of one proposal per position, including selections from different rows. We measure the size of a catalogue by its number of rows, always using a list of distinct row indices.

For the exact partition relation the accepted selections should be exactly the catalogue rows. A second application uses the same requirement for the odd scan and an extra hypothesis about the total weight of each row. Over binary digits this is the relation of a three-colored sum with an all-ones target under addition modulo two. Compare the target convention of \[C-KSS\] and the characteristic-two problem in \[C-Kleinberg\]. Our proof for parity uses the weight hypothesis from Exercise 22.3. It does not give an unrestricted upper bound for every three-colored sum-free set in that group.

## A finite inequality

*Theorem 24.1.* For an induced matching of size $`m` in the partition table $`P_n`, every integer $`q\geq 1` gives

$$`m q^{n-\lfloor n/3\rfloor}\leq 3(q+1)^n.`

In particular when $`n=3d`,

$$`m4^d\leq 3\cdot27^d.`

*Proof.* Use the list $`L_{n,\lfloor n/3\rfloor}` of Chapter 23. By Exercise 23.1 it contains every light word. Theorem 22.2 bounds $`m` by three times its length, and multiplying by the indicated power preserves the inequality. Reassociate the right side and use Theorem 23.3 to bound the product of the length and the power. For the second assertion use $`q=2`. The exponent on the left is $`2d` and the bases after grouping the powers are $`2^2` on the left and $`3^3` on the right.

*Lean.* finiteBound, blockBound.
-/

variable {I : List U} {f g h : U → Word}

theorem finiteBound (a : Induced (parts n) I f g h)
    (q : Nat) (hq : 0 < q) :
    I.length * q^(n-n/3) ≤ 3 * (q+1)^n := by
  have x := catalogueBound (lightComplete n) a
  have y := Nat.mul_le_mul_right (q^(n-n/3)) x
  rw [Nat.mul_assoc] at y
  exact Nat.le_trans y (Nat.mul_le_mul_left 3
    (tailBound q n (n/3) hq))

theorem blockBound (d : Nat)
    (a : Induced (parts (3*d)) I f g h) :
    I.length * 4^d ≤ 3 * 27^d := by
  have x := finiteBound a 2 (by decide)
  have u : 3*d - 3*d/3 = 2*d := by omega
  rw [u, Nat.pow_mul, Nat.pow_mul] at x
  exact x

/-!
## Measuring the saving against the cube

It is useful to express a bound without fractional bases or asymptotic notation. Use a block of twenty-one positions and measure the number of rows against the number of binary words in the full cube of the same length. We will compare two integer products directly. The factor of three in the covering argument is paid once for the whole word.

*Theorem 24.2.* At length $`21b` with $`b>0`, every induced partition matching satisfies

$$`3^b m < 3\cdot 2^{21b}.`

*Proof.* The numerical inequality $`3\cdot27^7<32^7` is strict. Raise it to the positive power $`b` and split the power of the product, obtaining

$$`3^b27^{7b}<32^{7b}.`

Multiply the block inequality of Theorem 24.1 at $`d=7b` by $`3^b`. The strict comparison just obtained then gives

$$`3^b m4^{7b}<3\cdot32^{7b}.`

Since $`32=2^3\cdot4`, factor out $`4^{7b}` on the right. Cancel this common factor in the strict comparison and use $`3(7b)=21b`.

*Lean.* sevenBlocks, saving, density.
-/

theorem sevenBlocks (b : Nat) (hb : b > 0) :
    3^b * 27^(7*b) < 32^(7*b) := by
  have e : 3 * 27^7 < 32^7 := by decide
  have t := Nat.pow_lt_pow_left e (Nat.ne_of_gt hb)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at t
  exact t

theorem saving (b m : Nat) (hb : b > 0)
    (h : m * 4^(7*b) ≤ 3 * 27^(7*b)) :
    3^b * m < 3 * 2^(21*b) := by
  have t := Nat.mul_le_mul_left (3^b) h
  rw [← Nat.mul_assoc, Nat.mul_left_comm _ 3] at t
  have z := Nat.mul_lt_mul_of_pos_left
    (sevenBlocks b hb) (show 0 < 3 by decide)
  have u := Nat.lt_of_le_of_lt t z
  have r : 32^(7*b) = 2^(21*b) * 4^(7*b) := by
    rw [show 32 = 2^3 * 4 by decide, Nat.mul_pow,
        ← Nat.pow_mul, ← Nat.mul_assoc]
  rw [r, ← Nat.mul_assoc 3] at u
  exact Nat.lt_of_mul_lt_mul_right u

theorem density (b : Nat) (hb : b > 0)
    (a : Induced (parts (21*b)) I f g h) :
    3^b * I.length < 3 * 2^(21*b) := by
  have u : 21*b = 3*(7*b) := by omega
  rw [u] at a
  exact saving b I.length hb (blockBound (7*b) a)

/-!
## A second relation

*Corollary 24.3.* Suppose a catalogue passes the mixed odd-sum criterion and each matched row has total weight $`n` and first word of length $`n`. The finite inequality of Theorem 24.1 and the strict bound of Theorem 24.2 at the indicated lengths also hold for this catalogue.

*Proof.* Exercise 22.3 converts these hypotheses into an induced matching for the exact partition relation on the original list of indices. The two estimates apply with that list and hence with its original size. In particular no selection of a smaller subcatalogue enters the prefactor.

*Lean.* parityFinite, parityDensity.
-/

theorem parityFinite (a : OddRows n I f g h)
    (q : Nat) (hq : 0 < q) :
    I.length * q^(n-n/3) ≤ 3 * (q+1)^n :=
  finiteBound (oddCatalogue a) q hq

theorem parityDensity (b : Nat) (hb : b > 0)
    (a : OddRows (21*b) I f g h) :
    3^b * I.length < 3 * 2^(21*b) :=
  density b hb (oddCatalogue a)

/-!
## Exercises

*Exercise 24.1.* Give an integer upper bound from Theorem 24.1 at length twenty-one. Compare it with the number of available first proposals. Does the word counting estimate alone provide an allocation of that size?

*Hint.* Keep $`4^7` on the left until the last integer division.

*Solution 24.1.* At $`d=7` the block inequality is $`16384m\leq 31381059609`. Hence $`m\leq 1915347`. The first proposal has $`2^{21}=2097152` possibilities by the count of binary words, and the obtained upper bound is smaller. This is an exclusion argument. We have supplied no catalogue meeting the upper bound.

*Lean.* lengthTwentyOne.
-/

theorem lengthTwentyOne (a : Induced (parts 21) I f g h) :
    I.length ≤ 1915347 ∧ 1915347 < (words 21).length := by
  have e : I.length * 16384 ≤ 31381059609 :=
    blockBound 7 a
  rw [cubeCount]
  exact ⟨by omega,by decide⟩

/-!
*Exercise 24.2.* Apply the three-colored estimate to an odd-sum catalogue at length $`3d` where every proposal in every row has exactly $`d` ones. State all assumptions needed on the words and indices. Where is the balance condition used?

*Hint.* Check the hypotheses on each row before examining the conclusion for mixed triples.

*Solution 24.2.* Take a list of distinct indices. Require first words of length $`3d` and require odd acceptance exactly on constant triples of indices. On each row suppose all three weights equal $`d`. Their sum is $`3d`, verifying the matched-row condition. This is the sole use of balance. Exercise 22.3 and the block estimate give $`4^dm\leq 3\cdot27^d`. As in that exercise, the lengths of the other two proposals are tested by the simultaneous scan itself.

*Lean.* balanced.
-/

theorem balanced (d : Nat) (hd : I.Nodup)
    (w : ∀ i ∈ I, (f i).length = 3*d ∧
      weight (f i) = d ∧ weight (g i) = d ∧
      weight (h i) = d)
    (e : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I,
      scan oddSum (f i) (g j) (h k) = true ↔
      i = j ∧ j = k) :
    I.length * 4^d ≤ 3 * 27^d := by
  apply blockBound d (f := f) (g := g) (h := h)
  apply oddCatalogue
  refine ⟨hd,?_,e⟩
  intro i hi
  obtain ⟨u,a,b,c⟩ := w i hi
  exact ⟨u,by omega⟩

/-!
*Exercise 24.3.* Compare the numerical right sides obtained at length $`3d` from $`q=2` and $`q=3` after dividing out the respective powers on the left. Avoid rounding to integers. Is the heavier zero credit necessarily preferable?

*Hint.* Cross multiply before comparing the two bases.

*Solution 24.3.* Ignoring the common factor of three, the first ratio is $`27^d/4^d` and the second is $`64^d/9^d`. Their denominators are positive. Since $`27\cdot9=243` and $`64\cdot4=256`, raising to any positive $`d` gives a strict inequality in favor of the first bound. Thus rewarding zeros more heavily need not help. The comparison is between two estimates and makes no assertion about an optimal choice among all weights.

*Lean.* threeCredit, compareCredits.
-/

theorem threeCredit (d : Nat)
    (a : Induced (parts (3*d)) I f g h) :
    I.length * 9^d ≤ 3 * 64^d := by
  have x := finiteBound a 3 (by decide)
  have u : 3*d - 3*d/3 = 2*d := by omega
  rw [u, Nat.pow_mul, Nat.pow_mul] at x
  exact x

theorem compareCredits (d : Nat) (hd : 0 < d) :
    27^d * 9^d < 64^d * 4^d := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hd)

/-!
*Exercise 24.4.* Does an odd-sum catalogue necessarily provide an induced matching for the partition table on the same words, if the matched-row weight condition is dropped? Construct a counterexample with two distinct indices. Distinguish a failure of the reduction from a failure of the numerical bound.

*Hint.* Keep the first two positions of Exercise 22.1. Add a position claimed by everyone.

*Solution 24.4.* Append a one to all six proposals used in that exercise. The rows are now

$$`(101,011,001),\qquad (001,101,011).`

Every selection has final sum three, which is odd. The first two sums pass the parity test precisely on the two constant choices of row, as the eight direct evaluations confirm. Neither row passes the exact partition test because of the last position. In particular the constant selection of the first row fails, so the required induced matching on these words is absent.

The example refutes an attempted inference about supports. The number of rows still meets the block estimate at $`d=1`, since two times four is less than three times twenty-seven. A proof for general odd-sum catalogues would need another way of controlling their size.

*Lean.* parityGap.
-/

theorem parityGap :
    let f := fun i => firstBid i ++ [true]
    let g := fun i => nextBid i ++ [true]
    let h := fun i => lastBid i ++ [true]
    (∀ i j k, scan oddSum (f i) (g j) (h k) = true ↔
      i = j ∧ j = k) ∧
    (∀ i, scan once (f i) (g i) (h i) = false) ∧
    ¬ Induced (parts 3) [false,true] f g h ∧
    2 * 4 < 3 * 27 := by
  dsimp only
  refine ⟨?_,?_,?_,by decide⟩
  · intro i j k
    cases i <;> cases j <;> cases k <;> decide
  · intro i
    cases i <;> decide
  · intro e
    have a : false ∈ [false,true] := by decide
    have b := (e.2 false a false a false a).mpr ⟨rfl,rfl⟩
    rw [pull, partTest] at b
    exact (by decide : ¬ scan once [true,false,true]
      [false,true,true] [false,false,true] = true) b.2

end A28.Slice

/-!
# 25. A certificate that survives a change of format
-/

namespace A28.Curve

/-!
Suppose someone hands you decompositions at a string of parameter values. You need a decomposition at zero. Evaluating the factors there may be impossible because they contain divisions by the parameter. Could one combine the sampled tensors instead? What would that cost in pure terms? This part develops a finite answer and applies it to powers of a tensor for which exact and limiting representations behave differently.

We will have two kinds of data throughout. The first is a rank certificate at an individual point. The second is a description of how the entries of the whole array depend on a parameter. The distinction is deliberate. The rank certificate can change with the point in an entirely unstructured fashion. We shall need a regularity condition only on the entries.

## Cost indexed by a natural number

To accommodate changing formats use a type $`I` as the common index set of three modes. In this part a cube $`T` is a function $`I^3\to\mathbb Q`. Its modes are ordered and its entries need not be symmetric. Most examples will have two choices per mode or a finite word of such choices. Define $`[a,b,c]` by the entry $`a_i b_j c_k`. Use pointwise addition and scalar multiplication.

Write $`C_r(T)` for the following recursive predicate. At zero require equality with the zero array. At $`r+1` require a pure term and an array satisfying $`C_r` whose sum, with the pure term first, equals $`T`. Zero factors are allowed. This presentation makes a certificate a sequence of choices. One can read a proof at a successor as instructions for peeling off a single term.
-/

variable {I J : Type}

abbrev Cube (I : Type) := I → I → I → Rat

def emptyCube : Cube I := fun _ _ _ => 0

def atom (a b c : I → Rat) : Cube I :=
  fun i j k => a i * b j * c k

def plus (x y : Cube I) : Cube I :=
  fun i j k => x i j k + y i j k

def times (s : Rat) (x : Cube I) : Cube I :=
  fun i j k => s * x i j k

def Cost : Nat → Cube I → Prop
  | 0, x => x = emptyCube
  | n+1, x =>
    ∃ a b c t, Cost n t ∧ x = plus (atom a b c) t

/-!
*Lemma 25.1.* A cube has cost one exactly when it can be written as a single pure term. A certificate of cost $`n` is also a certificate of cost $`m` whenever $`n\le m`.

*Proof.* For the first assertion remove the zero remainder in the definition, or insert it. To raise the cost by one prepend a term with zero first factor. Iterate this operation along the proof of the inequality. Thus the cost notation is an upper bound and a failed test at a lower budget can have mathematical content even without defining a minimum.

*Lean.* rightZero, atomCost, costOne, padCost.
-/

theorem rightZero (x : Cube I) :
    plus x emptyCube = x := by
  funext i j k
  exact Rat.add_zero _

theorem atomCost (a b c : I → Rat) :
    Cost 1 (atom a b c) :=
  ⟨a,b,c,emptyCube,rfl,(rightZero _).symm⟩

theorem costOne (x : Cube I) :
    Cost 1 x ↔ ∃ a b c, x = atom a b c := by
  constructor
  · rintro ⟨a,b,c,t,h,e⟩
    change t = emptyCube at h
    exact ⟨a,b,c,by rw [e,h,rightZero]⟩
  · rintro ⟨a,b,c,rfl⟩
    exact atomCost _ _ _

theorem padCost {n m : Nat} {x : Cube I} (h : Cost n x)
    (e : n ≤ m) : Cost m x := by
  induction e with
  | refl => exact h
  | step _ ih =>
    let z : I → Rat := fun _ => 0
    refine ⟨z,z,z,x,ih,?_⟩
    funext i j k
    simp only [plus,atom,z]
    grind

/-!
## Accounting for cancellation

*Theorem 25.2.* Addition of arrays adds certificate budgets. Multiplication by any rational preserves a budget. In symbols,

$$`C_m(X),\ C_n(Y)\quad\Longrightarrow\quad C_{m+n}(X+Y),\quad C_m(sX).`

*Proof.* Induct on the first certificate. A zero array is neutral for addition. Otherwise keep its first pure term and append the second certificate recursively to the remainder. Reassociation at each entry verifies the result. For scaling, multiply the first factor of each pure term by $`s` and scale the remainder recursively. The zero case and the induction step use the corresponding identities of rational arithmetic.

These rules intentionally do not attempt to detect cancellation. In Chapter 32 we will apply them after an interpolation identity has produced many terms with signs. An upper bound obtained by retaining them all is useful even when the true optimum is unknown.

*Lean.* addCost, scaleCost.
-/

theorem addCost {m n : Nat} {x y : Cube I}
    (h : Cost m x) (g : Cost n y) :
    Cost (m+n) (plus x y) := by
  induction m generalizing x with
  | zero =>
    change x = emptyCube at h
    have e : plus x y = y := by
      rw [h]
      funext i j k
      exact Rat.zero_add _
    rwa [e,Nat.zero_add]
  | succ m ih =>
    obtain ⟨a,b,c,t,ht,rfl⟩ := h
    rw [Nat.succ_add]
    refine ⟨a,b,c,plus t y,ih ht,?_⟩
    funext i j k
    simp only [plus]
    grind

theorem scaleCost {n : Nat} {x : Cube I}
    (s : Rat) (h : Cost n x) : Cost n (times s x) := by
  induction n generalizing x with
  | zero =>
    change x = emptyCube at h
    rw [h]
    change times s emptyCube = (emptyCube : Cube I)
    funext i j k
    simp [times,emptyCube]
  | succ n ih =>
    obtain ⟨a,b,c,t,ht,rfl⟩ := h
    refine ⟨fun i => s*a i,b,c,times s t,ih ht,?_⟩
    funext i j k
    simp only [times,plus,atom]
    grind

/-!
## Coordinates at a point

The formal equalities are equalities of functions. Extensionality lets us reduce them to one scalar equation for each triple. When the index is Boolean there are eight such equations. For a power we shall instead expose one leading coordinate in each mode. This change in scale is one reason to keep the type parameter free in the budget rules.

*Figure 25. A recursive certificate.*

Two terms have been exposed. The remaining tensor still needs a certificate at the reduced budget. Cost counts the terms, including any zero terms used for padding.

## Exercises

*Exercise 25.1.* Show that a single nonzero entry rules out the zero budget. Apply the test to a pure term with a specified nonzero product of three coordinates.

*Hint.* Evaluate a proposed equality with the zero cube.

*Solution 25.1.* Equality with the zero function forces the indicated entry to vanish. For a pure term that entry is the indicated product, so the zero budget is impossible and Lemma 25.1 supplies budget one.

*Lean.* visible, atomExact.
-/

theorem visible {x : Cube I} {i j k : I}
    (h : x i j k ≠ 0) : ¬ Cost 0 x := by
  intro e
  change x = emptyCube at e
  apply h
  rw [e]
  rfl

theorem atomExact (a b c : I → Rat) (i j k : I)
    (h : a i * b j * c k ≠ 0) :
    Cost 1 (atom a b c) ∧ ¬ Cost 0 (atom a b c) :=
  ⟨atomCost a b c, visible (i:=i) (j:=j) (k:=k) h⟩

/-!
*Exercise 25.2.* Can scaling by a nonzero rational destroy the failure of a fixed budget?

*Hint.* Multiply a purported certificate by the reciprocal.

*Solution 25.2.* Apply Theorem 25.2 to the scaled tensor with multiplier $`1/s`. Reassociate its entries and cancel $`s`. This recovers the original budget and proves one direction. The other is ordinary scaling. Negating the equivalence answers the question.

*Lean.* scaleIff.
-/

theorem scaleIff (x : Cube I) (n : Nat)
    (s : Rat) (hs : s ≠ 0) :
    Cost n (times s x) ↔ Cost n x := by
  refine ⟨fun h => ?_,scaleCost s⟩
  have e : times (1/s) (times s x) = x := by
    funext i j k
    change 1/s * (s * x i j k) = _
    rw [← Rat.mul_assoc,Rat.div_mul_cancel hs]
    grind
  exact e ▸ scaleCost (1/s) h

/-!
# 26. A pencil with only one singular direction

Consider three observers. Each sees one of two symbols, zero or one. Give weight one to the joint outcomes in which exactly one observer sees a one, and weight zero to every other outcome. We call the resulting cube $`W`, using the convention of the literature on the three-party W state \[D-W\]. We work with the unnormalized, rational array. What is the smallest number of products of three local functions whose sum is this table?

The support gives a natural starting point but is a treacherous guide to optimality. Negative coefficients permit a product to contribute even at entries where the total is zero. We shall force a contradiction by examining all the entries of a two-dimensional slice at once.

## The two faces

Let $`e` and $`f` be the indicators of zero and one. Write $`A=T_{0,:,:}` and $`B=T_{1,:,:}` for the two matrices obtained by fixing the first index. The matrix pencil consists of $`uA+vB` for scalar parameters $`u,v`. A singular direction is a nonzero pair giving determinant zero, with proportional pairs identified. We work with the coefficients directly, without implementing projective space.
-/

def e (i : Bool) : Rat := if i then 0 else 1
def f (i : Bool) : Rat := if i then 1 else 0

def wCube : Cube Bool :=
  plus (atom f e e) (plus (atom e f e) (atom e e f))

abbrev Face := Bool → Bool → Rat

def pencil (x : Cube Bool) (u v : Rat) : Face :=
  fun j k => u*x false j k + v*x true j k

def det (m : Face) :=
  m false false * m true true - m false true * m true false

/-!
*Proposition 26.1.* The cube $`W` has a certificate of cost three. Its faces in order are

$$`A=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad B=\begin{pmatrix}1&0\\0&0\end{pmatrix}.`

The determinant of $`uA+vB` is $`-u^2`, zero exactly when $`u=0`.

*Proof.* Use $`[f,e,e]+[e,f,e]+[e,e,f]` as the certificate. Evaluating the eight entries gives the displayed faces. The diagonal product of the pencil vanishes and the off-diagonal product is $`u^2`. A square in the rational field vanishes only at zero.

*Lean.* threeTerms, faces, wDet, singular.
-/

theorem threeTerms : Cost 3 wCube :=
  addCost (atomCost f e e)
    (addCost (atomCost e f e) (atomCost e e f))

theorem faces :
    wCube false false false = 0 ∧
    wCube false false true = 1 ∧
    wCube false true false = 1 ∧
    wCube false true true = 0 ∧
    wCube true false false = 1 ∧
    wCube true false true = 0 ∧
    wCube true true false = 0 ∧
    wCube true true true = 0 := by
  decide +kernel

theorem wDet (u v : Rat) :
    det (pencil wCube u v) = -(u*u) := by
  obtain ⟨h,i,j,k,l,m,n,o⟩ := faces
  simp only [det,pencil,h,i,j,k,l,m,n,o]
  grind

theorem singular (u v : Rat) :
    det (pencil wCube u v) = 0 ↔ u = 0 := by
  rw [wDet]
  grind

/-!
## Killing one summand

Suppose $`T=[a,b,c]+[d,g,h]`. To erase the first summand from the pencil, use $`(u,v)=(a_1,-a_0)`. This choice is meaningful even when the first vector vanishes. The proof will not need to divide by any component of $`a`.

*Lemma 26.2.* In any such two-term presentation the pencil at $`(a_1,-a_0)` has determinant zero.

*Proof.* At every position $`(j,k)` expand both faces. The first contribution contains the scalar $`a_1 a_0-a_0 a_1`. It disappears. What remains is $`(a_1 d_0-a_0 d_1)g_j h_k`. In the determinant of this matrix both products agree by commutativity. No linear independence of the proposed factors was used.

*Lean.* outerDet, annihilate.
-/

theorem outerDet (s : Rat) (g h : Bool → Rat) :
    det (fun j k => s*g j*h k) = 0 := by
  unfold det
  grind

theorem annihilate (a b c d g h : Bool → Rat) :
    det (pencil (plus (atom a b c) (atom d g h))
      (a true) (-(a false))) = 0 := by
  have m : pencil (plus (atom a b c) (atom d g h))
      (a true) (-(a false)) =
      fun j k =>
        (a true*d false-a false*d true)*g j*h k := by
    funext j k
    simp only [pencil,plus,atom]
    grind
  rw [m]
  exact outerDet _ _ _

/-!
*Theorem 26.3.* The exact rational rank of $`W` is three.

*Proof.* If a budget of two sufficed, write the second certificate as a pure term using Lemma 25.1. Lemma 26.2 and the singularity criterion imply $`a_1=0`. Swap the two summands and obtain $`d_1=0`. Then both contributions vanish throughout the second face. But the entry at $`(1,0,0)` is one. This rules out cost two, including every smaller budget by padding. The upper bound is Proposition 26.1.

*Lean.* forcedZero, swapTerms, noTwo, exactW.
-/

theorem forcedZero {a b c d g h : Bool → Rat}
    (q : wCube = plus (atom a b c) (atom d g h)) :
    a true = 0 := by
  apply (singular _ (-(a false))).mp
  rw [q]
  exact annihilate _ _ _ _ _ _

theorem swapTerms (x y : Cube I) : plus x y = plus y x := by
  funext i j k
  exact Rat.add_comm _ _

theorem noTwo : ¬ Cost 2 wCube := by
  rintro ⟨a,b,c,t,ht,q⟩
  obtain ⟨d,g,h,rfl⟩ := (costOne t).mp ht
  have ha := forcedZero q
  have hd := forcedZero (q.trans (swapTerms _ _))
  have z := faces.2.2.2.2.1
  rw [q] at z
  simp only [plus,atom,ha,hd] at z
  grind

theorem exactW :
    Cost 3 wCube ∧ ∀ n < 3, ¬ Cost n wCube := by
  refine ⟨threeTerms,?_⟩
  intro n hn h
  exact noTwo (padCost h (by omega))

/-!
*Figure 26. The two faces of the W tensor.*

Fix the first coordinate. Reading each matrix by rows gives the eight entries checked in Proposition 26.1. Compare the two diagonal products before forming a pencil.

## Exercises

*Exercise 26.1.* What happens to the determinant test on the two-term cube $`[e,e,e]+[f,f,f]`? Identify all singular coefficients.

*Hint.* Its faces are diagonal.

*Solution 26.1.* The pencil is diagonal with entries $`u,v`. The determinant is $`uv`, so the singular coefficients form the union of the two coordinate axes. In contrast to $`W`, there are two possible projective directions.

*Lean.* diagonalPencil.
-/

def twoPeaks := plus (atom e e e) (atom f f f)

theorem diagonalPencil (u v : Rat) :
    det (pencil twoPeaks u v) = u*v ∧
    (det (pencil twoPeaks u v) = 0 ↔ u = 0 ∨ v = 0) := by
  simp [det,pencil,twoPeaks,plus,atom,e,f]
  grind

/-!
*Exercise 26.2.* Prove exact rank two for that example without using a projective classification.

*Hint.* Test just one pencil member.

*Solution 26.2.* Addition supplies a two-term certificate. A single term has singular pencil at $`(1,1)` because its two faces use the same last two factors. Exercise 26.1 gives determinant one there. Padding excludes a smaller budget as well.

*Lean.* oneDet, peaksExact.
-/

theorem oneDet {x : Cube Bool} (h : Cost 1 x) (u v : Rat) :
    det (pencil x u v) = 0 := by
  obtain ⟨a,b,c,rfl⟩ := (costOne x).mp h
  have q : pencil (atom a b c) u v =
      fun j k => (u*a false+v*a true)*b j*c k := by
    funext j k
    simp only [pencil,atom]
    grind
  rw [q]
  exact outerDet _ _ _

theorem peaksExact :
    Cost 2 twoPeaks ∧ ¬ Cost 1 twoPeaks := by
  refine ⟨addCost (atomCost e e e) (atomCost f f f),?_⟩
  intro h
  have z := oneDet h 1 1
  rw [(diagonalPencil 1 1).1] at z
  grind

/-!
# 27. Approximations without an optimum

For $`W` the distance to the set of cubes of cost two poses a puzzle. The last chapter excluded exact agreement. Would a request for an approximation of minimum error be better behaved? This is a small rational instance of the phenomenon studied over the reals by de Silva and Lim \[D-Limit\].

We will give an answer using inequalities of rational numbers alone. Every tolerance, entry, coefficient and test point in the proof is rational. No assumption of a complete metric space or existence of a minimizing sequence will be needed.

## A symmetric secant

For a rational parameter $`t` let $`b(t)=e+tf`. Look at the pure cube $`B(t)=[b(t),b(t),b(t)]` and the distinguished cube $`E=[f,f,f]`. Write $`P(s)=W+sE`. The distinction between $`s` and $`t` will let us count degrees accurately when taking powers. The word secant refers here to a difference between two points on the pure curve.
-/

def ray (t : Rat) (i : Bool) := e i + t*f i

def point (t : Rat) := atom (ray t) (ray t) (ray t)

def lastCorner := atom f f f

def path (s : Rat) := plus wCube (times s lastCorner)

/-!
*Theorem 27.1.* For every rational $`t` the following identity holds.

$$`B(t)-B(-t)=2t\,P(t^2).`

Consequently $`C_2(P(t^2))` holds for every nonzero rational $`t`.

*Proof.* An entry with no ones is constant. An entry with one one is $`t`, one with two ones is $`t^2`, and the remaining entry is $`t^3`. Subtract the entries at the two opposite parameters. The even powers disappear. The linear terms give $`2t W` and the cubic term gives $`2t^3 E`. For $`t\ne0` the difference has budget two by addition and scaling. Cancel the nonzero multiplier in the cost predicate.

*Lean.* secant, twoNearby.
-/

theorem secant (t : Rat) :
    plus (point t) (times (-1) (point (-t))) =
      times (2*t) (path (t*t)) := by
  funext i j k
  cases i <;> cases j <;> cases k <;>
    simp [plus,point,atom,ray,e,f,times,path,
      wCube,lastCorner] <;> grind

theorem twoNearby (t : Rat) (ht : t ≠ 0) :
    Cost 2 (path (t*t)) := by
  apply (scaleIff _ _ (2*t) (by grind)).mp
  rw [← secant]
  exact addCost (atomCost _ _ _)
    (scaleCost (-1) (atomCost _ _ _))

/-!
## A tolerance test

Measure error by the least uniform bound on the absolute entry errors. We phrase the comparison without constructing a maximum. Let $`U(X,d)` require the two inequalities $`W_{ijk}-d\le X_{ijk}\le W_{ijk}+d` at every entry. Call $`(X,d)` feasible when $`X` has budget two, $`d` is nonnegative and $`U(X,d)` holds. A best pair must be feasible and have a bound no greater than that of any other feasible pair.

This is the epigraph formulation of the approximation task. It makes room for a reported bound that overestimates the error. Our contradiction will exclude even an optimal pair in that formulation.
-/

def Within (x : Cube Bool) (d : Rat) :=
  ∀ i j k, wCube i j k - d ≤ x i j k ∧
    x i j k ≤ wCube i j k + d

def Feasible (x : Cube Bool) (d : Rat) :=
  Cost 2 x ∧ 0 ≤ d ∧ Within x d

def Best (x : Cube Bool) (d : Rat) :=
  Feasible x d ∧ ∀ y r, Feasible y r → d ≤ r

/-!
*Proposition 27.2.* For every positive tolerance $`\epsilon` there is a feasible pair with bound strictly below $`\epsilon`.

*Proof.* For nonnegative $`s` the only changed entry of $`P(s)` increases by $`s`. Use $`d=t^2`. If $`\epsilon\le1` choose $`t=\epsilon/2`, otherwise choose $`t=1/2`. In each case $`0<t\le1` and $`t<\epsilon`. Multiplying $`t\le1` by $`t` gives $`d\le t`. Theorem 27.1 certifies the cost.

*Lean.* closePath, smallSquare, arbitrarilyClose.
-/

theorem closePath (s : Rat) (hs : 0 ≤ s) :
    Within (path s) s := by
  intro i j k
  cases i <;> cases j <;> cases k <;>
    simp only [path,plus,times,lastCorner,atom,f] <;>
    grind

theorem smallSquare (d : Rat) (h : 0 < d) :
    ∃ t : Rat, 0 < t ∧ t*t < d := by
  suffices ∃ t : Rat, 0 < t ∧ t ≤ 1 ∧ t < d by
    obtain ⟨t,ht,u,v⟩ := this
    have a := Rat.mul_le_mul_of_nonneg_left u
      (Rat.le_of_lt ht)
    exact ⟨t,ht,by grind⟩
  have b : (1/2 : Rat)*2 = 1 := by decide +kernel
  by_cases hd : d ≤ 1
  · exact ⟨d*(1/2),by grind⟩
  · exact ⟨1/2,by grind⟩

theorem arbitrarilyClose (d : Rat) (h : 0 < d) :
    ∃ y r, Feasible y r ∧ r < d := by
  obtain ⟨t,ht,a⟩ := smallSquare d h
  have z := Rat.le_of_lt ht
  have b := Rat.mul_nonneg z z
  exact ⟨path (t*t),t*t,
    ⟨twoNearby t (by grind),b,closePath _ b⟩,a⟩

/-!
*Theorem 27.3.* No best pair exists.

*Proof.* A zero error bound forces entrywise equality with $`W`, ruled out by Theorem 26.3. Any feasible bound must therefore be positive. Proposition 27.2 supplies a strictly smaller one, contradicting optimality.

*Lean.* zeroDistance, noBest.
-/

theorem zeroDistance {x : Cube Bool} (h : Within x 0) :
    x = wCube := by
  funext i j k
  have a := h i j k
  grind

theorem noBest (x : Cube Bool) (d : Rat) :
    ¬ Best x d := by
  rintro ⟨⟨c,s,h⟩,m⟩
  have hd : d ≠ 0 := by
    intro hd
    subst d
    rw [zeroDistance h] at c
    exact noTwo c
  obtain ⟨y,r,p,g⟩ := arbitrarilyClose d (by grind)
  have a := m y r p
  grind

/-!
*Figure 27. Approach to the missing point.*

The curve is the bound $`d=t^2` for the symmetric secant construction. The open circle marks the missing parameter where the budget-two certificate fails.

## Exercises

*Exercise 27.1.* Can the error bound $`s` in the proof of Proposition 27.2 be improved for the same candidate $`P(s)` with $`s\ge0`?

*Hint.* Inspect the all-one corner.

*Solution 27.1.* The upper inequality there reads $`W_{111}+s\le W_{111}+d`, so $`s\le d`. The proof needs no sign condition to deduce this necessary inequality.

*Lean.* cornerBound.
-/

theorem cornerBound {s d : Rat} (h : Within (path s) d) :
    s ≤ d := by
  have a := (h true true true).2
  simp [path,plus,times,lastCorner,atom,f] at a
  grind

/-!
*Exercise 27.2.* Are the two-term certificates on the punctured path ever reducible to cost one?

*Hint.* One face is unchanged.

*Solution 27.2.* At pencil coefficients $`(1,0)` the matrix remains the first face of $`W` for every $`s`. Its determinant is $`-1`. Lemma 25.1 and the single-term pencil calculation exclude cost one. This obstruction even applies at parameters for which we have supplied no upper bound of two.

*Lean.* firstFace, pathNotOne.
-/

theorem firstFace (s : Rat) :
    det (pencil (path s) 1 0) = -1 := by
  simp [det,pencil,path,plus,times,wCube,lastCorner,
    atom,e,f]
  grind

theorem pathNotOne (s : Rat) : ¬ Cost 1 (path s) := by
  intro h
  have z := oneDet h 1 0
  rw [firstFace] at z
  grind

/-!
# 28. Degree by divided differences

In the last chapter a simple formula produced a family of nearby cubes. We next need to detect when a polynomial identity true at the sampled points must persist at an unsampled point. Later we will need actual linear coefficients for reconstructing that point. It is worth designing a notion of degree that serves both tasks.

## Division with a specified remainder

For a function $`p:\mathbb Q\to\mathbb Q` define $`D_0(p)` to mean that its values are constant. Inductively $`D_{d+1}(p)` means that for every center $`a` there is a function $`q` with $`D_d(q)` satisfying

$$`p(x)=p(a)+(x-a)q(x)`

for every $`x`. The witness $`q` may depend on $`a`. We never ask a program to divide by $`x-a` at $`x=a`. The equality itself is the certificate.

We use $`D_d` as a degree bound throughout the rest of the book. The closure rules below let us verify it from formulas. A translation to another library's representation by lists of coefficients is unnecessary for the results that follow.
-/

def Degree : Nat → (Rat → Rat) → Prop
  | 0, p => ∀ x y, p x = p y
  | d+1, p => ∀ a, ∃ q, Degree d q ∧
      ∀ x, p x = p a + (x-a)*q x

/-!
*Lemma 28.1.* Constants satisfy every degree bound. The bounds are nested. At any given bound, addition and rational scaling preserve it.

*Proof.* A constant has zero divided difference at every center, so induction proves the first statement. To raise a bound by one, in the constant case choose the zero difference. In the successor case use the same difference at each center, raising its bound by the induction hypothesis. Iterate to achieve any larger bound.

For addition use induction on the common bound. The sum of constants is constant. At a successor, add the two difference witnesses for the same center. The induction hypothesis bounds the sum, and addition of the two division identities gives the required identity. For a scalar multiple apply the same argument with the scaled witness.

*Lean.* degConst, degStep, degLift, degAdd, degScale.
-/

theorem degConst (d : Nat) (c : Rat) :
    Degree d (fun _ => c) := by
  induction d generalizing c with
  | zero => intro x y; rfl
  | succ d ih =>
    intro a
    exact ⟨_,ih 0,fun x => by grind⟩

theorem degStep {d : Nat} {p : Rat → Rat}
    (h : Degree d p) : Degree (d+1) p := by
  induction d generalizing p with
  | zero =>
    intro a
    refine ⟨_,degConst 0 0,?_⟩
    intro x
    have u := h x a
    grind
  | succ d ih =>
    intro a
    obtain ⟨q,hq,g⟩ := h a
    exact ⟨q,ih hq,g⟩

theorem degLift {m n : Nat} {p : Rat → Rat}
    (h : Degree m p) (u : m ≤ n) : Degree n p := by
  induction u with
  | refl => exact h
  | step _ ih => exact degStep ih

theorem degAdd {d : Nat} {p r : Rat → Rat}
    (h : Degree d p) (g : Degree d r) :
    Degree d (fun x => p x + r x) := by
  induction d generalizing p r with
  | zero =>
    intro x y
    dsimp only
    rw [h x y,g x y]
  | succ d ih =>
    intro a
    obtain ⟨s,hs,u⟩ := h a
    obtain ⟨t,ht,v⟩ := g a
    refine ⟨_,ih hs ht,?_⟩
    intro x
    have b := u x
    have c := v x
    grind

theorem degScale {d : Nat} {p : Rat → Rat}
    (h : Degree d p) (c : Rat) :
    Degree d (fun x => c*p x) := by
  induction d generalizing p with
  | zero =>
    intro x y
    dsimp only
    rw [h x y]
  | succ d ih =>
    intro a
    obtain ⟨s,hs,u⟩ := h a
    refine ⟨_,ih hs,?_⟩
    intro x
    dsimp only
    rw [u x]
    grind

/-!
## A product rule with two centers of evaluation

The formula for the difference of a product has a small asymmetry. One term uses the complete second factor at $`x`, while the other needs only the first factor evaluated at the center. Exploiting that asymmetry allows an induction on the first bound alone.

*Theorem 28.2.* If $`D_m(p)` and $`D_n(r)`, then $`D_{m+n}(pr)`.

*Proof.* For a constant $`p` scale $`r` by $`p(0)`. For the induction step let the bounds be $`m+1` and $`n`. When $`n=0` exchange the roles in the constant argument. Otherwise choose differences $`s,t` for $`p,r` at $`a`. A witness for the product is

$$`q(x)=s(x)r(x)+p(a)t(x).`

Indeed subtract $`p(a)r(a)` by inserting $`p(a)r(x)` as the intermediate product. Factor out $`x-a` in each difference. The first term in $`q` has bound $`m+n` by induction. The second has bound $`n-1`, which can be raised to $`m+n`. Add and use the successor definition.

*Lean.* degMul.
-/

theorem degMul {m n : Nat} {p r : Rat → Rat}
    (h : Degree m p) (g : Degree n r) :
    Degree (m+n) (fun x => p x*r x) := by
  induction m generalizing p n r with
  | zero =>
    have u : p = fun _ => p 0 := funext (fun x => h x 0)
    rw [Nat.zero_add,u]
    exact degScale g _
  | succ m ih =>
    cases n with
    | zero =>
      have u : (fun x => p x*r x) =
          (fun x => r 0*p x) := by
        funext x
        rw [g x 0,Rat.mul_comm]
      rw [u]
      exact degScale h _
    | succ n =>
      rw [Nat.succ_add]
      intro a
      obtain ⟨s,hs,u⟩ := h a
      obtain ⟨t,ht,v⟩ := g a
      have b := ih hs g
      have c := degLift (degScale ht (p a))
        (show n ≤ m+(n+1) by omega)
      refine ⟨_,degAdd b c,?_⟩
      intro x
      have j := u x
      have k := v x
      grind

/-!
## Exercises

*Exercise 28.1.* Verify the bound one directly for $`p(x)=u+xv`, and obtain a bound two for $`p(x^2)`.

*Hint.* Use a constant divided difference first. For the second function try a witness depending on both the argument and the center.

*Solution 28.1.* The first difference is $`v`. For the second use $`(a+x)v`, an affine function of $`x`. Its bound is one by the first calculation with constant term $`av`. Expansion proves the division identity for every center, including zero.

*Lean.* degLine, degEven.
-/

theorem degLine (u v : Rat) :
    Degree 1 (fun x => u+x*v) := by
  intro a
  exact ⟨_,degConst 0 v,fun x => by grind⟩

theorem degEven (u v : Rat) :
    Degree 2 (fun x => u+x*x*v) := by
  intro a
  exact ⟨_,degLine (a*v) v,fun x => by grind⟩

/-!
*Exercise 28.2.* Show that the degree-one estimate for an affine function with nonzero slope cannot be reduced to zero.

*Hint.* Use the values at zero and one.

*Solution 28.2.* A degree-zero certificate equates $`u+0v` with $`u+1v`. Cancelling the common term forces $`v=0`, contrary to the hypothesis. The upper bound comes from the preceding exercise.

*Lean.* sharpLine.
-/

theorem sharpLine (u v : Rat) (hv : v ≠ 0) :
    Degree 1 (fun x => u+x*v) ∧
      ¬ Degree 0 (fun x => u+x*v) := by
  refine ⟨degLine _ _,?_⟩
  intro h
  have q := h 0 1
  grind

/-!
# 29. What survives a degeneration?

A polynomial equation can sometimes rule out a rank bound even in the presence of limiting procedures. The pencil argument for $`W` used a statement about directions where a determinant vanishes. Was that statement itself a polynomial equation in the entries? Which part of the lower bound should we expect to persist?

We study a precise version of specialization. The language of secants and their closures in algebraic geometry provides the wider setting \[D-Secant\]. Here the permitted witness is a rational one-parameter family with a finite entrywise degree bound. We call the resulting budget a polynomial degeneration budget. We make no identification of this rational definition with every use of border rank over extension fields.

## Persistence of scalar identities

*Lemma 29.1.* Suppose $`D_d(p)` holds and $`p(x)=0` for every rational $`x>b`. Then $`p` vanishes at every rational argument.

*Proof.* At degree zero compare any argument with $`b+1`. Otherwise divide about $`a=b+1`. Since $`p(a)=0`, the identity is $`p(x)=(x-a)q(x)`. At every $`x>a` the factor $`x-a` is nonzero and $`p(x)` vanishes. The induction hypothesis with threshold $`a` makes $`q` identically zero. Substitute in the identity.

The ability to move the threshold is essential to this version of the induction. It removes the exceptional point $`a` without proving anything about the value of the divided difference there in advance.

*Lean.* vanish.
-/

theorem vanish {p : Rat → Rat} {d : Nat}
    (h : Degree d p) (b : Rat)
    (z : ∀ x, b < x → p x = 0) : ∀ x, p x = 0 := by
  induction d generalizing p b with
  | zero =>
    intro x
    exact (h x (b+1)).trans (z _ (by grind))
  | succ d ih =>
    obtain ⟨q,g,u⟩ := h (b+1)
    have a := z (b+1) (by grind)
    have t : ∀ x, b+1 < x → q x = 0 := by
      intro x hx
      have r := z x (by grind)
      have s := u x
      grind
    intro x
    have v := ih g (b+1) t x
    rw [u x,a,v]
    grind

/-!
## Polynomial degeneration budget

Write $`B_r(X)` if there exist a natural $`d` and a function $`P` from rationals to cubes, such that $`P(0)=X`, all entries have bound $`d`, and $`C_r(P(t))` holds for all nonzero $`t`. Only the array must be regular. Factor vectors in a presentation of $`P(t)` are not part of the degree bound.

The notation is used locally in this part. In particular, a certificate of degeneration is an upper bound with explicit data. Its usefulness for ordinary rank will depend on the size of the entry degree as well as on $`r`.
-/

def Entries (d : Nat) (p : Rat → Cube I) :=
  ∀ i j k, Degree d (fun x => p x i j k)

def Border (n : Nat) (x : Cube I) :=
  ∃ d p, Entries d p ∧ p 0 = x ∧
    ∀ t : Rat, t ≠ 0 → Cost n (p t)

/-!
*Proposition 29.2.* Exact budget $`r` implies degeneration budget $`r`. Degeneration budget zero implies the cube is zero.

*Proof.* For the first assertion take the constant family. For the second, every entry of the witnessing family vanishes at every positive parameter by the zero budget. Apply Lemma 29.1 with threshold zero, then evaluate at the origin.

*Lean.* exactToBorder, borderZero.
-/

theorem exactToBorder {n : Nat} {x : Cube I}
    (h : Cost n x) : Border n x :=
  ⟨0,fun _ => x,fun _ _ _ => degConst _ _,rfl,
    fun _ _ => h⟩

theorem borderZero {x : Cube I} (h : Border 0 x) :
    x = emptyCube := by
  obtain ⟨d,p,hp,rfl,g⟩ := h
  funext i j k
  apply vanish (hp i j k) 0 _ 0
  intro t ht
  have u : p t = emptyCube := g t (by grind)
  rw [u]
  rfl

/-!
## A minor at the special point

*Theorem 29.3.* For any Boolean cube with degeneration budget one, the determinant of the first face vanishes.

*Proof.* Along the family this determinant is a difference of products of pairs of entries. Theorem 28.2 bounds each product by degree $`d+d`. Use scaling by $`-1` and addition to obtain the same bound for the difference. At every positive parameter the single-term obstruction from Exercise 26.2 gives zero for the determinant. Lemma 29.1 gives zero at the origin.

*Lean.* faceDegree, persists.
-/

theorem faceDegree {d : Nat} {p : Rat → Cube Bool}
    (h : Entries d p) :
    Degree (d+d) (fun t => det (p t false)) := by
  have a := degMul (h false false false)
    (h false true true)
  have b := degMul (h false false true)
    (h false true false)
  have c := degAdd a (degScale b (-1))
  have u : (fun t => det (p t false)) =
      (fun t =>
        p t false false false * p t false true true +
        -1*(p t false false true*p t false true false)) := by
    funext t
    unfold det
    grind
  rw [u]
  exact c

theorem persists {x : Cube Bool} (h : Border 1 x) :
    det (x false) = 0 := by
  obtain ⟨d,p,hp,rfl,g⟩ := h
  apply vanish (faceDegree hp) 0 _ 0
  intro t ht
  have q := oneDet (g t (by grind)) 1 0
  have a : pencil (p t) 1 0 = p t false := by
    funext j k
    unfold pencil
    grind
  rwa [a] at q

/-!
*Theorem 29.4.* The least polynomial degeneration budget of $`W` is two, strictly below its exact rank.

*Proof.* Use the family $`P(t^2)` from Chapter 27. Its entries satisfy the bound two of Exercise 28.1. Its value at zero is $`W`, and the punctured family has budget two by Theorem 27.1. At $`W` the first face has determinant $`-1`, excluding budget one by Theorem 29.3. Budget zero would force the zero cube, in conflict with the entry at $`(1,0,0)`. Chapter 26 established the exact-rank assertion.

*Lean.* startPath, borderW.
-/

theorem startPath : path 0 = wCube := by
  funext i j k
  simp only [path,plus,times]
  grind

theorem borderW : Border 2 wCube ∧ ¬ Border 1 wCube ∧
    ¬ Border 0 wCube ∧ ¬ Cost 2 wCube := by
  refine ⟨⟨2,fun t => path (t*t),?_,?_,twoNearby⟩,
    ?_,?_,noTwo⟩
  · intro i j k
    exact degEven _ _
  · change path (0*0) = wCube
    rw [Rat.zero_mul,startPath]
  · intro h
    have a := persists h
    have u := faces
    unfold det at a
    grind
  · intro h
    have a := faces.2.2.2.2.1
    rw [borderZero h] at a
    exact (by decide : (0 : Rat) ≠ 1) a

/-!
*Figure 29. An identity at the special value.*

The dots stand for positive parameters, with the hypothesis imposed on the whole positive ray. The minor is polynomial in the entries. Lemma 29.1 transfers its vanishing to zero.

## Exercises

*Exercise 29.1.* Can the two-peak example in Chapter 26 acquire budget one by degeneration? Its first face alone is singular.

*Hint.* The proposition about the first face does not test every pencil member. Instead add the two faces before testing the determinant.

*Solution 29.1.* Replace the family by the array whose two faces are both the sum of the original faces. The degree bound is preserved by addition. A single term stays a single term by replacing its first factor with the constant sum of its coordinates. Apply Theorem 29.3 to the new array. At the two-peak cube the sum of faces is the identity matrix, giving a contradiction.

*Lean.* combineCost, combineBorder, peaksPersist.
-/

def combine (x : Cube Bool) : Cube Bool :=
  fun _ j k => x false j k + x true j k

theorem combineCost {x : Cube Bool} (h : Cost 1 x) :
    Cost 1 (combine x) := by
  obtain ⟨a,b,c,rfl⟩ := (costOne x).mp h
  apply (costOne _).mpr
  refine ⟨fun _ => a false+a true,b,c,?_⟩
  funext i j k
  simp only [combine,atom]
  grind

theorem combineBorder {x : Cube Bool} (h : Border 1 x) :
    Border 1 (combine x) := by
  obtain ⟨d,p,hp,rfl,g⟩ := h
  exact ⟨d,fun t => combine (p t),
    fun _ j k => degAdd (hp false j k) (hp true j k),
    rfl,fun t ht => combineCost (g t ht)⟩

theorem peaksPersist : ¬ Border 1 twoPeaks := by
  intro h
  have e := persists (combineBorder h)
  exact (by decide +kernel :
    det (combine twoPeaks false) ≠ 0) e

/-!
*Exercise 29.2.* Prove monotonicity in the degeneration budget while retaining the same parameter and degree.

*Hint.* Only the punctured condition mentions the budget.

*Solution 29.2.* Reuse the degree, family and base-point equality. Pad the individual certificates at nonzero arguments using Lemma 25.1.

*Lean.* padBorder.
-/

theorem padBorder {x : Cube I} {m n : Nat}
    (h : Border m x) (e : m ≤ n) : Border n x := by
  obtain ⟨d,p,hp,u,g⟩ := h
  exact ⟨d,p,hp,u,fun t ht => padCost (g t ht) e⟩

/-!
# 30. Powers with the modes grouped

The rank of a tensor product is an ambiguous phrase unless the author has specified the modes. If two cubes are simply juxtaposed, six observers may each choose a local function. If corresponding observers join forces, there are three parties, each handling a pair of indices. A pure term in the second model is allowed to use a function of both indices inside a party. We study this grouped format. For comparisons with the ungrouped product consult \[A-Products\] and \[D-Product\].

## Pairing factors

For cubes $`X` and $`Y` define their grouped product by

$$`(X\boxtimes Y)_{(i,u),(j,v),(k,w)}=X_{ijk}Y_{uvw}.`

The new index type is the product of the old types. The matching order of the two components matters at every mode. This section derives a rule for the recursive certificates of Chapter 25 that we can later use at every interpolation node.
-/

def grouped (x : Cube I) (y : Cube J) : Cube (I × J) :=
  fun i j k => x i.1 j.1 k.1 * y i.2 j.2 k.2

def joinVec (a : I → Rat) (u : J → Rat) (i : I × J) :=
  a i.1 * u i.2

/-!
*Lemma 30.1.* Grouping one pure term with a cube of cost $`n` produces a cube of cost $`n`.

*Proof.* At zero, the second factor is zero. At a successor split off its first term $`[u,v,w]`. Grouping the two pure terms gives the pure term with first factor $`(i,s)\mapsto a_i u_s` and the analogous other two factors. This follows by reordering the six scalars. Distribute the multiplication over the remainder and use the induction hypothesis to finish the certificate.

*Lean.* atomGrouped.
-/

theorem atomGrouped (a b c : I → Rat)
    {y : Cube J} {n : Nat} (h : Cost n y) :
    Cost n (grouped (atom a b c) y) := by
  induction n generalizing y with
  | zero =>
    change y = emptyCube at h
    rw [h]
    change grouped (atom a b c) emptyCube =
      (emptyCube : Cube (I × J))
    funext i j k
    simp [grouped,emptyCube]
  | succ n ih =>
    obtain ⟨u,v,w,t,ht,rfl⟩ := h
    refine ⟨joinVec a u,joinVec b v,joinVec c w,
      grouped (atom a b c) t,ih ht,?_⟩
    funext i j k
    simp only [grouped,atom,plus,joinVec]
    grind

/-!
*Theorem 30.2.* If $`C_m(X)` and $`C_n(Y)`, then $`C_{mn}(X\boxtimes Y)`.

*Proof.* Now induct on the first cost. For the zero cube the product vanishes. Otherwise its head term costs $`n` after grouping by Lemma 30.1. The grouped remainder costs $`mn` if the original remainder costs $`m`. Distribute over the addition, use Theorem 25.2 and identify $`n+mn` with $`(m+1)n`.

*Lean.* groupedCost.
-/

theorem groupedCost {m n : Nat} {x : Cube I} {y : Cube J}
    (h : Cost m x) (g : Cost n y) :
    Cost (m*n) (grouped x y) := by
  induction m generalizing x with
  | zero =>
    change x = emptyCube at h
    rw [h,Nat.zero_mul]
    change grouped emptyCube y =
      (emptyCube : Cube (I × J))
    funext i j k
    simp [grouped,emptyCube]
  | succ m ih =>
    obtain ⟨a,b,c,t,ht,rfl⟩ := h
    have u : grouped (plus (atom a b c) t) y =
        plus (grouped (atom a b c) y) (grouped t y) := by
      funext i j k
      simp only [grouped,plus]
      grind
    rw [u,Nat.succ_mul,Nat.add_comm]
    exact addCost (atomGrouped a b c g) (ih ht)

/-!
## One index for each participant

An address of length zero has just one value. An address of length $`n+1` is a symbol followed by an address of length $`n`. Put the constant one cube on the empty addresses. Define $`X^{[n+1]}=X\boxtimes X^{[n]}`. This format exposes precisely one product factor at the next step. It also records the distinction between an extra mode and a longer address in an existing mode.
-/

def Address (I : Type) : Nat → Type
  | 0 => Unit
  | n+1 => I × Address I n

def power (x : Cube I) : (n : Nat) → Cube (Address I n)
  | 0 => fun _ _ _ => 1
  | n+1 => grouped x (power x n)

/-!
*Theorem 30.3.* A cost $`r` at one copy gives cost $`r^n` at $`n` copies. For a family with entries of degree at most $`d`, the entries of its grouped $`n`th power have degree at most $`dn`.

*Proof.* At zero copies the scalar one is a pure term and a constant polynomial. At the induction step apply Theorem 30.2 to the first copy and the existing power. The new cost is $`r` times the old one. Each scalar entry is a product of a degree-$`d` function and a function of degree at most $`dn`. Apply Theorem 28.2 and commute the summands to get $`d(n+1)`.

One rule multiplies, the other adds. We keep both estimates visible. Their different dependence on $`n` is the reason an inefficient interpolation step may still pay for itself.

*Lean.* powerCost, powerDegree.
-/

theorem powerCost {x : Cube I} {r : Nat}
    (h : Cost r x) (n : Nat) :
    Cost (r^n) (power x n) := by
  induction n with
  | zero =>
    rw [Nat.pow_zero,power]
    apply (costOne _).mpr
    refine ⟨fun _ => 1,fun _ => 1,fun _ => 1,?_⟩
    funext i j k
    simp [atom]
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm,power]
    exact groupedCost h ih

theorem powerDegree {p : Rat → Cube I} {d : Nat}
    (h : Entries d p) (n : Nat) :
    Entries (d*n) (fun t => power (p t) n) := by
  induction n with
  | zero =>
    intro i j k
    exact degConst _ 1
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm (d*n) d]
    intro i j k
    exact degMul (h i.1 j.1 k.1) (ih i.2 j.2 k.2)

/-!
*Figure 30. Six indices, three parties.*

Each output mode carries a pair of indices. Compare the allowed local functions in this format with those in a product that keeps all six indices separate.

## Exercises

*Exercise 30.1.* Show that the polynomial degeneration budget is submultiplicative under taking grouped powers. Supply a bound for the degree of the witness as part of the construction.

*Hint.* Take powers at the same parameter value in every copy.

*Solution 30.1.* Raise the witnessing family to the $`n`th power. Its degree bound is $`dn` by Theorem 30.3, and the base value is the corresponding power of the old base value. At a nonzero parameter take powers of the rank certificate. The new budget is $`r^n`.

*Lean.* borderPower.
-/

theorem borderPower {x : Cube I} {r : Nat}
    (h : Border r x) (n : Nat) :
    Border (r^n) (power x n) := by
  obtain ⟨d,p,hp,rfl,g⟩ := h
  exact ⟨d*n,_,powerDegree hp n,rfl,
    fun t ht => powerCost (g t ht) n⟩

/-!
*Exercise 30.2.* If each of two factors has a specified nonzero entry, prove their grouped product cannot have cost zero.

*Hint.* Pair the witnessing indices.

*Solution 30.2.* The paired entry is the product of the two nonzero scalars. Use the test in Exercise 25.1. No assumption about finite representability of the factors is required.

*Lean.* visiblePair.
-/

theorem visiblePair {x : Cube I} {y : Cube J}
    {i j k : I} {a b c : J}
    (h : x i j k ≠ 0) (g : y a b c ≠ 0) :
    ¬ Cost 0 (grouped x y) := by
  apply visible (i:=(i,a)) (j:=(j,b)) (k:=(k,c))
  change x i j k * y a b c ≠ 0
  grind

/-!
# 31. Interpolation with a common list of nodes

Imagine receiving an array from each of several laboratories. Every laboratory used the same symbolic family and a different rational parameter. The parameter of interest is zero, where a compact representation is unavailable. To reconstruct the missing array, we want a single list of coefficients that acts on every entry. Using unrelated coefficients on different entries could destroy the very pure terms whose cost we are trying to control.

The aim is a version of the interpolation method for degenerations \[A-Products\]. We will also put a restriction on the available sample points. In Chapter 27 the compact formulas were supplied at nonzero squares. No method for extracting square roots of arbitrary rational numbers should be needed.

## A linear functional on samples

A rule is a list of pairs $`(x_i,c_i)` of a node and a coefficient. Let $`L_R(p)=\sum_i c_i p(x_i)`. A rule is exact at degree $`d` when $`L_R(p)=p(0)` for every $`p` satisfying $`D_d`. Even one common rule for scalar functions is enough for our eventual array computation.

Suppose we have an exact rule for degree $`d` and wish to use it on a divided difference about a new node $`a`. At an old node $`x_i` the desired new coefficient is

$$`c_i'=\frac{-a c_i}{x_i-a}.`

Use the notation $`R'` for the list with this coefficient change. No denominators are permitted to vanish.
-/

abbrev RuleList := List (Rat × Rat)

def sample (p : Rat → Rat) : RuleList → Rat
  | [] => 0
  | (x,c) :: r => c*p x + sample p r

def ExactAt (d : Nat) (r : RuleList) :=
  ∀ p, Degree d p → sample p r = p 0

def rebase (a : Rat) (r : RuleList) :=
  r.map (fun z => (z.1,(-a*z.2)/(z.1-a)))

def extend (a : Rat) (r : RuleList) :=
  (a,1-sample (fun _ => 1) (rebase a r)) :: rebase a r

/-!
*Lemma 31.1.* If $`p(x)=p(a)+(x-a)q(x)` at every argument and every old node differs from $`a`, then

$$`L_{R'}(p)=L_{R'}(1)p(a)-aL_R(q).`

*Proof.* At one pair, multiply the divided-difference identity by $`c_i'`. The coefficient of $`q(x_i)` is $`c_i'(x_i-a)=-a c_i`. The other term is $`c_i'p(a)`. Sum these contributions inductively, with the empty rule contributing zero on both sides.

*Lean.* sampleShift.
-/

theorem sampleShift (p q : Rat → Rat) (a : Rat)
    (u : ∀ x, p x = p a + (x-a)*q x)
    (r : RuleList) (h : ∀ z ∈ r, z.1 ≠ a) :
    sample p (rebase a r) =
      sample (fun _ => 1) (rebase a r)*p a -
      a*sample q r := by
  unfold rebase
  induction r with
  | nil => simp only [List.map_nil,sample]; grind
  | cons z r ih =>
    obtain ⟨x,c⟩ := z
    have m : x ≠ a := h (x,c) (by simp)
    have t := ih (fun z hz => h z (by simp [hz]))
    have b : (-a*c)/(x-a)*(x-a) = -a*c :=
      Rat.div_mul_cancel (by grind)
    have k := u x
    simp only [List.map_cons,sample]
    grind

/-!
*Theorem 31.2.* Adjoin the new pair $`(a,1-L_{R'}(1))` to $`R'`. If $`R` is exact at degree $`d` and $`a` is absent from the old nodes, the resulting rule is exact at degree $`d+1`.

*Proof.* Pick the divided-difference witness $`q` at $`a`. The added term and the first term of Lemma 31.1 combine to $`p(a)`. The remaining term is $`-aL_R(q)=-a q(0)` by exactness. Use the defining identity with $`x=0` to obtain $`p(0)`.

*Lean.* exactExtend.
-/

theorem exactExtend {r : RuleList} {d : Nat}
    (h : ExactAt d r) (a : Rat)
    (g : ∀ z ∈ r, z.1 ≠ a) :
    ExactAt (d+1) (extend a r) := by
  intro p hp
  obtain ⟨q,hq,u⟩ := hp a
  rw [extend,sample,sampleShift p q a u r g,h q hq]
  have k := u 0
  grind

/-!
## Asking for admissible nodes

Call a predicate $`S` cofinal if above every rational threshold there is a node satisfying $`S`. The threshold is a useful bookkeeping parameter. It can be raised in the recursive call, so there is no separate search for an unused node when we return.
-/

def Cofinal (s : Rat → Prop) :=
  ∀ b, ∃ x : Rat, b < x ∧ s x

/-!
*Theorem 31.3.* For a cofinal set $`S`, any threshold $`b` and degree $`d`, an exact rule of length $`d+1` exists whose nodes all lie in $`S` above $`b`.

*Proof.* Choose $`a>b` in $`S`. At degree zero use just $`a` with coefficient one. Otherwise apply induction with threshold $`a`. All returned nodes differ from $`a`, so Theorem 31.2 applies. Reweighting preserves the nodes and the list length. Adjoining $`a` preserves admissibility at the original threshold and increases the length by one.

The order of construction is worth observing. We reserve $`a` before asking for a smaller rule. Its coefficient can be determined only after we obtain that rule. The proof below handles both decisions and never enumerates all polynomials.

*Lean.* ruleExists.
-/

theorem ruleExists {s : Rat → Prop} (hs : Cofinal s)
    (b : Rat) (d : Nat) :
    ∃ r : RuleList, r.length = d+1 ∧ ExactAt d r ∧
      ∀ z ∈ r, b < z.1 ∧ s z.1 := by
  induction d generalizing b with
  | zero =>
    obtain ⟨a,h,g⟩ := hs b
    refine ⟨[(a,1)],rfl,?_,?_⟩
    · intro p hp
      have u := hp a 0
      simp only [sample]
      grind
    · simpa using And.intro h g
  | succ d ih =>
    obtain ⟨a,h,g⟩ := hs b
    obtain ⟨r,u,v,w⟩ := ih a
    have ne : ∀ z ∈ r, z.1 ≠ a := by
      intro z hz
      have l := (w z hz).1
      grind
    refine ⟨extend a r,?_,exactExtend v a ne,?_⟩
    · simp [extend,rebase,u]
    · intro z hz
      rcases List.mem_cons.mp hz with e | e
      · subst z
        exact ⟨h,g⟩
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp e
        obtain ⟨i,j⟩ := w y hy
        have k : b < y.1 := by grind
        exact ⟨k,j⟩

/-!
*Figure 31. Recovering a value from two samples.*

The weights in Exercise 31.2 act on the values at one and four. The target at zero lies outside the interval spanned by the two nodes. One weight is negative.

## Exercises

*Exercise 31.1.* Check cofinality for the set of nonzero rational squares.

*Hint.* Try the square of the threshold plus one, with parentheses around the sum.

*Solution 31.1.* For a negative threshold use one. For $`b\ge0` take $`(b+1)^2`. The difference from $`b` is $`b^2+b+1>0`, and the chosen square root is positive.

*Lean.* squareNodes.
-/

def SquareNode (x : Rat) := ∃ t : Rat, t ≠ 0 ∧ x = t*t

theorem squareNodes : Cofinal SquareNode := by
  intro b
  by_cases hb : 0 ≤ b
  · have q := Rat.mul_nonneg hb hb
    exact ⟨(b+1)*(b+1),by grind,b+1,by grind,rfl⟩
  · exact ⟨1,by grind,1,by grind,by grind⟩

/-!
*Exercise 31.2.* Find a rule for degree one at nodes one and four. Verify it for the abstract divided-difference specification.

*Hint.* Start with the constant rule at four.

*Solution 31.2.* At center one the old coefficient becomes $`-1/3`, so the new coefficient is $`4/3`. Extension of the constant rule gives exactness. The test below computes the two rational coefficients as well as proving the universal statement.

*Lean.* linearNodes.
-/

theorem linearNodes : ExactAt 1 [(1,4/3),(4,-1/3)] := by
  have a : ExactAt 0 [(4,1)] := by
    intro p hp
    have h := hp 4 0
    simp only [sample]
    grind
  have b : ∀ z ∈ ([(4,1)] : RuleList), z.1 ≠ 1 := by
    simp
  have u : extend 1 [(4,1)] = [(1,4/3),(4,-1/3)] := by
    decide +kernel
  rw [← u]
  exact exactExtend a 1 b

/-!
# 32. Recovering an exact power

A rule from the preceding chapter reconstructs one scalar. For a tensor it must also give a usable certificate. In this chapter we build that certificate, charge its full cost, and compare it with independent multiplication of the three-term representation of $`W`.

All powers in the argument group corresponding modes. Read \[D-Powers\] for a different approach using partially symmetric decompositions of products of W states. Care is needed in comparing the bounds. Record the field, the order of the product and the factorization allowed within a party before translating a numerical estimate from one convention to another.

## Interpolating a whole array

Define the reconstruction $`R(P)` to be the sum of the sampled arrays multiplied by the rule coefficients. The rule is independent of the entries, so the same multiplication applies to every coordinate of a sampled array. No regularity condition on a choice of pure factors enters the construction.
-/

def reconstruct (p : Rat → Cube I) : RuleList → Cube I
  | [] => emptyCube
  | (x,c) :: r => plus (times c (p x)) (reconstruct p r)

/-!
*Lemma 32.1.* If the rule is exact at degree $`d` and $`P` has entries of degree at most $`d`, then $`R(P)=P(0)`. If every sampled array has cost at most $`r` then the reconstruction has a certificate of cost $`|R|r`.

*Proof.* Induct on the list to identify each entry of the reconstruction with the sample functional applied to that entry. Use scalar exactness and extensionality. For the budget, the empty sum has cost zero. At a new head scale its certificate without increasing the budget, then add the recursive certificate. The sum $`r+|R|r` is exactly $`(|R|+1)r`.

*Lean.* readEntry, recover, recoverCost.
-/

theorem readEntry (p : Rat → Cube I) (s : RuleList)
    (i j k : I) :
    reconstruct p s i j k =
      sample (fun t => p t i j k) s := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    obtain ⟨x,c⟩ := z
    simp only [reconstruct,sample,plus,times,ih]

theorem recover {s : RuleList} {d : Nat}
    {p : Rat → Cube I} (h : Entries d p) (g : ExactAt d s) :
    reconstruct p s = p 0 := by
  funext i j k
  rw [readEntry]
  exact g _ (h i j k)

theorem recoverCost (r : Nat) (p : Rat → Cube I)
    (s : RuleList) (h : ∀ z ∈ s, Cost r (p z.1)) :
    Cost (s.length*r) (reconstruct p s) := by
  induction s with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons z s ih =>
    obtain ⟨x,c⟩ := z
    have b : Cost r (p x) := h (x,c) (by simp)
    have a := ih (fun z hz => h z (by simp [hz]))
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,
      reconstruct]
    exact addCost (scaleCost c b) a

/-!
## The price of specialization

*Theorem 32.2.* Let the entries of $`P` have degree bound $`d`, and suppose $`C_r(P(x))` on a cofinal set $`S` of rational parameters. Then $`C_{(d+1)r}(P(0))` holds. Moreover

$$`C_{(dn+1)r^n}\left(P(0)^{[n]}\right)`

holds at every natural exponent $`n`.

*Proof.* Choose a rule of length $`d+1` above threshold zero with nodes in $`S` using Theorem 31.3. Each sampled tensor comes with the required cost. Lemma 32.1 both identifies the value and supplies its budget. For the second statement first form the family of powers. Theorem 30.3 gives degree bound $`dn` and cost $`r^n` on the same set. Apply the first assertion to that family.

Order matters in this argument. We raised the symbolic family to a power before selecting the interpolation nodes. The degree used in the reconstruction is the degree of an entry of that power. Treating the number of nodes needed for one copy as an independent choice for each factor would charge for a different procedure.

*Lean.* specializeCost, specializePower.
-/

theorem specializeCost {p : Rat → Cube I} {d r : Nat}
    {s : Rat → Prop} (h : Entries d p) (g : Cofinal s)
    (u : ∀ x, s x → Cost r (p x)) :
    Cost ((d+1)*r) (p 0) := by
  obtain ⟨a,ha,v,w⟩ := ruleExists g 0 d
  rw [← recover h v,← ha]
  exact recoverCost r p a (fun z hz => u _ (w z hz).2)

theorem specializePower {p : Rat → Cube I} {d r : Nat}
    {s : Rat → Prop} (h : Entries d p) (g : Cofinal s)
    (u : ∀ x, s x → Cost r (p x)) (n : Nat) :
    Cost ((d*n+1)*r^n) (power (p 0) n) :=
  specializeCost (powerDegree h n) g
    (fun x hx => powerCost (u x hx) n)

/-!
## A strict saving for the W tensor

The family parameter should be chosen before the interpolation count. With $`t` the entries of $`P(t^2)` have degree bound two. With $`s` the entries of $`P(s)` are affine. We know the two-term certificate when $`s` is a nonzero square. Fortunately Theorem 32.2 only needs a cofinal sampling set.

*Theorem 32.3.* The grouped $`n`th power of $`W` has a certificate of cost $`(n+1)2^n`. For every $`n\ge4` this cost is strictly smaller than $`3^n`, the product of the exact single-copy ranks.

*Proof.* In Theorem 32.2 take the line $`P(s)=W+sE`. Every entry satisfies $`D_1`. At every nonzero square use Theorem 27.1. Exercise 31.1 gives cofinality. Substitute $`P(0)=W` and $`d=1` in the resulting expression.

At four copies the comparison is $`80<81`. To advance from $`m` to $`m+1`, use $`2(m+2)\le3(m+1)`, valid for $`m\ge4`. Multiply by $`2^m` and then use the strict induction hypothesis multiplied by three. This yields the comparison at the next exponent.

*Lean.* squareCost, savedPower, strictSaving.
-/

theorem squareCost (s : Rat) (hs : SquareNode s) :
    Cost 2 (path s) := by
  obtain ⟨t,ht,rfl⟩ := hs
  exact twoNearby t ht

theorem savedPower (n : Nat) :
    Cost ((n+1)*2^n) (power wCube n) := by
  have h : Entries 1 path := fun _ _ _ => degLine _ _
  have a := specializePower h squareNodes squareCost n
  rwa [startPath,Nat.one_mul] at a

theorem strictSaving (n : Nat) (h : 4 ≤ n) :
    (n+1)*2^n < 3^n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have q : (m+2)*2 ≤ (m+1)*3 := by omega
      have a := Nat.mul_le_mul_right (2^m) q
      have u := Nat.mul_lt_mul_of_pos_right (ih hm)
        (show 0 < 3 by decide)
      rw [Nat.pow_succ,Nat.pow_succ]
      grind
    · have e : m = 3 := by omega
      subst m
      decide

/-!
The certificate is an upper bound. It does not say that eighty is optimal at four copies. Its significance here is the strict comparison against the multiplicative prediction from a single copy. The much finer question of the limiting growth of rank involves other ideas. See \[D-Asym\] for research on polynomial descriptions of asymptotic rank and \[D-Order\] for the role of degree in degeneration witnesses.

*Figure 32. Where the bounds cross.*

For one through four copies the bars evaluate the two budget formulas $`3^n` and $`(n+1)2^n`. These are construction costs. The strict inequality at four is the base case of Theorem 32.3.

## Exercises

*Exercise 32.1.* Obtain an exact, signed reconstruction of $`W` from $`P(1)` and $`P(4)`. Verify a cost bound by the same method, without using the optimal three-term representation.

*Hint.* Apply the two-node rule in Exercise 31.2.

*Solution 32.1.* Affine exactness gives the combination with coefficients $`4/3` and $`-1/3`. The two points have square roots one and two. Scaling and adding their certificates yields cost four. This example illustrates why success at large powers need not imply a sharp bound at one copy.

*Lean.* twoSamples.
-/

theorem twoSamples :
    reconstruct path [(1,4/3),(4,-1/3)] = wCube ∧
    Cost 4 wCube := by
  have h : Entries 1 path := fun _ _ _ => degLine _ _
  have a := (recover h linearNodes).trans startPath
  refine ⟨a,?_⟩
  rw [← a]
  apply recoverCost 2 path [(1,4/3),(4,-1/3)]
  intro z hz
  simp only [List.mem_cons,List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl | rfl
  · exact squareCost _ ⟨1,by decide,by decide +kernel⟩
  · exact squareCost _ ⟨2,by decide,by decide +kernel⟩

/-!
*Exercise 32.2.* Derive a grouped-power bound directly from any polynomial degeneration certificate. State precisely how the number of nodes depends on the witness.

*Hint.* The set of all nonzero rationals is cofinal.

*Solution 32.2.* A witness supplies $`d` and a single family valid on all nonzero parameters. The nonzero squares show that the nonzero parameter set is cofinal. Theorem 32.2 now gives the bound $`(dn+1)r^n` with a common $`d` for every $`n`. We obtain an existential degree, without a numerical bound for it in terms of rank alone.

*Lean.* uniformDegree.
-/

theorem uniformDegree {x : Cube I} {r : Nat}
    (h : Border r x) :
    ∃ d, ∀ n, Cost ((d*n+1)*r^n) (power x n) := by
  obtain ⟨d,p,hp,rfl,g⟩ := h
  have u : Cofinal (fun t => t ≠ 0) := by
    intro b
    obtain ⟨z,s,t,ht,rfl⟩ := squareNodes b
    exact ⟨_,s,by grind⟩
  exact ⟨d,specializePower hp u g⟩

end A28.Curve

/-!
# 33. From rank proofs to executable certificates
-/

namespace A28.Programs

open A28.Rank A28.Bilinear

/-!
Two libraries developed earlier use different witnesses. Part I asks for a finite presentation of an array by products of three coefficient functions. Part II asks for a program serving two input streams and an output query. Upper bounds might look interchangeable, but an optimality claim has a universal quantifier. To move a lower bound across this boundary we must account for every competing program.

We work with the same rational entries and arbitrary indexing types on both sides. A correct program must answer all finite sparse input pairs, including unit probes, at every output index. Each product of two linear forms is counted once, regardless of its number of output coefficients. These choices are essential to the interpretation of optimal cost. We will translate lists in both directions and then carry out two audits. The first identifies a family of exact costs. The second gives a certified interval for a matrix multiplication problem whose upper bound alone does not settle optimality.

## Translating the evidence

Write $`C` for compilation of a presentation list and $`D` for decoding a gate list. Compilation uses the first two factors as linear form coefficients and the third factor as output routing. Decoding records those same three functions as an ordinary term. Both operations preserve order and retain repeated or zero entries.
-/

variable {I J K : Type}

def makeGate (p : Term I J K) : Gate I J K :=
  ⟨p.x,p.y,p.z⟩

def makeTerm (g : Gate I J K) : Term I J K :=
  ⟨g.left,g.right,g.out⟩

def compileList (ps : Terms I J K) : Prog I J K :=
  ps.map makeGate

def decodeList (gs : Prog I J K) : Terms I J K :=
  gs.map makeTerm

def serves (gs : Prog I J K) (T : Cube I J K) :=
  ∀ x y k, run gs x y k = applyArr T x y k

/-!
*Proposition 33.1.* The list translations are inverse, preserve length and preserve the realized coefficient tensor. In particular the compiled list answers the bilinear specification of the original expansion on all sparse inputs.

*Proof.* The empty lists match. On either kind of head, translating there and back returns its three functions in their original positions. Induction restores the remainder of the list. Length preservation is the length formula for a list map.

At a triple of indices the compiled head contributes the product of the same three entries as the first term of the presentation. Induction on the tail gives equality of the two sums. Decoding has the reverse equality by applying this result to a decoded list and using the inverse property. For the operational conclusion apply Theorem 9.2.

*Lean.* decodeCompile, compileDecode, sizes, compiledEntries, decodedEntries, compiledAnswers.
-/

theorem decodeCompile (ps : Terms I J K) :
    decodeList (compileList ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p :: decodeList (compileList ps) = _
    rw [ih]

theorem compileDecode (gs : Prog I J K) :
    compileList (decodeList gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change g :: compileList (decodeList gs) = _
    rw [ih]

theorem sizes (ps : Terms I J K) (gs : Prog I J K) :
    (compileList ps).length = ps.length ∧
    (decodeList gs).length = gs.length := by
  simp [compileList, decodeList]

theorem compiledEntries (ps : Terms I J K) :
    coeff (compileList ps) = Rank.expand ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext i j k
    change coeff (makeGate p :: compileList ps) i j k = _
    rw [coeff, ih]
    rfl

theorem decodedEntries (gs : Prog I J K) :
    Rank.expand (decodeList gs) = coeff gs := by
  rw [← compiledEntries, compileDecode]

theorem compiledAnswers (ps : Terms I J K) :
    serves (compileList ps) (Rank.expand ps) :=
  (correct _ _).mpr (compiledEntries ps)

/-!
## Moving both quantifiers

Call $`r` a program lower bound for $`T` when every correct list has at least $`r` gates. Say that $`T` has optimal cost $`r` if it has that lower bound and a correct list of length exactly $`r`. These statements concern the unrestricted program model of Chapter 9. There is no requirement that a candidate program be produced by any specified compiler.

*Theorem 33.2.* A rank upper certificate of budget $`r` exists exactly when a bilinear certificate of that budget exists. The lower-bound predicates also coincide. Consequently $`T` has rank $`r` exactly when it has optimal program cost $`r`.

*Proof.* For the upper bounds translate the witnessing list, retaining its length inequality and using Proposition 33.1 on its value. To transfer a rank lower bound, start with an arbitrary correct program. The singleton test identifies its coefficient tensor with $`T`. Decoding produces a presentation of that same array with the same length, so the lower bound applies. Conversely, compile any presentation of $`T` and apply the program lower bound to the resulting correct list. This handles the universal quantifier in each direction.

At exact rank use the exact-length witness of Part I and compile it. The transferred lower bound proves optimality. Conversely a correct program of length $`r` supplies an upper certificate via its coefficients, while its optimality transfers back to a rank lower bound. Combining the two gives the exact rank.

*Lean.* budgetBridge, lowerBridge, optimalBridge.
-/

def floorCost (T : Cube I J K) (r : Nat) :=
  ∀ gs, serves gs T → r ≤ gs.length

def optimal (T : Cube I J K) (r : Nat) :=
  (∃ gs : Prog I J K, gs.length = r ∧ serves gs T) ∧
  floorCost T r

theorem budgetBridge (T : Cube I J K) (r : Nat) :
    upper T r ↔ AtMost T r := by
  constructor
  · rintro ⟨ps,hp,hl⟩
    exact ⟨compileList ps, by simpa [compileList],
      (compiledEntries ps).trans hp⟩
  · rintro ⟨gs,hl,hg⟩
    exact ⟨decodeList gs, (decodedEntries gs).trans hg,
      by simpa [decodeList]⟩

theorem lowerBridge (T : Cube I J K) (r : Nat) :
    lower T r ↔ floorCost T r := by
  constructor
  · intro h gs hs
    have he := (correct _ _).mp hs
    have hl := h _ ((decodedEntries gs).trans he)
    simpa [decodeList] using hl
  · intro h ps hp
    have hc := compiledAnswers ps
    rw [hp] at hc
    have hl := h _ hc
    simpa [compileList] using hl

theorem optimalBridge (T : Cube I J K) (r : Nat) :
    hasRank T r ↔ optimal T r := by
  constructor
  · intro h
    obtain ⟨ps,he,hl⟩ := exactLength T r h
    refine ⟨⟨compileList ps, ?_, ?_⟩,
      (lowerBridge _ _).mp h.2⟩
    · simpa [compileList] using hl
    · rw [← he]; exact compiledAnswers ps
  · rintro ⟨⟨gs,hl,hg⟩,hf⟩
    refine ⟨(budgetBridge _ _).mpr ?_,
      (lowerBridge _ _).mpr hf⟩
    exact ⟨gs, by omega, (correct _ _).mp hg⟩

/-!
## Auditing a matrix product

For matrix multiplication let at least one output column $`k` be available. Take any duplicate-free list $`L` of first input coordinates $`(i,j)`. Each one determines a test using the second input coordinate $`(j,k)` and output coordinate $`(k,i)`. These tests allow a lower bound independent of the form of the proposed algorithm.

*Theorem 33.3.* Every program for $`M(I,J,K)` uses at least $`|L|` products under the stated assumptions. In the Boolean case there is an optimal program with cost between four and seven inclusive.

*Proof.* Use the first-slot rows of Part I. Testing row $`(i,j)` at its own distinguished column gives one by the three equalities in the triangle. Testing it at the column for $`(p,q)` requires both $`j=q` and $`i=p`, so a different row gives zero. The diagonal pivot test applies to the list and gives a rank lower bound. Theorem 33.2 transfers it to a program lower bound.

For Boolean indices take all four pairs once and choose the false column. The seven gates of Theorem 13.2 give a rank upper certificate by Theorem 33.2. The rank existence theorem of Part I supplies an attained rank at most seven. Comparing with the four pivots gives the lower endpoint, and another application of the bridge gives an optimal program. This interval does not claim that either endpoint is attained by a shortest list.

*Lean.* matrixFloor, matrixInterval.
-/

theorem matrixFloor [DecidableEq I] [DecidableEq J]
    [DecidableEq K] (k : K) (xs : List (I × J))
    (h : xs.Nodup) : floorCost (mm I J K) xs.length := by
  apply (lowerBridge _ _).mp
  apply pivotBound _ xs (fun x => ((x.2,k),(k,x.1)))
  apply diagonalPivots _ _ xs h
  · intro i _
    simp [row, mm, eqBit] <;> grind
  · intro i _ j _ ne
    simp only [row, mm, eqBit]
    grind

theorem matrixInterval :
    ∃ n, optimal (mm Bool Bool Bool) n ∧ 4 ≤ n ∧ n ≤ 7 := by
  have hu := (budgetBridge _ _).mpr sevenCost
  obtain ⟨n,hn,hs⟩ := rankExists _ 7 hu
  have hf := matrixFloor false
    [(false,false),(false,true),(true,false),(true,true)]
    (by decide)
  have hl := (lowerBridge _ _).mpr hf
  exact ⟨n,(optimalBridge _ _).mp hn,
    compareBounds _ _ _ hl hn.1,hs⟩

/-!
## Exercises

*Exercise 33.1.* Give the optimal program cost for the weighted diagonal tensor when its nonzero weights are listed without duplication. Contrast this with the unweighted infinite diagonal when each individual input still has finite support.

*Hint.* Separate the existence of a uniform program from the finiteness of each particular query.

*Solution 33.1.* For the finite weight support use the diagonal rank theorem in Part I and transfer exact rank by Theorem 33.2. The number of nonzero weights is the optimal cost. For the infinite diagonal suppose a single correct list were given. Its own length is a finite budget. Decoding yields an upper certificate at this budget, contradicting the unbounded diagonal theorem. The quantifier demanding a single list across all possible sparse queries is essential.

*Lean.* diagonalOptimal, noUniformList.
-/

theorem diagonalOptimal [DecidableEq I] (w : I → Rat)
    (xs : List I) (nd : xs.Nodup)
    (hs : ∀ i, i ∈ xs ↔ w i ≠ 0) :
    optimal (diagonal w) xs.length :=
  (optimalBridge _ _).mp (diagRank w xs nd hs)

theorem noUniformList (gs : Prog Nat Nat Nat) :
    ¬ serves gs endless := by
  intro hs
  apply noFiniteBound gs.length
  apply (budgetBridge _ _).mpr
  exact ⟨gs,Nat.le_refl _,(correct _ _).mp hs⟩

/-!
*Exercise 33.2.* Recover the ordinary rank of the split algebra table from the gate calculation of Chapter 12. Avoid a new independence proof.

*Hint.* Translate both the two-product construction and the exclusion of one gate.

*Solution 33.2.* The two-gate certificate supplies rank at most two by the budget bridge. Any pure presentation would supply a rank upper certificate of budget one by Part I and therefore a one-gate budget, contrary to Exercise 12.1. The rank-two characterization in Part I now applies. This transfer uses a lower obstruction proved in the program model in addition to a compiled upper bound.

*Lean.* splitRank.
-/

theorem splitRank : hasRank (algebra 1 0) 2 := by
  apply (rankTwo _).mpr
  refine ⟨(budgetBridge _ _).mpr splitCost, ?_⟩
  intro hp
  exact notOne _ _ ((budgetBridge _ _).mp
    ((upperOne _).mpr hp))

end A28.Programs

/-!
# 34. Two ranks of a single occupied plane
-/

namespace A28.Comparison

/-!
A table occupies a single plane. Inside that plane place a long diagonal matrix, with a one at each selected position and zero elsewhere. How much of the resulting object is visible to a rank measurement? The answer depends on which factors have to separate. The two notions from Parts I and III lead to different measurements on exactly the same rational entries.

We will compare the definitions by translating witnesses. For the reverse investigation we will change the table itself. To force a large ordinary rank, look at one fixed plane and use a new coordinate to make a second copy of its row index. The resulting table will face the diagonal obstruction from Chapter 20. The transformation has to respect the form of an ordinary term, even though the output certificate only needs to be made of slices.

## Translating witnesses

Use a common label type $`V` on the three axes. Write $`R` for ordinary rank and $`S` for slice rank whenever the corresponding finite ranks exist. In comparing budgets, recall that an ordinary term is specified by three vectors, while a slice has one vector, a matrix and the choice of an axis.

*Proposition 34.1.* Every ordinary budget is a slice budget for the same table. In particular $`S(T)\leq R(T)` whenever both exact ranks exist.

*Proof.* For each ordinary term keep the first vector and use the product of the remaining vectors as the matrix. Associativity verifies the entry formula. Induct on the list, starting from the common zero table, to translate the full sum. One term becomes one slice, so the budget is unchanged. Apply the minimality condition in the definition of exact slice rank to the budget at the ordinary rank.

*Lean.* translateSum, compareUpper, compareExact.
-/

variable {V : Type} {T : Slice.Table V} {r d : Nat}

def translate (p : Rank.Term V V V) : Slice.Piece V :=
  .x p.x (fun j k => p.y j * p.z k)

theorem translateSum (ps : Rank.Terms V V V) :
    Slice.pack (ps.map translate) = Rank.expand ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext i j k
    rw [List.map_cons, Slice.pack, ih, Rank.expand]
    simp only [Rank.plus, Rank.atom, translate, Slice.value,
      Rat.mul_assoc]

theorem compareUpper (e : Rank.upper T r) :
    Slice.Fits T r := by
  obtain ⟨ps,rfl,h⟩ := e
  refine ⟨ps.map translate,?_,translateSum ps⟩
  rw [List.length_map]
  exact h

theorem compareExact (a : Slice.Exact T d)
    (b : Rank.hasRank T r) : d ≤ r :=
  a.2 r (compareUpper b.1)

/-!
Fix a plane index $`p`. Define its test table by

$$`Q_p(T)(i,j,k)= \begin{cases} T(p,j,k)& i=j,\\ 0& i\ne j. \end{cases}`

*Lemma 34.2.* Suppose that for $`j,k` in a finite list $`D` without repetitions, the entry $`T(p,j,k)` is nonzero precisely when $`j=k`. Then the ordinary rank is bounded below by $`|D|`, in the sense that every ordinary expansion requires at least that many terms.

*Proof.* An ordinary product $`x(i)y(j)z(k)` becomes a third-direction slice with isolated factor $`z(k)` and matrix

$$`\mathbf{1}_{i=j}x(p)y(j).`

This uses the freedom to retain the interaction between the two indices involved in the test. The operation on the full sum gives the sum of these slices by induction from the zero table. Indeed at equal indices it reads the sum at the pivot plane, and elsewhere both the new sum and the test are zero. On $`D^3` its nonzero condition is $`i=j` together with $`j=k`. Theorem 20.2 bounds the length of the translated list below by $`|D|`. This is also the length of the ordinary list.

*Lean.* testSum, planeLower.
-/

variable [DecidableEq V]

def test (p : V) (T : Slice.Table V) : Slice.Table V :=
  fun i j k => if i = j then T p j k else 0

def liftTerm (p : V) (u : Rank.Term V V V) :
    Slice.Piece V :=
  .z u.z (fun i j => if i = j then u.x p * u.y j else 0)

theorem testSum (p : V) (ps : Rank.Terms V V V) :
    Slice.pack (ps.map (liftTerm p)) =
    test p (Rank.expand ps) := by
  induction ps with
  | nil =>
    funext i j k
    simp [Slice.pack, test, Rank.expand, Rank.blank]
  | cons u ps ih =>
    funext i j k
    rw [List.map_cons, Slice.pack, ih, Rank.expand]
    simp only [test, Rank.plus, Rank.atom, liftTerm,
      Slice.value]
    split <;> grind only

theorem planeLower (p : V) (D : List V) (hd : D.Nodup)
    (e : ∀ j ∈ D, ∀ k ∈ D, T p j k ≠ 0 ↔ j = k) :
    Rank.lower T D.length := by
  have a : Slice.Diag (test p T) D := by
    intro i _ j hj k hk
    by_cases t : i = j
    · simp only [test, t, ite_true, true_and, e j hj k hk]
    · simp [test, t]
  intro ps h
  apply Slice.diagonalBound hd a
  refine ⟨ps.map (liftTerm p),?_,?_⟩
  · rw [List.length_map]
    exact Nat.le_refl _
  · rw [testSum, h]

/-!
## An arbitrary gap

Let $`H_{p,D}` have entry one when $`i=p`, $`j\in D` and $`j=k`, and zero otherwise. The list $`D` may use labels unrelated to $`p`. A long list can therefore describe structure inside just one occupied first-coordinate plane.

*Theorem 34.3.* For every nonempty list $`D` of distinct labels,

$$`S(H_{p,D})=1,\qquad R(H_{p,D})=|D|.`

In particular on natural-number labels every pair of ranks $`(1,n)` occurs for positive $`n`.

*Proof.* The table is supported on first-coordinate list $`[p]` and has a nonzero entry at $`(p,j,j)` for any $`j` in $`D`. This gives exact slice rank one. For an ordinary upper bound use the strip of Chapter 2 on plane $`p` with second labels $`D`. Its entry formula reproduces the table where $`i=p` and $`j` is listed. Elsewhere both are zero. Its length is $`|D|`. The fixed plane passes the test of Lemma 34.2 on $`D`, giving the reverse inequality. For the stated family take $`p=0` and list the natural numbers from zero up to but excluding $`n`.

*Lean.* panelRanks, everyGap.
-/

def panel (p : V) (D : List V) : Slice.Table V :=
  fun i j k => if i = p ∧ j ∈ D ∧ j = k then 1 else 0

theorem panelRanks (p : V) (D : List V)
    (hd : D.Nodup) (j : V) (hj : j ∈ D) :
    Slice.Exact (panel p D) 1 ∧
    Rank.hasRank (panel p D) D.length := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply Slice.firstSupport (D := [p])
    intro i y k h
    unfold panel at h
    split at h <;> grind
  · intro r e
    cases r with
    | zero =>
      have a : panel p D p j j ≠ 0 := by
        simp [panel, hj]
      rw [Slice.zeroFits.mp e] at a
      exact False.elim (a rfl)
    | succ r => omega
  · refine ⟨Rank.strip (panel p D) p D,?_,?_⟩
    · funext i y k
      rw [Rank.stripEntry _ _ _ hd]
      split
      · rfl
      · unfold panel
        split <;> grind
    · simp [Rank.strip]
  · apply planeLower p D hd
    intro y hy k _
    simp [panel, hy]

theorem everyGap (n : Nat) (hn : 0 < n) :
    ∃ T : Slice.Table Nat,
      Slice.Exact T 1 ∧ Rank.hasRank T n := by
  refine ⟨panel 0 (List.range n),?_⟩
  simpa only [List.length_range] using
    panelRanks 0 (List.range n) List.nodup_range
      0 (List.mem_range.mpr hn)

/-!
*Figure 34. One matrix carried by a single plane.*

The matrix factor on the left may have many independent rows. Isolating the remaining direction is inexpensive for slice rank. The comparison proof tests what ordinary terms can do on that plane.

## Exercises

*Exercise 34.1.* Replace the finite list by a full infinite diagonal in the plane of index zero on natural-number labels. Can this table have a finite ordinary expansion? Give its exact slice rank.

*Hint.* Test each proposed finite expansion on a list chosen after its length is known.

*Solution 34.1.* One first-direction piece has vector the indicator of zero and matrix the equality indicator. Its entry at three zero indices is one, giving exact slice rank one. If an ordinary list of length $`r` represented it, test the first $`r+1` natural numbers in the occupied plane. Lemma 34.2 forces that list to have length at least $`r+1`, impossible.

*Lean.* infiniteGap.
-/

def sheet : Slice.Table Nat :=
  Slice.value (.x (Rank.pulse 0)
    (fun j k => if j = k then 1 else 0))

theorem infiniteGap :
    Slice.Exact sheet 1 ∧ ∀ r, ¬ Rank.upper sheet r := by
  constructor
  · apply Slice.oneExact _ 0 0 0
    simp [Slice.value, Rank.pulse]
  · intro r
    rintro ⟨ps,e,_⟩
    let D := List.range (ps.length+1)
    have h : Rank.lower sheet D.length := by
      apply planeLower 0 _ List.nodup_range
      intro j _ k _
      simp [sheet, Slice.value, Rank.pulse]
    have a := h ps e
    simp [D] at a
    omega

/-!
*Exercise 34.2.* Give an equality case linking the weighted diagonal of Chapter 8 to Chapter 21. Take any coefficient function with a complete list of the labels where it is nonzero, with no repetitions.

*Hint.* Verify separately the support condition on the first axis and the nonzero test on the cube.

*Solution 34.2.* Chapter 8 gives ordinary rank equal to the list length. On the test cube, the coefficient at the first index is nonzero. The entry survives exactly when the three indices agree. Outside the listed first planes the coefficient vanishes by completeness. Theorem 21.3 therefore gives the same exact slice rank. The proof also covers an empty support list.

*Lean.* sameDiagonal.
-/

theorem sameDiagonal (w : V → Rat) (D : List V)
    (hd : D.Nodup) (h : ∀ i, i ∈ D ↔ w i ≠ 0) :
    Rank.hasRank (Rank.diagonal w) D.length ∧
    Slice.Exact (Rank.diagonal w) D.length := by
  refine ⟨Rank.diagRank w D hd h,?_⟩
  apply Slice.sharpDiagonal hd
  · intro i hi j _ k _
    have a := (h i).mp hi
    unfold Rank.diagonal
    split <;> grind
  · intro i j k a
    apply (h i).mpr
    unfold Rank.diagonal at a
    split at a <;> grind

/-!
*Exercise 34.3.* In Lemma 34.2 the input witness was an ordinary expansion. Can one instead start from a slice certificate of the same budget and conclude that the tested table fits that slice budget? Analyze the test on the family of Theorem 34.3 for lists with at least two elements.

*Hint.* Identify the tested table as a familiar weighted diagonal on the entire ambient domain.

*Solution 34.3.* Substituting the panel into the test retains the conditions $`j\in D` and $`j=k` and imposes $`i=j`. Under this last condition membership of $`j` in $`D` is equivalent to membership of $`i`. Thus the output equals the weighted diagonal of Exercise 21.1 with every coefficient one. Its exact slice rank is the length of $`D`. The input slice budget is one by Theorem 34.3. For a list of length at least two the tested table therefore cannot fit the input budget. The test creates a new interaction with the row label. Lemma 34.2 absorbs that interaction in a matrix factor because the original expansion already separated the last coordinate.

*Lean.* testIncreases.
-/

theorem testIncreases (p : V) (D : List V)
    (hd : D.Nodup) (u : 2 ≤ D.length) :
    Slice.Fits (panel p D) 1 ∧
    Slice.Exact (test p (panel p D)) D.length ∧
    ¬ Slice.Fits (test p (panel p D)) 1 := by
  have e : test p (panel p D) =
      Slice.weighted D (fun _ => 1) := by
    funext i j k
    by_cases h : i = j
    · simp [test, panel, Slice.weighted, h]
    · simp [test, Slice.weighted, h]
  rw [e]
  have a := Slice.weightedDiagonal hd (fun _ => 1)
    (by intro i _; grind)
  refine ⟨?_,a,?_⟩
  · cases D with
    | nil => simp at u
    | cons j D =>
      exact (panelRanks p _ hd j (.head _)).1.1
  · exact fun b => (by omega : ¬ D.length ≤ 1) (a.2 1 b)

end A28.Comparison

/-!
# 35. From a power saving to a strict product inequality
-/

namespace A28.Powers

open A28.Curve
variable {I J : Type}

/-!
Chapter 32 ends with an explicit interpolation budget for grouped powers of $`W`. Chapter 3 defines exact rank by a comparison with all possible term lists. To finish, we will put those statements in the same language. We will then ask a more local question. If a sequence of products saves terms by the fourth power, can we force a strict inequality for a product with just two inputs, using their actual minimal ranks?

Throughout this chapter the three modes of an individual array have a common index type. The two arrays being multiplied may have different index types. We use the grouped product of Chapter 30 and write $`X^{[n]}` for the powers constructed there, retaining the final singleton index even at positive exponents. In particular the output format of the first power has a pair of indices in each mode, with the second component a singleton. We must account for this when comparing ranks.

## Two forms of the same certificate

*Theorem 35.1.* For any such array $`X` and any natural $`r`, $`U(X,r)` of Chapter 2 is equivalent to $`C_r(X)` of Chapter 25. More precisely a recursive certificate at $`r` supplies a list of length exactly $`r`, and any list supplies a recursive certificate at its length.

*Proof.* Induct on the list to build a recursive certificate. For the empty list use the zero equality. At a first term give its three factors, the realization of the rest and the inductive certificate. The formula for the resulting array is exactly the recursion for realizing a list.

In the other direction induct on $`r`. At zero the empty list suffices by the given equality. At a successor unpack the three factors and the remainder. Prepend the term with those factors to the inductively supplied list for the remainder. This adds one to its length and gives the required array. Finally, when the original list has only a bound on its length, raise the recursive budget by Lemma 25.1. In the opposite direction an exact length meets the corresponding length bound.

*Lean.* listCost, costList, equivalent.
-/

theorem listCost (ps : Rank.Terms I I I) :
    Cost ps.length (Rank.expand ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    exact ⟨p.x,p.y,p.z,Rank.expand ps,ih,rfl⟩

theorem costList (x : Cube I) (r : Nat) (h : Cost r x) :
    ∃ ps : Rank.Terms I I I,
      Rank.expand ps = x ∧ ps.length = r := by
  induction r generalizing x with
  | zero =>
    change x = emptyCube at h
    exact ⟨[],h.symm,rfl⟩
  | succ r ih =>
    obtain ⟨a,b,c,t,ht,rfl⟩ := h
    obtain ⟨ps,e,len⟩ := ih t ht
    refine ⟨⟨a,b,c⟩ :: ps,?_,by simp [len]⟩
    rw [Rank.expand,e]
    rfl

theorem equivalent (x : Cube I) (r : Nat) :
    Rank.upper x r ↔ Cost r x := by
  constructor
  · rintro ⟨ps,rfl,le⟩
    exact padCost (listCost ps) le
  · intro h
    obtain ⟨ps,e,len⟩ := costList x r h
    exact ⟨ps,e,Nat.le_of_eq len⟩

/-!
*Corollary 35.2.* The lower bound $`L(X,r)` is equivalent to failure of every recursive certificate at a budget strictly below $`r`. Thus rank $`r` is equivalent to $`C_r(X)` together with all those failures.

*Proof.* A smaller recursive certificate would give a smaller upper bound and contradict Proposition 3.1. Conversely a presentation shorter than $`r` would have a recursive certificate at its own length. This proves the lower equivalence. Combine it with Theorem 35.1 and the definition of exact rank.

*Lean.* lowerCosts, rankCosts.
-/

theorem lowerCosts (x : Cube I) (r : Nat) :
    Rank.lower x r ↔ ∀ n < r, ¬ Cost n x := by
  constructor
  · intro lo n lt cost
    have u := (equivalent _ _).mpr cost
    have := Rank.compareBounds _ _ _ lo u
    omega
  · intro no ps e
    apply Nat.le_of_not_gt
    intro lt
    apply no ps.length lt
    rw [← e]
    exact listCost ps

theorem rankCosts (x : Cube I) (r : Nat) :
    Rank.hasRank x r ↔ Cost r x ∧ ∀ n < r, ¬ Cost n x := by
  unfold Rank.hasRank
  rw [equivalent,lowerCosts]

/-!
## The exact rank compared with its powers

*Theorem 35.3.* The tensor $`W` has rank three. Every grouped power $`W^{[n]}` has a rank $`r_n` satisfying

$$`r_n\le (n+1)2^n.`

For $`n\ge 4` this gives $`r_n<3^n`. More generally a grouped product of arrays of ranks $`r,s` has some rank at most $`rs`.

*Proof.* Apply Corollary 35.2 to the upper and lower cost statements for $`W` in Chapter 26. For the powers convert the certificate from Chapter 32 to a list upper bound by Theorem 35.1, then use Theorem 3.2 for existence of the minimum. Compare with the strict numerical inequality of Chapter 32. For the general product convert each input bound to a recursive certificate and apply the grouped product bound from Chapter 30. Convert back to a list bound and again use Theorem 3.2.

*Lean.* rankW, rankPower, strictPower, rankGrouped.
-/

theorem rankW : Rank.hasRank wCube 3 :=
  (rankCosts _ _).mpr exactW

theorem rankPower (n : Nat) :
    ∃ r, Rank.hasRank (power wCube n) r ∧
      r ≤ (n+1)*2^n :=
  Rank.rankExists _ _ ((equivalent _ _).mpr (savedPower n))

theorem strictPower (n : Nat) (h : 4 ≤ n) :
    ∃ r, Rank.hasRank (power wCube n) r ∧ r < 3^n := by
  obtain ⟨r,e,le⟩ := rankPower n
  exact ⟨r,e,Nat.lt_of_le_of_lt le (strictSaving n h)⟩

theorem rankGrouped (x : Cube I) (y : Cube J) (r s : Nat)
    (h : Rank.hasRank x r) (g : Rank.hasRank y s) :
    ∃ t, Rank.hasRank (grouped x y) t ∧ t ≤ r*s := by
  have a := (equivalent _ _).mp h.1
  have b := (equivalent _ _).mp g.1
  have c := (equivalent _ _).mpr (groupedCost a b)
  exact Rank.rankExists _ _ c

/-!
The inequality concerns the minimum at each power. Uniqueness in Chapter 3 fixes the meaning of $`r_n` even when the interpolation certificate has redundant terms. We have not identified the actual value at exponent four. Nor have we compared ungrouped products with six separate modes. For a broader account of the different product conventions see \[A-Products\].

## Where must a strict step occur?

*Lemma 35.4.* If $`X` has rank $`r`, then $`X^{[1]}` also has rank $`r`.

*Proof.* The first-power budget follows by converting the upper bound and using Theorem 30.3 at exponent one. In the other direction select $`(i,*)` over each index $`i` in every mode. The power at zero copies is constant one, so selection from the first power returns each original entry multiplied by one. Apply the lower bound transport from Theorem 5.1 to this selection.

*Lean.* firstCopy.
-/

theorem firstCopy (x : Cube I) (r : Nat)
    (h : Rank.hasRank x r) :
    Rank.hasRank (power x 1) r := by
  have a := powerCost ((equivalent _ _).mp h.1) 1
  rw [Nat.pow_one] at a
  refine ⟨(equivalent _ _).mpr a,?_⟩
  let u : I → Address I 1 := fun i => (i,())
  have e : (Rank.select u u u).arr (power x 1) = x := by
    funext i j k
    simp [Rank.select, power, grouped, u]
  apply Rank.changeLower (Rank.select u u u)
  rw [e]
  exact h.2

/-!
Write $`D(k)` for the assertion that there are exact ranks $`r,s` of $`W^{[k]}` and of the grouped product of $`W` with $`W^{[k]}`, respectively, such that $`s<3r`.
-/

def dropAt (k : Nat) : Prop :=
  ∃ r s, Rank.hasRank (power wCube k) r ∧
    Rank.hasRank (grouped wCube (power wCube k)) s ∧
    s < 3*r

/-!
*Theorem 35.5.* If $`n>0` and $`r_n<3^n`, then $`D(k)` holds for some $`1\le k<n`.

*Proof.* Induct on $`n`. Zero is excluded. One is impossible by Lemma 35.4, Theorem 35.3 and uniqueness. At a successor $`m+1` with positive $`m`, take the exact rank $`r_m` given by Theorem 35.3. If $`r_m<3^m`, induction already gives the desired earlier index. Otherwise

$$`r_{m+1}<3^{m+1}=3\cdot 3^m\le 3r_m.`

The recursive definition of powers identifies the array at $`m+1` with the grouped product in $`D(m)`, giving the witness $`m`.

*Lean.* extractDrop.
-/

theorem extractDrop (n r : Nat) (pos : 1 ≤ n)
    (h : Rank.hasRank (power wCube n) r) (lt : r < 3^n) :
    ∃ k, 1 ≤ k ∧ k < n ∧ dropAt k := by
  induction n generalizing r with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · subst m
      have a := Rank.uniqueRank _ _ _ h
        (firstCopy wCube 3 rankW)
      rw [Nat.pow_one] at lt
      omega
    obtain ⟨s,g,_⟩ := rankPower m
    by_cases b : s < 3^m
    · obtain ⟨k,kp,km,d⟩ := ih s (by omega) g b
      exact ⟨k,kp,by omega,d⟩
    · refine ⟨m,by omega,by omega,s,r,g,h,?_⟩
      rw [Nat.pow_succ'] at lt
      exact Nat.lt_of_lt_of_le lt
        (Nat.mul_le_mul_left 3 (by omega))

/-!
## Exercises

*Exercise 35.1.* Give a statement in the language of exact rank distinguishing the nonzero square samples on the path of Chapter 27 from its central value.

*Hint.* Combine the cost two presentation with failure at budget one.

*Solution 35.1.* At any nonzero rational parameter $`t`, the array at path argument $`t^2` has cost two. Every smaller cost could be raised to one, contradicting the face calculation in Chapter 27. Corollary 35.2 gives rank two. The path at zero is $`W`, whose rank is three.

*Lean.* pathRanks.
-/

theorem pathRanks (t : Rat) (nz : t ≠ 0) :
    Rank.hasRank (path (t*t)) 2 ∧
    Rank.hasRank (path 0) 3 := by
  rw [startPath]
  refine ⟨(rankCosts _ _).mpr ⟨twoNearby t nz,?_⟩,rankW⟩
  intro i lt h
  exact pathNotOne _ (padCost h (by omega))

/-!
*Exercise 35.2.* Give a finite range of positive exponents containing a strict product step, without computing any exact rank at higher powers.

*Hint.* Use the first exponent covered by the strict interpolation estimate.

*Solution 35.2.* At exponent four Theorem 35.3 gives an exact rank strictly below $`3^4`. Theorem 35.5 produces a positive index smaller than four. Hence at least one of $`D(1),D(2),D(3)` holds. The comparison is strict against the product of the two true input ranks because the first input is $`W` of rank three.

*Lean.* strictPair.
-/

theorem strictPair : dropAt 1 ∨ dropAt 2 ∨ dropAt 3 := by
  obtain ⟨r,h,lt⟩ := strictPower 4 (by decide)
  obtain ⟨k,lo,hi,d⟩ := extractDrop 4 r (by decide) h lt
  have casesK : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases casesK with rfl | rfl | rfl
  · exact .inl d
  · exact .inr (.inl d)
  · exact .inr (.inr d)

end A28.Powers

/-!
# Research seminar

The projects below ask for new comparisons. They do not presume that a proposed bound holds or that an investigation has no precedent. Each begins with a theorem in this book and a paper using a related notion. Start by writing the two definitions next to one another. The most consequential differences may be a quantifier, the field of scalars or a convention about how the factors are grouped.

## Two kinds of diagonal

In Chapter 8 the input is diagonal. In Chapter 20 a diagonal must be found inside a potentially much larger array. A third problem asks for a diagonal obtainable after arbitrary linear maps on the three modes. Read the definition of subrank in \[A-Gap\]. Draw a diagram recording which object is mapped to which. An upper bound on rank and a lower bound on subrank put the diagonal on different sides of this diagram.

Design a study of a fixed small family of rational arrays with sparse support. Build a table of induced diagonal restrictions. For each record include the selected indices, the values on the diagonal and the complete set of mixed tests. Then change coordinates by an invertible shear of the kind studied in Chapter 5. Repeat the same investigation. The number of visually apparent diagonals can be a poor proxy for the information available to a linear map. A good report will specify which transformation carries a witness from one table to another.

For the formal part choose a concrete family and state the direction of the comparison you intend to prove. Build a certificate type that includes the maps. Require a check of the full output tensor on mixed indices. Try to design a deliberately incomplete check that only inspects the diagonal. Submit an example accepted by that check but rejected by your complete one, or explain why your chosen family prevents this distinction.

## When are two tasks independent?

The direct sum construction of Chapter 11 puts two multiplication problems in disjoint coordinate blocks. A program for their sum may mix those coordinates internally. Read Shitov \[B-Sum\] on the direct sum conjecture for ordinary rank and Gowers \[C-Gowers\] on the corresponding question for slice rank. Before looking at either proof, mark the allowed shape of a summand on each side.

Use two explicitly named blocks in every mode. Write down the mixed components of a proposed decomposition, including the ones the final table requires to vanish. Ask what can be concluded by restricting each factor separately to one block. In particular, keep a ledger of which original terms are used in both restricted presentations. Charging a term twice is a useful diagnostic for a proposed lower-bound argument.

A first formal milestone is an additivity statement with an explicit separation hypothesis on a supplied presentation. Try weakening that hypothesis one direction at a time. A second is to read the slice rank proof with a view to locating a step that uses the freedom of the matrix factor. State the narrower lemma you would need if that factor had to split into two vectors. Distinguish a failure of that proof strategy from a counterexample to the resulting claim.

## Choosing a degeneration parameter

Revisit Chapters 27 and 32 with two symbols, $`t` for the parameter in the factors and $`s` for the parameter in the entries. The interpolation theorem asks about the entries, but the known decompositions may be available only at particular values of $`s`. This is a useful place to compare the error degree discussed by Ganesh, Koiran and Oliveira \[D-Order\] with the degree bound in our rational calculation.

Take a short curve of pure summands with rational coefficients, expand its entries and inspect the powers that occur. Record the dependence on the parameter in three places, namely the factors, the sum and the sampled rule. Try a reparameterization and state the new set of admissible nodes explicitly. Keep the actual rank witnesses for your chosen nodes. If a step calls for adjoining a root, label the field in which that witness lives.

For a numerical study of the same example, fix a precision, perturb the sampled entries and compare several admissible node sets. Report the sizes and signs of the coefficients alongside the observed errors. Do not use a small floating-point residual as proof of an identity. A formal project might instead put an entrywise uncertainty interval around each sample and ask for an error bound that holds for every perturbation in the interval.

## How many parties are in a power?

Prepare a reading session with \[A-Products\], \[D-W\], \[D-Product\] and \[D-Powers\]. Begin each presentation by listing the spaces in a single summand of the target. In particular a pair of copies can be represented with six local vector factors, with three factors indexed by pairs, or with additional symmetry requirements. Keep the meaning of each reported number attached to the relevant format.

For the first meeting, take one displayed decomposition from a paper and write out the index map needed to view it in another format. Does every term remain an allowed term? Is the reverse conversion justified? At the second meeting compare the hypotheses on the base field. At the third, identify which finite inequalities would be relevant to a question about asymptotic rank. The polynomial viewpoint of \[D-Asym\] provides a further reading direction.

A manageable formal submission would define two of the formats for a fixed number of copies and carry a supplied decomposition through a precise reindexing. Include a test that fails if two nonadjacent indices are exchanged. If your aim is a better finite estimate than the one here, compare against the same format and field, and separate improving an exhibited upper bound from determining an exact rank.

## Delivering a reproducible argument

For each investigation keep a short statement of the question, a dictionary of the conventions, the smallest instructive instance and the proof or experiment. Ask another reader to reconstruct the claim using just the type of the proposed theorem. Resolve discrepancies before extending the proof. A valuable outcome for a research seminar is a precise account of the first hypothesis that blocks a proposed transfer between two results.

# Source guide

\[A-Segre\] Jarosław Buczyński, Adam Ginensky and J. M. Landsberg. Determinantal equations for secant varieties and the Eisenbud-Koh-Stillman conjecture. Introduction, p. 3, arXiv version 4. [Source](https://arxiv.org/abs/1007.0192v4)

\[A-Products\] Matthias Christandl, Asger Kjærulff Jensen and Jeroen Zuiddam. Tensor rank is not multiplicative under the tensor product. Linear Algebra and its Applications 543 (2018), 125–139. [Source](https://doi.org/10.1016/j.laa.2017.12.020)

\[A-Gap\] Matthias Christandl, Fulvio Gesmundo and Jeroen Zuiddam. A Gap in the Subrank of Tensors. Section 2 on restriction, the unit tensor and flattenings. [Source](https://arxiv.org/abs/2212.01668)

\[B-Bil\] A. Ambainis, Y. Filmus and F. Le Gall. Fast Matrix Multiplication. Limitations of the Laser Method. Section 3.1. [Source](https://arxiv.org/abs/1411.5414)

\[B-Sum\] Y. Shitov. A counterexample to Strassen's direct sum conjecture. Main theorem. [Source](https://arxiv.org/abs/1712.08660)

\[B-KO\] A. Karatsuba and Yu. Ofman. Multiplication of many-digital numbers by automatic computers. Doklady Akademii Nauk SSSR 145 (1962), 293–294. [Source](https://www.mathnet.ru/eng/dan26729)

\[B-Str\] V. Strassen. Gaussian elimination is not optimal. Numerische Mathematik 13 (1969), 354–356. [Source](https://doi.org/10.1007/BF02165411)

\[B-CU\] H. Cohn and C. Umans. A group-theoretic approach to fast matrix multiplication. Section 2. [Source](https://arxiv.org/abs/math/0307321)

\[C-Gowers\] W. T. Gowers. The slice rank of a direct sum. Section 1, definitions of tensor, slice and partition rank. [Source](https://arxiv.org/abs/2105.08394)

\[C-Tao\] Terence Tao. A symmetric formulation of the Croot-Lev-Pach-Ellenberg-Gijswijt capset bound. Lemmas 1 and 2, 18 May 2016. [Source](https://terrytao.wordpress.com/2016/05/18/a-symmetric-formulation-of-the-croot-lev-pach-ellenberg-gijswijt-capset-bound/)

\[C-Match\] Jonah Blasiak, Thomas Church, Henry Cohn, Joshua A. Grochow, Eric Naslund, William F. Sawin and Chris Umans. On Cap Sets and the Group-theoretic Approach to Matrix Multiplication. Section 4.2, Lemma 4.7 and Proposition 4.8. [Source](https://arxiv.org/abs/1605.06702)

\[C-KSS\] Robert Kleinberg, Will Sawin and David E. Speyer. The Growth Rate of Tri-Colored Sum-Free Sets. Sections 1 and 2, target vectors and digit triples. [Source](https://arxiv.org/abs/1607.00047)

\[C-EG\] Jordan S. Ellenberg and Dion Gijswijt. On large subsets of $`\mathbb{F}_q^n` with no three-term arithmetic progression. Theorem 4 and the counting argument before Corollary 5. [Source](https://arxiv.org/abs/1605.09223)

\[C-Kleinberg\] Robert Kleinberg. A nearly tight upper bound on tri-colored sum-free sets in characteristic 2. Abstract and Section 1. [Source](https://arxiv.org/abs/1605.08416)

\[D-W\] L. Chen and S. Friedland. The tensor rank of tensor product of two three-qubit W states is eight. Pure product conventions and multiple copies. [Source](https://arxiv.org/abs/1708.08578)

\[D-Limit\] V. de Silva and L.-H. Lim. Tensor rank and the ill-posedness of the best low-rank approximation problem. Order-three examples and failure of attainment. [Source](https://arxiv.org/abs/math/0607647)

\[D-Secant\] J. Buczyński and J. M. Landsberg. On the third secant variety. Normal forms and geometry of limiting secants. [Source](https://arxiv.org/abs/1111.7005)

\[D-Product\] M. Christandl, F. Gesmundo and A. K. Jensen. Border rank is not multiplicative under the tensor product. Distinction between products and regrouping. [Source](https://arxiv.org/abs/1801.04852)

\[D-Order\] S. Ganesh, P. Koiran and R. Oliveira. Polynomial Bounds on Degeneration Order from Commutativity Properties of Tensor Slices. Error degree and structural assumptions. Preprint, 2026. [Source](https://arxiv.org/abs/2608.10179)

\[D-Powers\] S. Canino, A. Casarotti and P. Santarsiero. A new bound on the rank of tensor product of W-states. Partially symmetric decompositions. Preprint, 2025. [Source](https://arxiv.org/abs/2512.05828)

\[D-Asym\] M. Christandl, K. Hoeberechts, H. Nieuwboer, P. Vrana and J. Zuiddam. Asymptotic tensor rank is characterized by polynomials. Polynomial equations and asymptotic rank. [Source](https://arxiv.org/abs/2411.15789)

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

addresses · 30.2

affine functions · 28.3

allocation catalogue · 22.2, 24.1

anchor identity · 1.2, 1.3

annihilation of a term · 26.2

array realization · 1.1, 2.1

balance hypothesis · 24.3, 24.4

best approximation · 27.2

bilinear program · 9.1, 9.2, 33.1

binary cube · 23.1, 23.4

binary word indices · 15.2, 15.4

block estimate · 24.1, 24.4

border budget · 29.2, 30.3

cancellation at shared inputs · 11.4

cancellation · 4.4, 8.6

choice of digit weights · 24.4

coefficient tensor · 9.1, 9.2

cofinal nodes · 31.2

collisions of labels · 16.4

common coefficients · 32.1

comparison with ordinary rank · 34.1

compilation of presentations · 33.1

composition of recodings · 10.2

concatenation of certificates · 17.2

concatenation of presentations · 2.1

concatenation of programs · 11.1

coordinate recipes · 10.1, 10.2

coordinate recovery · 10.3

coordinate selection · 5.2, 5.4, 35.3

cost and rank equivalence · 35.1

cost of interpolation · 32.2

cost predicate · 25.1

credit lost by filtering · 23.4

cyclic rotation · 18.2, 20.1, 21.1

cyclic symmetry · 15.3

decoding programs · 33.1

degree bound · 28.1, 28.2

degree of a power · 30.2

dense probes · 13.1

diagonal lemma · 20.1, 21.3

diagonal pivot test · 7.3, 8.2

diagonal test of a plane · 34.1

digit scan · 22.1, 22.3

direct sum · 11.2

distinct row indices · 20.3, 24.3

divided differences · 28.1

duplicate indices · 2.3

edge labels · 16.1, 16.4

entrywise tolerance · 27.2

error degree · 32.3, 32.4

essential terms · 3.3

evaluation at zero · 31.1

exact rank · 3.1, 35.1

exchange of generators · 6.2, 6.3

exponential saving · 24.2

face of a cube · 26.1

factor exchange · 14.3

factor recovery · 14.3

factor rescaling · 1.1, 1.3, 4.1

fibers and reconstruction · 1.2

finite expansion · 2.2, 2.3

finite support · 8.5

first grouped power · 35.3

fixed generators · 6.1, 6.2

flattening lower bound · 7.1

fully separated products · 17.3, 34.1

gate deletion · 13.3

gate, cost of · 9.1, 9.2

group algebra · 16.1, 16.2

grouped products · 35.2, 35.3

grouped product · 30.1

hadamard product · 4.3, 4.4

hamming weight · 22.1, 23.2

host tensor · 16.1, 16.3

inactive slice · 19.3

independent batches · 11.3

independent lists · 6.3, 7.1

induced matching · 20.2, 21.4, 22.2, 24.1

infinite diagonal · 33.4

infinite ordinary rank · 34.3

infinite unit diagonal · 8.4, 8.6

injections of matrix axes · 15.3

injectivity of matching maps · 20.3

interpolation rule · 31.1, 31.2

interpolation saving · 35.2, 35.4

joint output · 11.4

karatsuba product · 12.1

kronecker product · 14.1, 16.3

least attainable budget · 3.1

light words · 22.2, 23.3

linear map on fibers · 5.3

linear restriction · 10.1

local diagonal · 19.2, 20.1

lower certificate · 3.1, 7.1, 35.1

matching and cover equality · 21.4

matrix lower bound · 33.3

matrix multiplication tensor · 13.1, 15.1

matrix pencil · 26.1, 26.2

minimum cover gap · 21.4

mode permutation · 5.2

multiplicative evaluation · 12.4

nonattainment · 27.2

nonmembership by evaluation · 6.4

normalized pivot · 19.1, 19.3

odd sum test · 22.3, 24.3, 24.4

optimal program length · 33.2

ordered partition · 22.1, 24.1

oriented slice · 17.1, 18.2, 19.1

output routing · 9.1, 13.2

padding by zero · 11.2

padding · 25.1, 29.4

paired gates · 14.1

parity convolution · 16.2, 16.3

path ranks · 35.4

persistence of identities · 29.1, 29.3

perturbation bound · 4.2

pivot plane · 19.1, 19.2, 19.3

plane mask · 21.1

plane subtraction · 19.1, 20.1

pointwise addition · 25.2

polynomial degeneration · 29.2, 29.3

polynomial multiplication · 12.1, 14.2

power of a degeneration · 30.3

prefix enumeration · 23.1

product of scalar functions · 28.2

pulses · 2.2, 3.3, 8.1

pure arrays · 1.1, 3.2

quadratic algebra · 12.2

rank and multiplicative cost · 33.2

rank one · 3.2, 3.3

rank recovery · 5.1, 5.3

rank subadditivity · 2.1, 4.2

rank two · 3.3, 7.2, 35.4

rank zero · 3.2

reconstruction · 32.1

rectangle support · 2.2

rectangular multiplication · 15.3, 15.4

recursive span · 6.1

regrouping indices · 15.1

reindexing · 18.1, 18.3

residual vector · 6.1, 6.2

restriction of a table · 18.1, 20.2

restriction to a diagonal · 8.3

reversible subtraction · 19.3

right inverse of a selection · 18.3

right inverse · 5.4

row generators · 7.1

scalar transport · 4.1

scaling an output · 10.3

scaling by a nonzero rational · 25.4

scaling of slices · 17.2, 17.3

secant difference · 27.1

sharp error bound · 27.3

shear · 5.4

single-gate obstruction · 12.4

single-plane table · 34.2

singleton mode · 7.3

singleton probe · 9.2, 13.1

singular direction · 26.1

slice budget · 17.1, 17.2, 34.1

slice rank · 17.1, 20.1, 21.3, 34.1

sparse input · 9.2, 9.3

specialization · 29.3, 32.2

split algebra · 12.3, 12.4, 33.4

square nodes · 31.3

strassen algorithm · 13.2, 15.2, 33.3

strict decrease under selection · 18.3

strict product bound · 4.4, 35.3, 35.4

strict product step · 35.3, 35.4

strict saving · 32.3

strict separation of ranks · 34.2

subrank · 8.3

substitution of recipes · 10.2

support cover · 21.2, 21.4

support of sums · 8.6

support preservation · 20.3

symmetrization of matrix products · 15.3

tail inequality · 23.3

tensor powers · 14.2

term list · 2.1, 35.1

three-colored sum · 24.3, 24.4

three-part relation · 20.2

transfer principle · 5.1, 8.3

transposition of products · 13.3

triangle convention · 13.1, 15.3

triangular pivots · 7.2

triple product property · 16.1

two-peak tensor · 26.3, 29.4

unbounded rank gap · 34.2, 34.3

unit tensor · 14.2

upper certificate · 2.1, 3.1, 35.1

vertex cover · 21.2, 21.4

w tensor · 35.2, 35.3, 26.1, 26.2, 27.1, 29.3, 32.3

weighted counting · 23.2, 24.1

weighted diagonal · 8.1, 8.2, 21.3, 21.4, 34.3

zero anchor · 1.3

zero certificate · 25.1, 25.4

zero count · 23.2

-/
