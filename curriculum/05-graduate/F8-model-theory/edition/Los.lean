/-!
# From local witnesses to one model

Try building a graph from a thousand graphs on different sets of vertices. One natural idea is to take a tuple of vertices, one in each graph, and declare two tuples adjacent when most coordinates say yes. On an odd number of indices a majority always chooses a side. Can it support the logical laws?

Take three indices. A first observation holds at the first and second, a second at the second and third. Both win a majority, but their conjunction loses. An acceptable rule must keep the intersection of any two winning sets. It must also accept a larger set whenever it accepts a smaller one, and it must decide between each set and its complement. These are exactly the demands that appeared in our discussion of ultrafilters.

## A calculus of large sets

We represent a subset of I by a predicate. The set where P holds is large when U.large P is true. The field called complement packs two facts into an equivalence. A large set and its complement cannot both be large, and one of them must be. With the full set large this excludes the empty set.

We shall calculate with predicates directly. Suppose P and Q agree on a large set S. To transfer largeness from P to Q, intersect P with S and use upward closure. To go back interchange P and Q. This small argument is what permits an operation on representatives to pass to a quotient.
-/

namespace MathBooks.ModelTheory.Products

structure Vote (I : Type) where
  large : (I → Prop) → Prop
  full : large (fun _ => True)
  up : ∀ {P Q}, (∀ i, P i → Q i) → large P → large Q
  meet : ∀ {P Q}, large P → large Q → large (fun i => P i ∧ Q i)
  complement : ∀ P, large (fun i => ¬ P i) ↔ ¬ large P

variable {I : Type} (U : Vote I)

theorem intersect (P Q : I → Prop) :
    U.large (fun i => P i ∧ Q i) ↔ U.large P ∧ U.large Q :=
  ⟨fun h => ⟨U.up (fun _ a => a.1) h, U.up (fun _ a => a.2) h⟩,
   fun h => U.meet h.1 h.2⟩

theorem transfer {S P Q : I → Prop} (big : U.large S)
    (agreement : ∀ i, S i → (P i ↔ Q i)) : U.large P ↔ U.large Q :=
  ⟨fun h => U.up (fun i a => (agreement i a.1).mp a.2) (U.meet big h),
   fun h => U.up (fun i a => (agreement i a.1).mpr a.2) (U.meet big h)⟩

/-!
## Where the witnesses come from

Fix a nonempty set Aᵢ at each index. Let R describe a local condition on its elements. The set of indices with a solution is large precisely when there is a single function whose values solve the problem on a large set.

One direction is easy. A chosen function supplies a local witness wherever it succeeds. In the other direction we cannot choose a solution everywhere. Instead choose a value that solves the problem whenever a solution exists. At an index with no solution any default value will do. Classical choice collects these individual decisions into a function. Notice exactly where nonemptiness enters.

To handle a universal assertion, reverse the question. If universal success fails on a large set, there is a large set of local counterexamples. The construction just given selects one function witnessing failure on a large set. That contradicts success on a large set for every function, by the complement rule. In the other direction specialize the local universal assertions to the proposed function.
-/

theorem witnesses {A : I → Type} (d : ∀ i, A i) (R : ∀ i, A i → Prop) :
    U.large (fun i => ∃ a, R i a) ↔
      ∃ f : ∀ i, A i, U.large (fun i => R i (f i)) := by
  constructor
  · intro h
    have localChoice (i : I) : ∃ a, (∃ b, R i b) → R i a := by
      by_cases e : ∃ b, R i b
      · exact ⟨Classical.choose e, fun _ => Classical.choose_spec e⟩
      · exact ⟨d i, fun t => False.elim (e t)⟩
    exact ⟨fun i => Classical.choose (localChoice i),
      U.up (fun i => Classical.choose_spec (localChoice i)) h⟩
  · rintro ⟨f, h⟩
    exact U.up (fun i hi => ⟨f i, hi⟩) h

theorem everyChoice {A : I → Type} (d : ∀ i, A i) (R : ∀ i, A i → Prop) :
    U.large (fun i => ∀ a, R i a) ↔
      ∀ f : ∀ i, A i, U.large (fun i => R i (f i)) := by
  constructor
  · exact fun h f => U.up (fun i hi => hi (f i)) h
  · intro h
    apply Classical.byContradiction
    intro bad
    have counter : U.large (fun i => ∃ a, ¬ R i a) := by
      refine U.up ?_ ((U.complement _).mpr bad)
      intro i e
      exact Classical.byContradiction fun hn =>
        e (fun a => Classical.byContradiction (fun na => hn ⟨a, na⟩))
    obtain ⟨f, hf⟩ := (witnesses U d (fun i a => ¬ R i a)).mp counter
    exact (U.complement (fun i => R i (f i))).mp hf (h f)

/-!
## Equality has to be earned

Should our vertices simply be functions? Take the rule that pays attention only to coordinate zero. Two functions agreeing at zero ought to count as equal. Literal function equality would still inspect every other coordinate. We must identify the two functions before evaluating formulas that contain equality.

Write x ∼ y if the coordinates where x and y agree form a large set. Reflexivity uses the full set. Symmetry reverses each equality. For transitivity intersect the two agreement sets, then compose equalities there. The type called Setoid packages this equivalence relation. The quotient has one point for each class.

To decide an edge, choose representatives x and y and test the set where there is an edge from x to y. If both representatives change, the old and new tests agree on the intersection of their two agreement sets. Transfer shows they give the same answer. The operation Quotient.lift₂ asks us to provide exactly that justification. The command propext turns an equivalence of propositions into an equality of propositions.
-/

variable (G : I → Digraph.{0})

abbrev SectionOf := ∀ i, (G i).Carrier

def agreement : Setoid (SectionOf G) where
  r x y := U.large (fun i => x i = y i)
  iseqv := {
    refl := fun _ => U.up (fun _ _ => rfl) U.full
    symm := fun h => U.up (fun _ e => Eq.symm e) h
    trans := fun h k =>
      U.up (fun _ e => Eq.trans e.1 e.2) (U.meet h k) }

def product : Digraph.{0} where
  Carrier := Quotient (agreement U G)
  edge := Quotient.lift₂
    (fun x y => U.large (fun i => (G i).edge (x i) (y i)))
    (by
      intro x y a b hx hy
      have sx : U.large (fun i => x i = a i) := hx
      have sy : U.large (fun i => y i = b i) := hy
      apply propext
      apply transfer U (U.meet sx sy)
      intro i e
      rw [e.1, e.2])

def point (x : SectionOf G) : (product U G).Carrier :=
  Quotient.mk (agreement U G) x

theorem represented (z : (product U G).Carrier) :
    ∃ x, point U G x = z := by
  change Quotient (agreement U G) at z
  exact Quotient.inductionOn z (fun x => ⟨x, rfl⟩)

/-!
## Łoś's theorem for directed graphs

Think of an assignment as a table. Row j gives a representative for variable j. Column i is an assignment in the ith graph. Reading the rows as quotient points gives a single assignment in the product. Our theorem says that the product satisfies a formula at this assignment exactly when a large set of columns satisfies it locally.

**Proof.** Induct on the formula with the entire table free to vary. Equality of two rows in the quotient is their agreement on a large set. An edge is defined by its coordinate test. Complement and intersection take care of the Boolean operations.

For an existential quantifier, represent a witness by a row. Place it above the old table at position zero. The new column at any index is the corresponding old column extended by that row entry. Apply induction to the enlarged table and use the witnesses theorem. Conversely that theorem constructs the required row. For a universal quantifier use the everyChoice theorem. Testing every row suffices because every quotient point has a representative.
-/

def column (s : Nat → SectionOf G) (i : I) (j : Nat) := s j i

theorem newColumn (s : Nat → SectionOf G) (x : SectionOf G) (i : I) :
    column G (extend s x) i = extend (column G s i) (x i) := by
  funext j
  cases j <;> rfl

theorem los (d : SectionOf G) (p : FirstOrder) (s : Nat → SectionOf G) :
    p.eval (product U G) (fun j => point U G (s j)) ↔
      U.large (fun i => p.eval (G i) (column G s i)) := by
  induction p generalizing s with
  | equal j k =>
    change Quotient.mk (agreement U G) (s j) =
      Quotient.mk (agreement U G) (s k) ↔ _
    exact ⟨Quotient.exact, fun h =>
      Quotient.sound (s := agreement U G) (a := s j) (b := s k) h⟩
  | edge j k => exact Iff.rfl
  | neg p ih =>
    simp only [FirstOrder.eval, U.complement, ih]
  | conj p q ihp ihq =>
    simp only [FirstOrder.eval, intersect, ihp, ihq]
  | ex p ih =>
    simp only [FirstOrder.eval, witnesses U d]
    have step (x : SectionOf G) := ih (extend s x)
    simp only [map_extend, newColumn] at step
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := represented U G z
      exact ⟨x, (step x).mp hz⟩
    · rintro ⟨x, hx⟩
      exact ⟨point U G x, (step x).mpr hx⟩
  | all p ih =>
    simp only [FirstOrder.eval, everyChoice U d]
    have step (x : SectionOf G) := ih (extend s x)
    simp only [map_extend, newColumn] at step
    constructor
    · exact fun h x => (step x).mp (h (point U G x))
    · intro h z
      obtain ⟨x, rfl⟩ := represented U G z
      exact (step x).mpr (h x)

/-!
## A compactness argument you can run

Let J index requests, each given by a graph formula. Suppose that for each finite list of requests we have a graph and a single assignment satisfying every request on that list. Even formulas with free variables are permitted, so the single assignment matters. Our goal is to satisfy all requests simultaneously.

The one ingredient we take as input is a fine ultrafilter on the lists. Fineness says that the lists containing any particular request form a large set. Why should those sets fit together? Requiring a list to contain several entries is harmless. The list of those entries is an example. Thus every finite intersection is nonempty. The extension argument in the compactness chapter gives the required ultrafilter. Below its existence remains an explicit hypothesis.

**Proof.** Form the product of the supplied graphs. For variable j take the row whose entry at each list is the value assigned to j there. The zeroth row also provides the defaults needed for the quantifiers. For each request the successful indices include the large set of lists containing that request. By upward closure the successful set is large. Apply Łoś's theorem to the same table for every request.
-/

theorem assemble {J : Type} (request : J → FirstOrder)
    (V : Vote (List J)) (fine : ∀ j, V.large (fun l => j ∈ l))
    (H : List J → Digraph.{0}) (a : ∀ l, Nat → (H l).Carrier)
    (localTruth : ∀ l, ∀ j ∈ l, (request j).eval (H l) (a l)) :
    ∃ K : Digraph.{0}, ∃ b : Nat → K.Carrier,
      ∀ j, (request j).eval K b := by
  let table : Nat → SectionOf H := fun n l => a l n
  refine ⟨product V H, fun n => point V H (table n), ?_⟩
  intro j
  apply (los V H (table 0) (request j) table).mpr
  exact V.up (fun l hj => localTruth l j hj) (fine j)

/-!
**Exercise.** If the set of requests is infinite, could a rule attending only to one list be fine?

**Solution.** Pick a request absent from that finite list. Its cone misses the chosen list, so the rule rejects the cone. In contrast, for finitely many requests one list containing every request works. The difference identifies the exact step at which compactness for an infinite collection goes beyond checking a single finite example.
-/

end MathBooks.ModelTheory.Products
