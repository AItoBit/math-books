import Lean

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Model Theory

This preview opens volume F8 with chapters on relational embeddings, first-order satisfaction, and the witness test for elementarity.
The graduate curriculum allocates 450 pages to the completed volume.

# Relational embeddings

## What does an embedding preserve?

A language specifies which observations are available. In the language of
directed graphs with a single binary relation, a structure consists of a
carrier and an interpretation of that relation. An embedding identifies the
source with an induced substructure of the target. It must preserve edges,
reflect edges, and distinguish distinct vertices. We allow loops and empty
carriers in this chapter. The usual nonempty convention can be imposed on
the carrier separately.

For example, map two distinct isolated vertices to two distinct vertices
joined by an edge. The map is injective and preserves every source edge,
vacuously. It fails to reflect the target edge. Hence testing preservation
alone is inadequate, even for a graph with only two vertices.
-/

namespace MathBooks.ModelTheory

universe u v w

structure Digraph where
  Carrier : Type u
  edge : Carrier → Carrier → Prop

structure Embedding (G : Digraph.{u}) (H : Digraph.{v}) where
  map : G.Carrier → H.Carrier
  injective : ∀ {x y}, map x = map y → x = y
  edge_iff : ∀ x y, H.edge (map x) (map y) ↔ G.edge x y

/-!
Composition illustrates the role of reflection. If there is an edge between
the final images, reflect it twice, first into the intermediate graph and
then into the source. Preservation follows the reverse route. Injectivity
also composes by cancelling the outer map first.
-/

def Embedding.comp {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    (g : Embedding H K) (f : Embedding G H) : Embedding G K where
  map x := g.map (f.map x)
  injective h := f.injective (g.injective h)
  edge_iff x y :=
    (g.edge_iff (f.map x) (f.map y)).trans (f.edge_iff x y)

/-!
## From atomic observations to formulas

Use a type of variable names to keep the syntax independent of its carrier.
The fragment contains equality and edge atoms, negation and conjunction.
An assignment interprets each variable as a vertex. Its image under an
embedding interprets the same variable names in the target.

**Theorem.** A quantifier-free formula has the same truth value under an
assignment and under the image assignment.

**Proof.** Induct on the formula. The edge case is exactly preservation and
reflection. In the equality case, apply injectivity in one direction and
congruence in the other. A negation is preserved because the underlying
truth values agree. A conjunction is preserved because both components
agree. The induction works even when the carrier is empty, provided an
assignment of the given type exists.
-/

inductive Formula (Var : Type w) where
  | equal : Var → Var → Formula Var
  | edge : Var → Var → Formula Var
  | neg : Formula Var → Formula Var
  | conj : Formula Var → Formula Var → Formula Var

def Formula.eval {Var : Type w} (G : Digraph.{u})
    (s : Var → G.Carrier) : Formula Var → Prop
  | .equal x y => s x = s y
  | .edge x y => G.edge (s x) (s y)
  | .neg p => ¬ p.eval G s
  | .conj p q => p.eval G s ∧ q.eval G s

theorem quantifierFree_iff {Var : Type w} {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (s : Var → G.Carrier) (p : Formula Var) :
    p.eval H (fun x => f.map (s x)) ↔ p.eval G s := by
  induction p with
  | equal x y =>
    exact ⟨fun h => f.injective h, fun h => congrArg f.map h⟩
  | edge x y => exact f.edge_iff (s x) (s y)
  | neg p ih =>
    change (¬ p.eval H (fun x => f.map (s x))) ↔ ¬ p.eval G s
    exact ⟨fun h hp => h (ih.mpr hp), fun h hp => h (ih.mp hp)⟩
  | conj p q ihp ihq =>
    exact and_congr ihp ihq

/-!
## The boundary at existential quantifiers

Take a graph with one vertex and no loops. Embed it at `false` in the graph
on two Boolean vertices whose only edge is from `false` to `true`.
Observations involving just the image of the original vertex agree.
The target nevertheless has a witness for “this vertex has a successor”.
That witness lies outside the image. This exhibits the distinction between
an embedding and an elementary embedding.

**Exercise.** An embedding cannot lose a witness for a quantifier-free
property of one vertex. Formulate and prove the resulting one-way
implication. Explain which extra assumption gives the reverse implication.

**Solution.** Map the original witness and use the quantifier-free theorem
with a constant assignment. To go backwards, choose a preimage of the
target witness. Surjectivity supplies such a preimage. The same theorem
then reflects the property.
-/

def isolated : Digraph where
  Carrier := Unit
  edge _ _ := False

def arrow : Digraph where
  Carrier := Bool
  edge x y := x = false ∧ y = true

def isolatedIntoArrow : Embedding isolated arrow where
  map _ := false
  injective {x y} _ := by cases x; cases y; rfl
  edge_iff _ _ := by
    change (false = false ∧ false = true) ↔ False
    simp

theorem source_has_no_successor :
    ¬ ∃ y, isolated.edge () y := by
  rintro ⟨_, hy⟩
  exact hy

theorem image_has_successor :
    ∃ y, arrow.edge (isolatedIntoArrow.map ()) y :=
  ⟨true, rfl, rfl⟩

theorem exists_forward {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (p : Formula Unit) :
    (∃ x : G.Carrier, p.eval G (fun _ => x)) →
      ∃ y : H.Carrier, p.eval H (fun _ => y) := by
  rintro ⟨x, hx⟩
  exact ⟨f.map x, (quantifierFree_iff f (fun _ => x) p).mpr hx⟩

theorem exists_iff_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (surj : ∀ y, ∃ x, f.map x = y) (p : Formula Unit) :
    (∃ y : H.Carrier, p.eval H (fun _ => y)) ↔
      ∃ x : G.Carrier, p.eval G (fun _ => x) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := surj y
    exact ⟨x, (quantifierFree_iff f (fun _ => x) p).mp hy⟩
  · exact exists_forward f p


/-!
# First-order satisfaction

## Binding and the semantics of first-order formulas

The quantifier-free syntax used arbitrary variable names. We now use
natural-number indices so that a quantifier can introduce a variable without
choosing a fresh name. Index zero refers to the newest variable. When a
binder introduces a value, the old value at index i moves to index i + 1.
Thus, in a formula with two nested quantifiers, index one refers to the
outer bound variable and index zero to the inner one.

**Definition.** An environment supplies a vertex at each index. To evaluate
an existential formula, extend the environment by each candidate vertex and
ask whether some extension satisfies its body. Universal quantification
uses the same extension rule and requires every candidate to satisfy the
body. Atoms, conjunction and negation retain their earlier interpretations.
-/

inductive FirstOrder where
  | equal : Nat → Nat → FirstOrder
  | edge : Nat → Nat → FirstOrder
  | neg : FirstOrder → FirstOrder
  | conj : FirstOrder → FirstOrder → FirstOrder
  | ex : FirstOrder → FirstOrder
  | all : FirstOrder → FirstOrder

def extend {A : Type u} (s : Nat → A) (a : A) : Nat → A
  | 0 => a
  | i + 1 => s i

def FirstOrder.eval (G : Digraph.{u}) (s : Nat → G.Carrier) :
    FirstOrder → Prop
  | .equal i j => s i = s j
  | .edge i j => G.edge (s i) (s j)
  | .neg p => ¬ p.eval G s
  | .conj p q => p.eval G s ∧ q.eval G s
  | .ex p => ∃ x, p.eval G (extend s x)
  | .all p => ∀ x, p.eval G (extend s x)

/-!
Extending an environment commutes with applying a map to its values.
At zero both sides give the image of the new value. At a successor
index both sides give the image of the corresponding old value. This
identity lets us use the induction hypothesis under a quantifier.
-/

theorem map_extend {A : Type u} {B : Type v}
    (f : A → B) (s : Nat → A) (x : A) :
    (fun i => f (extend s x i)) = extend (fun i => f (s i)) (f x) := by
  funext i
  cases i <;> rfl

/-!
## Isomorphism invariance

A surjective embedding is an isomorphism onto its target. Isomorphisms
preserve and reflect the truth of every first-order formula with
parameters transported along the map.

**Proof.** Induct on the formula while keeping the environment arbitrary.
Equality uses injectivity and congruence. Edges use the defining
equivalence of an embedding. Negation and conjunction use the induction
hypotheses for their children. For an existential formula, transport a
source witness by applying the map, or use surjectivity to lift a target
witness. For a universal formula, source truth implies target truth because
each target value has a preimage. Conversely, instantiate the target
hypothesis at the image of each source value. In each quantifier case,
the environment identity above matches the assignments for the body.
-/

theorem firstOrder_iff_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (surj : ∀ y, ∃ x, f.map x = y)
    (s : Nat → G.Carrier) (p : FirstOrder) :
    p.eval H (fun i => f.map (s i)) ↔ p.eval G s := by
  induction p generalizing s with
  | equal i j =>
    exact ⟨fun h => f.injective h, fun h => congrArg f.map h⟩
  | edge i j => exact f.edge_iff (s i) (s j)
  | neg p ih =>
    exact ⟨fun h hp => h ((ih s).mpr hp), fun h hp => h ((ih s).mp hp)⟩
  | conj p q ihp ihq => exact and_congr (ihp s) (ihq s)
  | ex p ih =>
    change (∃ y, p.eval H (extend (fun i => f.map (s i)) y)) ↔
      ∃ x, p.eval G (extend s x)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := surj y
      rw [← map_extend f.map s x] at hy
      exact ⟨x, (ih (extend s x)).mp hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨f.map x, ?_⟩
      rw [← map_extend f.map s x]
      exact (ih (extend s x)).mpr hx
  | all p ih =>
    change (∀ y, p.eval H (extend (fun i => f.map (s i)) y)) ↔
      ∀ x, p.eval G (extend s x)
    constructor
    · intro h x
      have hx := h (f.map x)
      rw [← map_extend f.map s x] at hx
      exact (ih (extend s x)).mp hx
    · intro h y
      obtain ⟨x, rfl⟩ := surj y
      rw [← map_extend f.map s x]
      exact (ih (extend s x)).mpr (h x)

/-!
## Elementary embeddings and a graph-theoretic test

An embedding is elementary if it preserves and reflects the truth of every
first-order formula under every assignment. The isomorphism theorem
establishes elementarity for a surjective embedding. For general embeddings,
checking atoms is insufficient. The formula below tests whether a parameter
has an outgoing edge. Once a witness is bound at index zero, the original
parameter has index one. The atom must therefore use index one as its first
argument and index zero as its second.

**Exercise.** Explain what happens after interchanging the two indices.
For the Boolean graph from the preceding chapter, evaluate both formulas at
the image of the unique isolated vertex.

**Solution.** The interchanged atom asks whether the parameter has an incoming
edge. The parameter is false. There is an outgoing edge to true, while every
edge of the graph ends at true. The outgoing-edge formula with this parameter
is true and the incoming-edge formula with this parameter is false.
-/

def Embedding.IsElementary {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) : Prop :=
  ∀ (s : Nat → G.Carrier) (p : FirstOrder),
    p.eval H (fun i => f.map (s i)) ↔ p.eval G s

theorem Embedding.isElementary_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (surj : ∀ y, ∃ x, f.map x = y) :
    f.IsElementary :=
  firstOrder_iff_of_surjective f surj

def hasOutgoingEdge : FirstOrder := .ex (.edge 1 0)

theorem isolatedIntoArrow_not_elementary : ¬ isolatedIntoArrow.IsElementary := by
  intro elementary
  have h := (elementary (fun _ => ()) hasOutgoingEdge).mp image_has_successor
  exact source_has_no_successor h

theorem false_has_no_incoming_edge :
    ¬ (FirstOrder.ex (.edge 0 1)).eval arrow (fun _ => false) := by
  rintro ⟨_, _, h⟩
  cases h

/-!
## Composing elementary embeddings

Consider a chain of structures G, H and K with elementary embeddings f
from G into H and g from H into K. Fix a formula and an assignment in G.
Translate its parameters along f and then along g. Elementarity of g
identifies truth in K with truth in H. Elementarity of f identifies truth
in H with truth in G. The resulting equivalence is exactly the condition
for the composite to be elementary. The same argument applies to formulas
with no free variables, whenever an assignment exists.

For an example, suppose a formula asserts that two given vertices have a
common successor. A witness in K might lie outside both images. The two
elementarity hypotheses still guarantee that a witness exists in G.
They need not send the particular witness in K back into G.
-/

theorem Embedding.isElementary_comp
    {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    {f : Embedding G H} {g : Embedding H K}
    (hf : f.IsElementary) (hg : g.IsElementary) :
    (g.comp f).IsElementary := by
  intro s p
  exact (hg (fun i => f.map (s i)) p).trans (hf s p)

/-!
**Exercise.** Suppose g is elementary and the composite g after f is
elementary. Deduce that f is elementary, even when g is not surjective.

**Solution.** Start with truth in H at the image assignment. Use
elementarity of g in the direction from H to K, then elementarity of the
composite from K to G. Each comparison is an equivalence, so the chain
also runs in reverse. Surjectivity is unnecessary because the first
comparison concerns assignments already in H and their images in K.
-/

theorem Embedding.isElementary_of_comp
    {G : Digraph.{u}} {H : Digraph.{v}} {K : Digraph.{w}}
    {f : Embedding G H} {g : Embedding H K}
    (hg : g.IsElementary) (hgf : (g.comp f).IsElementary) :
    f.IsElementary := by
  intro s p
  exact (hg (fun i => f.map (s i)) p).symm.trans (hgf s p)


/-!
# The witness test for elementarity

The isolated vertex fails to be an elementary substructure of the arrow
graph because the target has a successor that cannot be replaced by
a source vertex. The Tarski–Vaught test turns this observation into a
criterion. It demands a replacement only when the target has a witness
for a first-order formula with parameters from the source.

There is an important distinction between an arbitrary witness and a
replacement. A replacement need only satisfy the same formula; it need
not map to the particular witness we started with. Surjectivity gives a
preimage for every target vertex. The witness condition asks only for
enough vertices to meet definable existence assertions.
-/

def Embedding.WitnessClosed {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) : Prop :=
  ∀ (s : Nat → G.Carrier) (p : FirstOrder),
    (∃ y, p.eval H (extend (fun i => f.map (s i)) y)) →
      ∃ x, p.eval H (extend (fun i => f.map (s i)) (f.map x))

/-!
**Theorem (Tarski–Vaught test for the graph language).** An embedding is
elementary exactly when it satisfies the witness condition.

**Proof.** For necessity, reflect the target existential assertion into
the source by elementarity. Choose its source witness. Apply elementarity
again, this time to the body with the witness in the assignment, to see
that its image satisfies the body in the target.

For sufficiency, induct on formulas, varying the assignment. Atoms use
the embedding axioms, while negation and conjunction follow from their
induction hypotheses. If an existential holds in the target, replace its
witness by the image of a source element. Reflect the body at that element
by induction. The other direction maps a source witness and uses
induction to preserve the body.

A target universal assertion restricts to images of source elements,
where induction reflects its body. For the reverse direction, suppose
the body holds for every source value but fails for a target value.
Apply witness closure to the *negation* of the body. The replacement
would contradict the source universal assertion by induction. Lean uses
classical reasoning for this last step.
-/

theorem Embedding.isElementary_iff_witnessClosed {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) : f.IsElementary ↔ f.WitnessClosed := by
  classical
  constructor
  · intro elementary s p h
    obtain ⟨x, hx⟩ := (elementary s (.ex p)).mp h
    refine ⟨x, ?_⟩
    rw [← map_extend f.map s x]
    exact (elementary (extend s x) p).mpr hx
  · intro closed s p
    induction p generalizing s with
    | equal i j =>
      exact ⟨fun h => f.injective h, fun h => congrArg f.map h⟩
    | edge i j =>
      exact f.edge_iff (s i) (s j)
    | neg p ih =>
      exact not_congr (ih s)
    | conj p q ihp ihq =>
      exact and_congr (ihp s) (ihq s)
    | ex p ih =>
      change (∃ y, p.eval H (extend (fun i => f.map (s i)) y)) ↔
        ∃ x, p.eval G (extend s x)
      constructor
      · intro h
        obtain ⟨x, hx⟩ := closed s p h
        rw [← map_extend f.map s x] at hx
        exact ⟨x, (ih (extend s x)).mp hx⟩
      · rintro ⟨x, hx⟩
        refine ⟨f.map x, ?_⟩
        rw [← map_extend f.map s x]
        exact (ih (extend s x)).mpr hx
    | all p ih =>
      change (∀ y, p.eval H (extend (fun i => f.map (s i)) y)) ↔
        ∀ x, p.eval G (extend s x)
      constructor
      · intro h x
        have hx := h (f.map x)
        rw [← map_extend f.map s x] at hx
        exact (ih (extend s x)).mp hx
      · intro h y
        apply Classical.byContradiction
        intro hy
        have counterexample : ∃ z, (FirstOrder.neg p).eval H
            (extend (fun i => f.map (s i)) z) := ⟨y, hy⟩
        obtain ⟨x, hx⟩ := closed s (.neg p) counterexample
        change ¬ p.eval H (extend (fun i => f.map (s i)) (f.map x)) at hx
        rw [← map_extend f.map s x] at hx
        exact hx ((ih (extend s x)).mpr (h x))

/-!
## Worked exercise: apply the witness test directly

**Exercise.** Use the edge from false to true to disprove witness closure
for the isolated-vertex embedding. Specify the formula *inside* the
existential quantifier.

**Hint.** Index zero is reserved for the candidate witness. Which index
names the old vertex?

**Solution.** Let every old index name the unique source vertex. In the
extended target environment the body `edge 1 0` is true with witness
true. A witness in the image would have to be false, so the body would
require an edge from false to false. The only edge from false ends at
true, giving a contradiction.
-/

theorem isolatedIntoArrow_not_witnessClosed : ¬ isolatedIntoArrow.WitnessClosed := by
  intro closed
  have witness : ∃ y, (FirstOrder.edge 1 0).eval arrow
      (extend (fun _ => isolatedIntoArrow.map ()) y) :=
    ⟨true, rfl, rfl⟩
  obtain ⟨x, hx⟩ := closed (fun _ => ()) (.edge 1 0) witness
  have impossible : false = true := hx.2
  cases impossible

/-!
## A formula uses only finitely many parameters

An environment assigns a value to every natural-number index, even when
a formula mentions only two indices. To prove that the extra values do
not affect truth, give each formula a *parameter bound*. For an atom,
take one plus its largest index. Negation keeps the bound, and a
conjunction takes the larger of its two bounds. For a quantifier, index
zero in the body is assigned by the quantifier, and each remaining
index refers to an index one smaller in the original environment.
Subtract one from the bound of the body, with subtraction truncated
at zero.

For example, the body of “vertex zero has a successor” is the atom
with indices one and zero. Its bound is two. The existential quantifier
reduces the bound to one. Likewise, quantifying over the two indices of
an edge atom gives a sentence whose bound is zero.

**Parameter agreement lemma.** If two environments agree on all indices
strictly below the parameter bound, the formula has the same truth
value in both.

**Proof.** Induct on the formula. The two indices of an atom lie below
its bound, so substitute the two agreeing values. For a negation apply
the induction hypothesis to its body. For a conjunction restrict
agreement to each component's bound. For a quantifier, extend the two
environments with the same value. They now agree at index zero.
A positive index in the bound of the body has the form k + 1, where k
is below the original parameter bound, so they agree there as well.
Apply the induction hypothesis with this extended agreement. An
existential witness therefore works in both environments, and the two
universal assertions agree at every possible value.
-/

def FirstOrder.parameterBound : FirstOrder → Nat
  | .equal i j | .edge i j => max i j + 1
  | .neg p => p.parameterBound
  | .conj p q => max p.parameterBound q.parameterBound
  | .ex p | .all p => p.parameterBound - 1

private theorem extend_agree_below {A : Type u} {s t : Nat → A}
    {n : Nat} (agree : ∀ i < n - 1, s i = t i) (a : A) :
    ∀ i < n, extend s a i = extend t a i := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact agree i (by omega)

theorem FirstOrder.eval_iff_of_agree_below (p : FirstOrder) (G : Digraph.{u})
    (s t : Nat → G.Carrier) (agree : ∀ i < p.parameterBound, s i = t i) :
    p.eval G s ↔ p.eval G t := by
  induction p generalizing s t with
  | equal i j =>
    change ∀ k < max i j + 1, s k = t k at agree
    change (s i = s j) ↔ (t i = t j)
    rw [agree i (by omega), agree j (by omega)]
  | edge i j =>
    change ∀ k < max i j + 1, s k = t k at agree
    change G.edge (s i) (s j) ↔ G.edge (t i) (t j)
    rw [agree i (by omega), agree j (by omega)]
  | neg p ih =>
    exact not_congr (ih s t agree)
  | conj p q ihp ihq =>
    change ∀ i < max p.parameterBound q.parameterBound, s i = t i at agree
    exact and_congr
      (ihp s t (fun i hi => agree i (by omega)))
      (ihq s t (fun i hi => agree i (by omega)))
  | ex p ih =>
    change (∃ a, p.eval G (extend s a)) ↔ ∃ a, p.eval G (extend t a)
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (ih _ _ (extend_agree_below agree a)).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, (ih _ _ (extend_agree_below agree a)).mpr ha⟩
  | all p ih =>
    change (∀ a, p.eval G (extend s a)) ↔ ∀ a, p.eval G (extend t a)
    exact ⟨fun h a => (ih _ _ (extend_agree_below agree a)).mp (h a),
      fun h a => (ih _ _ (extend_agree_below agree a)).mpr (h a)⟩

/-!
**Exercise.** Show that the sentence “there is at least one edge” has
the same truth value under any two starting assignments in the same
graph.

**Solution.** Use two existential quantifiers over the atom with
indices one and zero. Its parameter bound is zero, so the agreement
hypothesis has no cases. The result concerns assignments that exist.
With an empty carrier there is no assignment from the natural numbers,
so this lemma alone does not supply a semantics of sentences on empty
graphs.
-/

theorem exists_edge_ignores_assignment (G : Digraph.{u})
    (s t : Nat → G.Carrier) :
    (FirstOrder.ex (.ex (.edge 1 0))).eval G s ↔
      (FirstOrder.ex (.ex (.edge 1 0))).eval G t := by
  apply FirstOrder.eval_iff_of_agree_below
  intro i hi
  change i < 0 at hi
  exact (Nat.not_lt_zero i hi).elim

end MathBooks.ModelTheory

#print axioms MathBooks.ModelTheory.Embedding.isElementary_iff_witnessClosed
#print axioms MathBooks.ModelTheory.isolatedIntoArrow_not_witnessClosed
#print axioms MathBooks.ModelTheory.FirstOrder.eval_iff_of_agree_below
