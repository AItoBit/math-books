import Init

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Model Theory

[Course and library proofs](books/ModelTheory/) · [PDF](books/ModelTheory/ModelTheory.pdf) · [EPUB](books/ModelTheory/ModelTheory.epub)

## How to use this volume

Suppose you enlarge a graph. Every old edge remains, every missing edge between old vertices is still missing, and yet a statement about an old vertex becomes true for the first time. What can a formula see that the old drawing cannot? This question will take us from a single arrow to the distinction between an embedding and an elementary embedding. The same distinction eventually lets us build models much larger than the ones we started with.

Start with the mathematics. In the opening chapters the argument in words comes before its Lean rendering. You can read the prose straight through. In the second part we change from directed graphs to general languages, and then to examples drawn from order, algebra and arithmetic. Each chapter has a corresponding source in the proof companion. After that tour we prove Łoś's theorem and compactness for graph formulas from the ground up, including the construction of a fine ultrafilter. The closing workshops return to three points at which a hidden quantifier could change the answer.

## Mathematical conventions

A set is a collection of objects. The expression x ∈ A means that x belongs to A. The empty set has no elements. A subset of A contains only elements of A. Intersection requires simultaneous membership and union requires membership in at least one set. A family indexed by I supplies one object for each i ∈ I. A tuple is an ordered family, so repetitions matter. A relation on ordered pairs declares which pairs are related. It need not treat its two coordinates symmetrically.

A function assigns one output to every input. A function is injective when equal outputs force equal inputs and surjective when every target element occurs as an output. A bijection has both properties. Two sets have the same cardinality if there is a bijection between them. A countable set has at most as many elements as the natural numbers, which start at zero. In arguments about infinite sets we use classical logic and choice.

## Statements, witnesses and notation

A proposition is a statement that can be true or false. An implication P → Q rules out the case in which P is true and Q is false. Equivalence P ↔ Q means both implications. Negation ¬P denies P, conjunction P ∧ Q requires both statements and disjunction P ∨ Q allows either or both. To prove ∀ x, P x, reason about an arbitrary x. To prove ∃ x, P x, supply an x and a proof of its property. For instance, the claim that every natural number has a larger one allows the witness to depend on the input. It gives no single natural number larger than every other one.

Our first examples sometimes allow an empty carrier. An environment assigning a vertex to every natural number exists only in a nonempty graph. In particular, statements universally quantified over such environments are vacuous in an empty graph. The general discussion of models of theories uses nonempty carriers unless it explicitly says otherwise. This distinction matters for quantified formulas.

## The first Lean listing

Lean treats a type as a domain of objects. Writing x followed by a colon and a type declares x to belong to it. Prop is the type of propositions. A structure groups data and laws into named fields. A definition introduces a construction and a theorem supplies a term of the asserted proposition. In a proof introduced by the word by, intro takes a hypothesis, exact supplies a proof, and cases splits a definition into its possible forms. The instruction rfl closes an equality when both sides reduce to the same expression. Induction treats the constructors of a recursively built object and supplies earlier cases for its immediate parts.

The compiled teaching file and the Mathlib readings play different roles. The former develops our graph examples, the compactness proof and the workshops. The latter are credited library sources for general signatures and applications. They are reproduced in their original order within each module. Their line numbers let you recover a definition without reading every implementation detail. Results quoted from those modules belong to the named Mathlib authors.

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

theorem extend_agree_below {A : Type u} {s t : Nat → A}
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


/-!
# Finite structures and their elementary extensions

## Naming all the vertices

Let a graph have three vertices, named by parameters $a$, $b$ and $c$.
Inside the graph the assertion “there is a vertex different from all of
$a$, $b$ and $c$” is false. Add a fourth vertex and the assertion becomes
true, regardless of which edges touch the new vertex. The obstruction is
already visible in the equality part of the language.

The same argument works with any finite list of parameters that covers
the source carrier. The list may repeat a vertex. Repeating an inequality
does not change its meaning, and an enumeration with repetitions is often
easier to obtain than a bijection with a set of indices.

We build the body of the assertion from a list of old environment indices.
Index zero in the extended environment denotes the candidate vertex.
Each old index $i$ has moved to $i+1$. Thus one conjunct compares index zero
with index $i+1$. For the empty list we use the always-true atom that
compares index zero with itself. At this point the candidate has already
been assigned, so the atom has a value even when the list is empty.
-/

def FirstOrder.avoids : List Nat → FirstOrder
  | [] => .equal 0 0
  | i :: rest => .conj (.neg (.equal 0 (i + 1))) (avoids rest)

/-!
**Lemma.** With candidate $x$ in slot zero, the avoidance formula holds
exactly when $x$ differs from the parameter at every listed old index.

**Proof.** For an empty list there are no inequalities, and $x=x$ holds.
For a nonempty list, the first conjunct states the inequality for the head.
By induction the remaining conjuncts express all inequalities for the tail.
Together these are precisely the inequalities for the whole list.
-/

theorem FirstOrder.eval_avoids_iff {G : Digraph.{u}} (s : Nat → G.Carrier)
    (x : G.Carrier) (indices : List Nat) :
    (avoids indices).eval G (extend s x) ↔ ∀ i ∈ indices, x ≠ s i := by
  induction indices with
  | nil =>
    change x = x ↔ ∀ i ∈ ([] : List Nat), x ≠ s i
    simp
  | cons j rest ih =>
    change (x ≠ s j ∧ (avoids rest).eval G (extend s x)) ↔
      ∀ i ∈ j :: rest, x ≠ s i
    rw [ih]
    constructor
    · intro h i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h.1
      · exact h.2 i hi
    · intro h
      exact ⟨h j (List.mem_cons_self ..), fun i hi => h i (List.mem_cons_of_mem _ hi)⟩

/-!
## Why a finite graph has no proper elementary extension

**Theorem.** Let the source of an elementary graph embedding have a finite,
nonempty carrier. Then the embedding is surjective.

**Proof.** Enumerate the carrier in a list. Extend this list to an
environment by using a fixed source vertex at indices past the end.
The indices in the list range from zero up to one less than its length.

Suppose a target vertex has no preimage. It differs from the image of
every listed source vertex, so it satisfies the avoidance formula in the
target. By elementarity there is a source vertex satisfying the same
formula with the source environment. The enumeration contains that vertex
at some listed index. At this index the formula says the vertex differs
from itself, which is impossible.

The formal theorem takes the covering list and the fallback vertex
explicitly. The fallback matters because the present syntax uses total
environments on natural-number indices. The usual nonempty convention
for first-order structures supplies such a vertex.
-/

theorem Embedding.surjective_of_finite_source {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (elementary : f.IsElementary)
    (vertices : List G.Carrier) (covers : ∀ x, x ∈ vertices) (fallback : G.Carrier) :
    ∀ y : H.Carrier, ∃ x : G.Carrier, f.map x = y := by
  classical
  intro y
  apply Classical.byContradiction
  intro outside
  let s : Nat → G.Carrier := fun i => vertices.getD i fallback
  let indices := List.range vertices.length
  have target : (FirstOrder.ex (.avoids indices)).eval H (fun i => f.map (s i)) := by
    refine ⟨y, (FirstOrder.eval_avoids_iff _ _ _).mpr ?_⟩
    intro i _ hy
    exact outside ⟨s i, hy.symm⟩
  obtain ⟨x, hx⟩ := (elementary s (.ex (.avoids indices))).mp target
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp (covers x)
  have hs : s i = x := by
    simp [s, List.getD, List.getElem?_eq_getElem hi, hxi]
  exact (FirstOrder.eval_avoids_iff _ _ _).mp hx i (List.mem_range.mpr hi) hs.symm

/-!
**Exercise.** Suppose an embedding has a finite nonempty source. Show that
it is elementary exactly when it is surjective. Then decide whether a graph
on two vertices can embed elementarily into a graph on three vertices.

**Solution.** Forwards, apply the finite-source theorem. Backwards, use
isomorphism invariance from Chapter 2. In the two-versus-three case an
embedding is injective, so its image contains exactly two vertices. The
third vertex cannot have a preimage. Hence the embedding is not elementary,
independently of the edges of either graph.

**Scope note.** For an empty source, the current predicate quantifies over
environments that do not exist. It is then vacuous. To treat the empty
carrier as a full first-order structure one needs a semantics that can
interpret closed sentences using the empty environment. This convention
does not enter the finite-source theorem above.
-/

theorem Embedding.elementary_iff_surjective_of_finite_source
    {G : Digraph.{u}} {H : Digraph.{v}} (f : Embedding G H)
    (vertices : List G.Carrier) (covers : ∀ x, x ∈ vertices) (fallback : G.Carrier) :
    f.IsElementary ↔ ∀ y : H.Carrier, ∃ x : G.Carrier, f.map x = y :=
  ⟨fun h => f.surjective_of_finite_source h vertices covers fallback,
    f.isElementary_of_surjective⟩

/-!
Here is the two-to-three example in Lean. The enlarged graph keeps the
Boolean vertices as `some false` and `some true`, and uses `none` for
the new isolated vertex. Its only edge is the old arrow. The inclusion
is an embedding by construction. The conclusion follows by applying
the finite-source theorem to the explicit two-element list.
-/

def arrowWithIsolated : Digraph where
  Carrier := Option Bool
  edge x y := x = some false ∧ y = some true

def arrowIntoLarger : Embedding arrow arrowWithIsolated where
  map := some
  injective := Option.some.inj
  edge_iff x y := by
    change (some x = some false ∧ some y = some true) ↔ (x = false ∧ y = true)
    exact ⟨fun h => ⟨Option.some.inj h.1, Option.some.inj h.2⟩,
      fun h => ⟨congrArg some h.1, congrArg some h.2⟩⟩

theorem arrowIntoLarger_not_elementary : ¬ arrowIntoLarger.IsElementary := by
  intro elementary
  have covers : ∀ b : Bool, b ∈ ([false, true] : List Bool) := by
    intro b
    cases b <;> simp
  obtain ⟨b, hb⟩ := arrowIntoLarger.surjective_of_finite_source elementary
    [false, true] covers false none
  change some b = none at hb
  cases hb

/-!
# Back and forth

An isomorphism settles every first-order question at once. But a formula
with only a few nested quantifiers can inspect only a few additional
vertices along any branch of its syntax. We can compare structures at
this smaller scale by asking whether each choice of a new vertex can be
matched in the other structure.

**Quantifier rank.** Atoms have rank zero. Negation leaves the rank
unchanged. Conjunction takes the maximum of the two ranks: a conjunction
tests both parts on the same assignment, starting each part from that
assignment. An existential or universal quantifier adds one. For example,
“every vertex has a successor” has rank two, while the conjunction of
two assertions about named vertices has rank zero.

We build a relation on pairs of assignments. At every depth the assignments
must agree on equality and edges. At positive depth they must satisfy
two extension conditions. For each vertex chosen in the left graph there
must be a matching vertex on the right, and for each vertex chosen on the
right there must be one on the left. The extended assignments then have to
satisfy the relation at one smaller depth. The matching vertex can depend
on both current assignments and on the vertex just chosen.
-/

def FirstOrder.rank : FirstOrder → Nat
  | .equal _ _ => 0
  | .edge _ _ => 0
  | .neg p => p.rank
  | .conj p q => max p.rank q.rank
  | .ex p => p.rank + 1
  | .all p => p.rank + 1

def AtomicAgreement {G : Digraph.{u}} {H : Digraph.{v}}
    (s : Nat → G.Carrier) (t : Nat → H.Carrier) : Prop :=
  (∀ i j, (s i = s j) ↔ (t i = t j)) ∧
  (∀ i j, G.edge (s i) (s j) ↔ H.edge (t i) (t j))

def BackAndForth (G : Digraph.{u}) (H : Digraph.{v}) :
    Nat → (Nat → G.Carrier) → (Nat → H.Carrier) → Prop
  | 0, s, t => AtomicAgreement (G := G) (H := H) s t
  | n + 1, s, t =>
    AtomicAgreement (G := G) (H := H) s t ∧
    (∀ x, ∃ y, BackAndForth G H n (extend s x) (extend t y)) ∧
    (∀ y, ∃ x, BackAndForth G H n (extend s x) (extend t y))

theorem atomicAgreement_of_backAndForth {G : Digraph.{u}} {H : Digraph.{v}}
    {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : BackAndForth G H n s t) :
    AtomicAgreement (G := G) (H := H) s t := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

/-!
**Theorem.** Assignments that satisfy the back-and-forth conditions for
n more choices agree on every formula of rank at most n.

**Proof.** Induct on the formula with arbitrary assignments and arbitrary n.
Atomic agreement supplies both directions in the base cases. Negation uses
the equivalence given by induction. In a conjunction, each conjunct has
rank at most that of the whole. For an existential formula, n is positive.
Take a witness on whichever side satisfies the existential, match it by
the relevant extension condition, and apply induction to its body. The
body has rank at most n minus one. For a universal formula, start with
an arbitrary vertex on the side where the universal statement must be
proved. Match that vertex on the side where the universal statement is
known, then transport truth of the body back to the chosen vertex.
-/

theorem FirstOrder.eval_iff_of_backAndForth
    {G : Digraph.{u}} {H : Digraph.{v}}
    (p : FirstOrder) {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : BackAndForth G H n s t) (bound : p.rank ≤ n) :
    p.eval G s ↔ p.eval H t := by
  induction p generalizing n s t with
  | equal i j => exact (atomicAgreement_of_backAndForth h).1 i j
  | edge i j => exact (atomicAgreement_of_backAndForth h).2 i j
  | neg p ih =>
    exact not_congr (ih h bound)
  | conj p q ihp ihq =>
    exact and_congr (ihp h (Nat.le_trans (Nat.le_max_left _ _) bound))
      (ihq h (Nat.le_trans (Nat.le_max_right _ _) bound))
  | ex p ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ n =>
      change (∃ x, p.eval G (extend s x)) ↔ ∃ y, p.eval H (extend t y)
      have depth : p.rank ≤ n := Nat.le_of_succ_le_succ bound
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hxy⟩ := h.2.1 x
        exact ⟨y, (ih hxy depth).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hxy⟩ := h.2.2 y
        exact ⟨x, (ih hxy depth).mpr hy⟩
  | all p ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ bound)
    | succ n =>
      change (∀ x, p.eval G (extend s x)) ↔ ∀ y, p.eval H (extend t y)
      have depth : p.rank ≤ n := Nat.le_of_succ_le_succ bound
      constructor
      · intro hall y
        obtain ⟨x, hxy⟩ := h.2.2 y
        exact (ih hxy depth).mp (hall x)
      · intro hall x
        obtain ⟨y, hxy⟩ := h.2.1 x
        exact (ih hxy depth).mpr (hall y)

/-!
**Worked example.** Compare the isolated graph with the Boolean arrow
graph from Chapter 1. Assign every variable to the unique vertex on the
left and to false on the right. These assignments agree on all atoms:
every variable equals every other, and neither named vertex has a loop.
One more choice exposes a difference. The right-hand player chooses true,
which is the endpoint of an edge from false. The only response on the left
has no edge from the previously named vertex. Equivalently, the formula
with rank one that asks for a successor distinguishes these assignments.
-/

theorem isolated_arrow_round_zero :
    BackAndForth isolated arrow 0 (fun _ => ()) (fun _ => false) := by
  refine ⟨fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro i j
  change False ↔ (false = false ∧ false = true)
  exact ⟨False.elim, fun h => Bool.noConfusion h.2⟩

theorem isolated_arrow_not_round_one :
    ¬ BackAndForth isolated arrow 1 (fun _ => ()) (fun _ => false) := by
  intro h
  have agree := hasOutgoingEdge.eval_iff_of_backAndForth h (by decide)
  exact source_has_no_successor (agree.mpr image_has_successor)

/-!
**Exercise.** Prove that every pair satisfying the conditions for n + 1
choices also satisfies them for n choices. Why is it insufficient to
take only the atomic-agreement component when n is positive?

**Solution.** Induct on n, keeping the two assignments arbitrary. For
n equal to zero, atomic agreement is the whole requirement. At a successor,
retain atomic agreement and use the existing two extension conditions to
select matching vertices. The induction hypothesis reduces the depth
required of each extended pair. Atomic agreement alone does not provide
any matching witnesses, as the Boolean arrow example demonstrates.
-/

theorem BackAndForth.weaken {G : Digraph.{u}} {H : Digraph.{v}}
    {n : Nat} {s : Nat → G.Carrier} {t : Nat → H.Carrier}
    (h : BackAndForth G H (n + 1) s t) : BackAndForth G H n s t := by
  induction n generalizing s t with
  | zero => exact h.1
  | succ n ih =>
    refine ⟨h.1, ?_, ?_⟩
    · intro x
      obtain ⟨y, hxy⟩ := h.2.1 x
      exact ⟨y, ih hxy⟩
    · intro y
      obtain ⟨x, hxy⟩ := h.2.2 y
      exact ⟨x, ih hxy⟩


/-!
# Signatures, terms, and atomic formulas

Why can an embedding of graphs be checked by comparing edges, while an
embedding of rings also has to respect addition? The graph language
contains a relation symbol. The ring language also contains function
symbols that can build new expressions from existing ones. For example,
the assertion that an element is idempotent involves the term formed by
multiplying the element by itself, followed by an equality test.

A one-sorted signature lists its function symbols and its relation
symbols. Each symbol has a finite arity, the number of arguments it
takes. A constant is a function symbol of arity zero. We let equality
belong to the logic itself, so it is always interpreted as equality of
elements. For example, the usual language of rings has two binary
function symbols for addition and multiplication, one unary function
symbol for additive inverse, two constants, and no relation symbols.
The ring laws would be additional assertions about that signature.
-/

structure Signature where
  Func : Type u
  Rel : Type v
  funcArity : Func → Nat
  relArity : Rel → Nat

structure Interpretation (L : Signature.{u, v}) (A : Type w) where
  func : (f : L.Func) → (Fin (L.funcArity f) → A) → A
  rel : (r : L.Rel) → (Fin (L.relArity r) → A) → Prop

/-!
An interpretation specifies an operation for each function symbol and a
predicate for each relation symbol. The type `Fin n → A` represents an
ordered tuple of length n. In particular there is exactly one empty
tuple, so a nullary function picks a single value. A nullary relation
instead picks a proposition. We keep the carrier separate from the
interpretation so the same carrier can support several structures.

A term is a variable or an application of a function symbol to a tuple
of smaller terms. To evaluate a term, read the value of a variable from
the assignment, or evaluate the argument terms before applying the
interpreted operation. No relation symbol occurs inside a term.
-/

inductive Term (L : Signature.{u, v}) where
  | var : Nat → Term L
  | app (f : L.Func) : (Fin (L.funcArity f) → Term L) → Term L

def Term.eval {L : Signature.{u, v}} {A : Type w}
    (M : Interpretation L A) (s : Nat → A) : Term L → A
  | .var i => s i
  | .app f args => M.func f (fun i => (args i).eval M s)

/-!
## Transporting the value of a term

Suppose a map h from the carrier of M to the carrier of N respects each
basic operation. That is, applying h to the output of an operation of M
gives the same result as applying the corresponding operation of N to
the images of the inputs. Must it respect a nested expression such as
the product of x + 1 and y + 1?

**Theorem.** Evaluation of every term commutes with such a map.

**Proof.** A variable has the claimed value by the definition of the
transported assignment. For an application, first commute the map with
the basic operation at the root of the term. For each argument position,
the induction hypothesis identifies the mapped value of that argument
with its value under the transported assignment. Pointwise equality
identifies the whole argument tuple. The proof also covers constants,
whose argument tuple has no positions.
-/

universe z

theorem Term.eval_map {L : Signature.{u, v}} {A : Type w} {B : Type z}
    {M : Interpretation L A} {N : Interpretation L B} (h : A → B)
    (preserves : ∀ f xs, h (M.func f xs) = N.func f (fun i => h (xs i)))
    (s : Nat → A) (t : Term L) :
    h (t.eval M s) = t.eval N (fun i => h (s i)) := by
  induction t with
  | var i => rfl
  | app f args ih =>
    change h (M.func f (fun i => (args i).eval M s)) =
      N.func f (fun i => (args i).eval N (fun j => h (s j)))
    rw [preserves]
    exact congrArg (N.func f) (funext ih)

/-!
## Atomic truth and injectivity

An atomic formula either equates two terms or applies a relation symbol
to a tuple of terms. An embedding must respect the basic operations,
preserve and reflect the basic relations, and be injective.

**Theorem.** Atomic formulas have the same truth value under a source
assignment and its image under an embedding.

**Proof.** For equality, the term theorem identifies each target term
value with the image of the corresponding source value. Equal source
values have equal images by congruence. Equal images have equal source
values by injectivity. For a relation, use the term theorem at each
argument position, then apply preservation and reflection for the
relation symbol at that tuple.
-/

inductive Atomic (L : Signature.{u, v}) where
  | equal : Term L → Term L → Atomic L
  | rel (r : L.Rel) : (Fin (L.relArity r) → Term L) → Atomic L

def Atomic.eval {L : Signature.{u, v}} {A : Type w}
    (M : Interpretation L A) (s : Nat → A) : Atomic L → Prop
  | .equal t q => t.eval M s = q.eval M s
  | .rel r args => M.rel r (fun i => (args i).eval M s)

theorem Atomic.eval_iff {L : Signature.{u, v}} {A : Type w} {B : Type z}
    {M : Interpretation L A} {N : Interpretation L B} (h : A → B)
    (inj : ∀ {x y}, h x = h y → x = y)
    (preserves : ∀ f xs, h (M.func f xs) = N.func f (fun i => h (xs i)))
    (relates : ∀ r xs, N.rel r (fun i => h (xs i)) ↔ M.rel r xs)
    (s : Nat → A) (p : Atomic L) :
    p.eval N (fun i => h (s i)) ↔ p.eval M s := by
  cases p with
  | equal t q =>
    change (t.eval N (fun i => h (s i)) = q.eval N (fun i => h (s i))) ↔
      t.eval M s = q.eval M s
    rw [← Term.eval_map h preserves s t, ← Term.eval_map h preserves s q]
    exact ⟨inj, congrArg h⟩
  | rel r args =>
    change N.rel r (fun i => (args i).eval N (fun j => h (s j))) ↔
      M.rel r (fun i => (args i).eval M s)
    have tupleEq :
        (fun i => (args i).eval N (fun j => h (s j))) =
          (fun i => h ((args i).eval M s)) :=
      funext (fun i => (Term.eval_map h preserves s (args i)).symm)
    rw [tupleEq]
    exact relates r _

/-!
**Exercise.** Show that a map can respect all operations and preserve and
reflect all named relations but still lose atomic information when it is
noninjective.

**Solution.** Use the empty signature, with neither operations nor named
relations. The map from Booleans to the one-element set automatically
meets the conditions about symbols, since there are none. Assign false
to variable zero and true to variable one. Their values are unequal
in the source. In the target they are equal. The example explains why
equality, although supplied by the logic rather than the signature,
requires a separate condition on embeddings.
-/

def emptySignature : Signature where
  Func := Empty
  Rel := Empty
  funcArity := Empty.elim
  relArity := Empty.elim

def emptyInterpretation (A : Type w) : Interpretation emptySignature A where
  func f := nomatch f
  rel r := nomatch r

theorem collapse_changes_atomic_truth :
    (Atomic.equal (.var 0) (.var 1)).eval (emptyInterpretation Unit) (fun _ => ()) ∧
      ¬ (Atomic.equal (.var 0) (.var 1)).eval (emptyInterpretation Bool)
        (fun i => i != 0) := by
  constructor
  · rfl
  · intro h
    change false = true at h
    cases h

/-!
# Quantification in an arbitrary signature

The preceding chapter tells us how to evaluate the expression $x\cdot x=x$
once we know the value of $x$. A formula can also ask whether *every* value
of $x$ has this property, or whether *some* value of $x$ violates it. The
operations in the signature still determine how terms are evaluated. The
quantifiers determine which assignments must be tested.

We keep the graph chapter's indexing convention. Under a quantifier the
chosen value occupies slot zero. Each old variable moves up by one slot.
For instance, in the assertion that every element has a right inverse,
the inverse is chosen by the inner existential quantifier and occupies
slot zero. The element chosen by the outer universal quantifier occupies
slot one inside that existential body. To write the assertion in a group
signature, compare the product of slots one and zero with the identity
constant. Interchanging the slots states the corresponding left-inverse
condition.

The code below uses total environments. These suffice for the invariance
theorem, which takes an environment as a hypothesis. A later treatment of
sentences can use an empty context to discuss closed truth directly.
-/

inductive LanguageFormula (L : Signature.{u, v}) where
  | atom : Atomic L → LanguageFormula L
  | neg : LanguageFormula L → LanguageFormula L
  | conj : LanguageFormula L → LanguageFormula L → LanguageFormula L
  | ex : LanguageFormula L → LanguageFormula L
  | all : LanguageFormula L → LanguageFormula L

def LanguageFormula.eval {L : Signature.{u, v}} {A : Type w}
    (M : Interpretation L A) (s : Nat → A) : LanguageFormula L → Prop
  | .atom p => p.eval M s
  | .neg p => ¬ p.eval M s
  | .conj p q => p.eval M s ∧ q.eval M s
  | .ex p => ∃ x, p.eval M (extend s x)
  | .all p => ∀ x, p.eval M (extend s x)

/-!
## Truth transported by an isomorphism

An isomorphism is a bijection that respects the operations and preserves
and reflects the named relations. Different presentations of the same
structure can have different carriers. For instance, a set with a single
distinguished element may be written using a mark on an actual set or
using an abstract constant symbol. An isomorphism must carry the marked
element to the interpretation of the constant. In general, every
operation output and relation test must agree after transport.

**Theorem.** A first-order formula has the same truth value at an
assignment and at the assignment transported by an isomorphism.

**Proof.** Induct on the formula, with the assignment arbitrary. Atoms
use atomic invariance. Negation and conjunction apply the induction
hypotheses to their immediate constituents.

For an existential formula, a source witness maps to a target witness.
In the other direction, surjectivity gives a preimage of the target
witness. The induction hypothesis applies in either case because
transporting an extended assignment agrees with extending the transported
assignment by the image of the witness.

For a universal formula, target truth implies source truth by testing
the target formula at the image of an arbitrary source element. For the
converse, lift each target element to a source element and apply the
induction hypothesis. The two quantifier cases use the same identity
for extended assignments.
-/

theorem LanguageFormula.eval_iff_of_isomorphism
    {L : Signature.{u, v}} {A : Type w} {B : Type z}
    {M : Interpretation L A} {N : Interpretation L B} (h : A → B)
    (injective : ∀ {x y}, h x = h y → x = y)
    (surjective : ∀ y, ∃ x, h x = y)
    (preserves : ∀ f xs, h (M.func f xs) = N.func f (fun i => h (xs i)))
    (relates : ∀ r xs, N.rel r (fun i => h (xs i)) ↔ M.rel r xs)
    (s : Nat → A) (p : LanguageFormula L) :
    p.eval N (fun i => h (s i)) ↔ p.eval M s := by
  induction p generalizing s with
  | atom p => exact Atomic.eval_iff h injective preserves relates s p
  | neg p ih => exact not_congr (ih s)
  | conj p q ihp ihq => exact and_congr (ihp s) (ihq s)
  | ex p ih =>
    change (∃ y, p.eval N (extend (fun i => h (s i)) y)) ↔
      ∃ x, p.eval M (extend s x)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := surjective y
      rw [← map_extend h s x] at hy
      exact ⟨x, (ih (extend s x)).mp hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨h x, ?_⟩
      rw [← map_extend h s x]
      exact (ih (extend s x)).mpr hx
  | all p ih =>
    change (∀ y, p.eval N (extend (fun i => h (s i)) y)) ↔
      ∀ x, p.eval M (extend s x)
    constructor
    · intro ht x
      have hx := ht (h x)
      rw [← map_extend h s x] at hx
      exact (ih (extend s x)).mp hx
    · intro hs y
      obtain ⟨x, rfl⟩ := surjective y
      rw [← map_extend h s x]
      exact (ih (extend s x)).mpr (hs x)

/-!
## Worked exercise: a sentence that counts to two

**Exercise.** Construct a sentence using equality alone that distinguishes
a singleton from a two-element set. Explain why the inclusion of a
singleton into the two-element set preserves and reflects atomic formulas
but fails to preserve and reflect all formulas.

**Hint.** Use two existential quantifiers. Which index refers to the
first witness in the body of the second quantifier?

**Solution.** Ask for two unequal elements. After both choices, the most
recent witness occupies slot zero and the first occupies slot one.
Over the Booleans choose false and true. Over a singleton both witnesses
are the unique element, so the inequality fails. The inclusion is
injective, so it preserves and reflects equalities. The signature here
has no operations or named relations, so there are no other atomic
conditions on the inclusion. The new sentence uses neither of its
original environment's values.
-/

def hasTwoElements : LanguageFormula emptySignature :=
  .ex (.ex (.neg (.atom (.equal (.var 1) (.var 0)))))

theorem hasTwoElements_bool (s : Nat → Bool) :
    hasTwoElements.eval (emptyInterpretation Bool) s := by
  refine ⟨false, true, ?_⟩
  intro h
  change false = true at h
  cases h

theorem not_hasTwoElements_unit (s : Nat → Unit) :
    ¬ hasTwoElements.eval (emptyInterpretation Unit) s := by
  rintro ⟨x, y, h⟩
  change x ≠ y at h
  cases x
  cases y
  exact h rfl

theorem hasTwoElements_eval_iff {A : Type w} (s : Nat → A) :
    hasTwoElements.eval (emptyInterpretation A) s ↔ ∃ x y : A, x ≠ y :=
  Iff.rfl

end MathBooks.ModelTheory

/-!
# What a language can observe

Suppose a clock has three positions numbered 0, 1 and 2. Its hand moves one position clockwise at each tick. A rotation by one position respects the motion perfectly. Would you still accept that rotation as a symmetry if the clock had a mark at midnight?

A first-order language L specifies function symbols and relation symbols, each with an arity, the number of inputs it takes. An L-structure M supplies a set, called its carrier, and interprets every n-ary function symbol as a map from ordered n-tuples to the carrier. Each n-ary relation symbol picks out a set of such tuples. A function symbol of arity zero is a constant. There is exactly one empty tuple, so interpreting a constant requires choosing an element. Even if our convention permits empty carriers, a constant rules one out.

Give the clock a unary function s for the tick. A homomorphism h respects each function, so h(s(x)) = s(h(x)) on this clock. For relations it sends every true instance to a true instance. An embedding is injective and also reflects relations. A bijective embedding is an isomorphism. An isomorphism from a structure to itself is an automorphism.

## The effect of naming midnight

Every homomorphism sends the interpretation of a constant to the interpretation of the same symbol in the target. Apply the function law to the empty tuple. Applying h to its entries leaves that tuple unchanged, so the law gives precisely the required equality. This is the argument of `HomClass.map_constants.` Thus the one-step rotation is an automorphism of the unmarked clock but fails as soon as a constant names position 0.

Exercise. Determine all endomorphisms, meaning homomorphisms from the clock to itself, before and after marking midnight.

Hint. Choose the image of 0 first.

Solution. If h(0) = a, the function law forces h(1) = s(a) and h(2) = s(s(a)). The last tick works because three ticks return any a to itself. The three choices of a give exactly the three rotations. With midnight marked, only a = 0 remains. We changed no position or tick. We changed the language.

[Mathlib.ModelTheory.Basic](books/ModelTheory/#proof-Basic).
-/

/-!
# Forgetting a name and adding it back

When the mark disappears, what becomes of the underlying clock? Forgetting a constant retains every position, including the one that used to bear the mark. This operation changes the information carried by the structure while leaving its carrier intact.

A language map from L to K sends each function symbol to a function symbol of the same arity and each relation symbol to a relation symbol of the same arity. Given a K-structure, interpret each L-symbol by its image. This gives an L-structure called the reduct along the map. Notice the reversal of direction. Symbols move from L to K, while the resulting operation on structures goes from K to L.

If L sits inside K, a K-structure whose reduct is a given L-structure M is called an expansion of M. For each a in a set A of elements of M we may introduce a distinct constant c(a) and interpret it as a. We can now ask questions about named elements without adding any new points to M.

## Consistent renaming

Take two sets of labels I and J, a map f from I to J, and interpretations u and v of the respective labels in M. Suppose v(f(i)) = u(i) for every i. Then reducing the J-labelled structure along f gives the original I-labelled structure in the language of those constants. Indeed, its symbol for i receives the value v(f(i)). By hypothesis this is u(i), and these constants exhaust the symbols. This is the compatibility expressed by `constantsOnMap_isExpansionOn.`

Exercise. The first language has two constants d and e. The second has just c. Send both d and e to c. Can every interpretation of d and e on a two-point carrier arise by reduction?

Hint. Write down the value of the single target constant.

Solution. If c denotes a, the reduct assigns a to both d and e. Conversely any equal pair of values arises by choosing their common value for c. Different symbols need not denote different elements. To require distinctness we need a sentence such as d ≠ e, and that requires a precise account of syntax.

[Mathlib.ModelTheory.LanguageMap](books/ModelTheory/#proof-LanguageMap).
-/

/-!
# Building expressions without looking at a model

Does s(s(x)) equal x? On a two-position clock it does. On our three-position clock it does not. Yet the expression s(s(x)) looks exactly the same in both questions. Let us first study the expression as a finite tree.

A term is either a variable or a function symbol applied to an ordered family of terms of the required arity. A constant has no children. An atomic formula compares two terms for equality or applies a relation symbol to terms. From atoms and falsehood we may form implications and universally quantified formulas. In classical logic these suffice. For example, negation means implication to falsehood, and asserting that some x satisfies P means denying that every x fails P.

A free occurrence of a variable receives its value from an external assignment. A bound occurrence receives its value from a quantifier. A sentence has no free variables. A theory is a set of sentences. The expression saying that every x satisfies s(s(x)) = x is a sentence, whereas s(s(x)) = x alone still awaits a value for x.

## Two changes of labels

Let f send variables of one alphabet to a second, and let g send the second alphabet to a third. Relabelling a term by f and then g gives exactly the term obtained by relabelling once by their composite. For a variable x both procedures give g(f(x)). At a function node both retain the same symbol. The induction hypothesis identifies each pair of corresponding children, hence the whole trees agree. This is `Term.relabel_relabel.`

Exercise. Let t be p(x,y) for a binary function symbol p. Send both variables to z, then send z to w. Can any second relabelling recover the original pattern of two distinct variables?

Hint. Follow both leaves separately.

Solution. The intermediate tree is p(z,z), and the final tree is p(w,w). Every relabelling sends identical labels to identical labels, so no second relabelling separates them. Injectivity was unnecessary for the composition law. It matters when we try to undo a change. Evaluation gives another way to see the information lost by identifying the two leaves.

[Mathlib.ModelTheory.Syntax](books/ModelTheory/#proof-Syntax).
-/

/-!
# From a tree to a truth value

Take the natural numbers with the usual addition and successor operations. At an assignment with x = 2 and y = 5, the term s(x) + y evaluates to 8. Replacing x by the term y + y before evaluating changes the answer to 16. We could obtain the same answer by leaving the expression untouched and temporarily assigning 10 to x.

An assignment gives each free variable an element of the carrier. Evaluate a variable by consulting the assignment. Evaluate a function node by applying the interpreted function to the values of its children. An equality is true if the resulting values coincide. A relation is true if the resulting tuple belongs to its interpretation. The logical connectives act on truth values. A universal quantifier tests its body at every possible value of the bound variable. A structure models a theory if every sentence of the theory is true in it.

## Substitution before or after evaluation

Suppose σ assigns a replacement term to every variable. To evaluate a term t after simultaneous substitution, one can instead evaluate t under the assignment sending x to the value of σ(x) under the old assignment. For a variable this is the definition. For a function application, induction gives the same input in each argument position, so the interpreted function gives the same output. The formal statement is `Term.realize_subst.`

The general library stores free and bound variables separately. Its universal quantifier appends a value to a finite tuple of bound values. The introductory graph language placed the newest value first. The two conventions agree on the mathematical rule once one translates the indices.

Exercise. Simultaneously replace x by y and y by s(x) in s(x) + y. What is the value at the original assignment?

Hint. Evaluate both replacements in the old environment.

Solution. The new input pair is (5,3). Thus the term has value 6 + 3 = 9. Substituting a second time inside an already inserted term would change the problem. The distinction matters whenever we implement operations on syntax. To count the objects on which these operations act, it helps to give each tree a finite written form.

[Mathlib.ModelTheory.Semantics](books/ModelTheory/#proof-Semantics).
-/

/-!
# Counting the possible questions

How many terms can we write using a countable alphabet? A tree may be arbitrarily deep, and different nodes may have different numbers of children. Nevertheless, finite lists suffice to record all the information.

Write the root first, then the children in order, using the same rule recursively. Distinguish variable tokens from function tokens and record the arity of each function. For binary p, unary s and constant c, the term p(s(x),c) has the four-token description p s x c. No commas are needed because the arities identify the end of each child.

## Why the code determines its term

Read the tokens from right to left with a list of completed trees. A variable goes at the front of the list. For a function of arity n, take the first n trees in order, join them under the function symbol and put the result at the front. On the example, c and x produce the list (x,c). The token s turns this into (s(x),c), and p gives the original tree.

For every term t and every initial list of completed trees, reading the code of t adds exactly t to the front. A variable does this immediately. For a function, the children are encountered from last to first. By induction each goes at the front, leaving all the children in their original order ahead of the initial list. The parent consumes exactly those children. Starting with an empty list therefore recovers the term, proving injectivity as in `Term.listEncode_injective.`

Exercise. Assuming countably many variables and countably many function symbols in total, show that the terms form an at most countable set.

Hint. Separate lists by length. A countable set is one whose elements can be assigned distinct natural numbers.

Solution. For fixed length n, a list is an n-tuple of tokens. Finite products of countable sets are countable, by repeatedly pairing natural numbers along diagonals of equal sum. The union over lengths is countable by pairing the length with the tuple number. Injectivity now gives the bound. The same count controls how many elements a countable family can generate inside a structure.

[Mathlib.ModelTheory.Encoding](books/ModelTheory/#proof-Encoding).
-/

/-!
# Closing a set under the available operations

Inside the integers with addition and a constant 0, start with the element 2. Repeated addition gives 4, 6 and all larger positive even integers. Can we obtain −2? The answer depends on whether negation is available as an operation. The ambient set alone does not decide what the starting element generates.

A substructure has a carrier contained in the original carrier, closed under every function and containing all named constants. Relations on it are the restrictions of the original relations. For a set A, its generated substructure, written cl(A), is the intersection of the substructures containing A. The ambient structure is one candidate. If a tuple belongs to every candidate, the value of any function on that tuple belongs to every candidate as well. Thus the intersection really is a substructure.

## A membership test by terms

An element belongs to cl(A) precisely when some term with variables drawn from A evaluates to it, assigning each such variable its own value. This is `Substructure.mem_closure_iff_exists_term.`

To prove one direction, take all possible values of those terms. They include A by using single variables. They include every constant by using its term. Applying a function to finitely many such values simply joins the corresponding terms under a new root. Thus the set of values is a substructure containing A and includes cl(A). Conversely every substructure containing A contains every term value, by induction on the term. Intersecting gives the other inclusion.

Exercise. Compute `cl({2})` in the initial language and then in the language with unary negation added.

Hint. Propose a closed set for the upper bound. Produce terms for the lower bound.

Solution. In the first language the nonnegative even integers form a closed set containing 2. Every positive even integer is a finite sum of copies of 2, and zero is named. In the second language all even integers form a closed set. Negating the positive values supplies every missing negative one. Both answers are infinite, although the generating set has a single member. This distinction will matter when comparing structures by the amount of information required to specify a map.

[Mathlib.ModelTheory.Substructures](books/ModelTheory/#proof-Substructures).
-/

/-!
# How many choices determine a map?

Give the integers their operations of addition and negation and the constant 0. How many homomorphisms from this structure to itself are there? The image of 1 determines every positive integer by repeated addition, every negative integer by negation, and zero by the constant rule. Conversely multiplication by any fixed integer respects those operations. The homomorphisms are therefore indexed by the integers.

A structure is finitely generated if it is the closure of a finite set. More generally, a substructure is finitely generated if it is the closure of a finite set in its ambient structure. With no function symbols, including no constants, every subset is already closed. In this purely relational case finite generation and finiteness coincide. The integer example shows exactly why the qualification matters.

## Counting maps by restriction

If M is finitely generated and N has a countable carrier, there are at most countably many homomorphisms from M to N. Fix a finite generating set A of M. Two homomorphisms agreeing on A agree on the value of every term in A. Indeed, the variable case is agreement on A, and at a function node the two maps commute with the same target operation on the same inputs. Every element is such a term value, so the maps agree everywhere.

Consequently restriction to A embeds the set of homomorphisms into the set of functions from A to N. This last set is a finite product of countable sets, hence countable. This proves the result named `Structure.FG.countable_hom.`

Exercise. Must every choice of images for the generators give a homomorphism? Consider the group of two elements under addition modulo two, with generator a, and the integers under addition.

Hint. Examine the equality a + a = 0.

Solution. If the image of a is k, then k + k = 0 in the integers. Thus k = 0, and the constant zero map works. Restriction to generators is injective but need not be surjective. Equations already constrain possible images. We next ask what happens when every formula, including those with quantifiers, must be respected.

[Mathlib.ModelTheory.FinitelyGenerated](books/ModelTheory/#proof-FinitelyGenerated).
-/

/-!
# Recording the truth about a tuple

The inclusion of the integers into the rationals respects addition, negation and zero. It even reflects equality. Yet the question whether an element can be written as twice another element has a different answer at the parameter 1. In the rationals, one half works. In the integers no witness exists.

An elementary embedding e from M to N preserves and reflects the truth of every first-order formula at every tuple of parameters from M. In particular it is injective. If e(a) = e(b), reflect the formula asserting equality of its two inputs to get a = b. Applying the same reasoning to the formula asserting that the last input is the function value of the others shows that e commutes with every function. Relation atoms give preservation and reflection of relations.

## A structure described by sentences

Name each a in M with a constant c(a). The elementary diagram of M consists of every sentence true in this expanded structure. Suppose N interprets the expanded language and satisfies this diagram. Then sending each a to the interpretation of c(a) in N gives an elementary embedding into the reduct of N. This is the construction ElementaryEmbedding.ofModelsElementaryDiagram.

Indeed, take a formula and a tuple from M. Substitute the names of the tuple for its free variables. If the resulting sentence holds in M, it belongs to the diagram and hence holds in N. If it fails in M, its negation belongs to the diagram and hence holds in N. The substitution rule converts both conclusions into statements about the image tuple. Together they give exactly the required equivalence.

Exercise. Expand the rationals by naming every integer with its usual value. Does this expansion satisfy the elementary diagram of the integers in our language?

Hint. The name of 1 is available even though the original language had only the constant 0.

Solution. The sentence denying the existence of x with x + x = c(1) belongs to the diagram. It fails in the expansion of the rationals. The set of parameters we allow can thus affect which questions we can ask about a particular element.

[Mathlib.ModelTheory.ElementaryMaps](books/ModelTheory/#proof-ElementaryMaps).
-/

/-!
# Which sets can a formula pick out?

On the rational line with its usual strict order, the formula a < x and x < b defines an open interval once we choose its endpoints. Could a formula in the order language pick out the interval from 0 to 1 without any named points?

A set of tuples is definable over A if a single formula using parameters from A is true of exactly those tuples. A parameter is an element made available by a constant naming it. When A is empty we say the definition is parameter-free. Conjunction defines intersections, negation defines complements, and existential quantification defines projections that forget a coordinate.

For example, in the integers with addition, project the pairs satisfying x = y + y onto their first coordinate. The result consists precisely of the even integers. No particular integer has been named. The formula uses an operation already present in the language.

## A finite supply of parameters suffices

A set is definable over A if and only if it is definable over some finite subset of A. In one direction, collect the parameter names occurring in a defining formula. Its tree has finitely many nodes, each carrying only finitely many symbols. Keeping those names leaves the evaluation unchanged at every tuple. Conversely every formula allowed over a subset of A is allowed over A. This proves `Set.definable_iff_finitely_definable.`

Exercise. Return to the rational line. Show that every parameter-free definable set of individual points is either empty or the entire line.

Hint. To send a chosen rational a to another rational b, translate by the difference b − a.

Solution. The translation is a bijection preserving and reflecting strict order. Isomorphism invariance therefore preserves the truth of every parameter-free formula under translation. If a belongs to the set, then so does any b. In particular the interval from 0 to 1 has no such definition. Once its endpoints are named, translations moving them cease to be automorphisms of the expansion. The connection between parameters and allowed witnesses now gives a practical test for elementary substructures.

[Mathlib.ModelTheory.Definability](books/ModelTheory/#proof-Definability).
-/

/-!
# Meeting every definable demand

Inside the ordered rationals, the integers form a substructure because the language contains only a relation. Consider the interval between 0 and 1. It has a rational point and no integer point. This one interval detects why the inclusion fails to be elementary.

A substructure S of M is elementary if its inclusion is an elementary embedding. Say that a subset A meets the definable sets over A if every nonempty subset of M defined by a formula in one free variable with parameters in A contains some member of A. At first sight this condition says nothing about functions. In fact it forces closure under all of them.

## From a subset to an elementary substructure

Suppose A has the meeting property. Each term value t(a) at a tuple from A is the unique solution of x = t(a). Its singleton is definable over A and nonempty, hence its sole point belongs to A. The description of generated substructures by terms now gives cl(A) = A. This is `MeetsDefinable.closure_eq_self.`

For any formula with parameters in A, if an existential quantifier succeeds in M, its possible witnesses form a nonempty definable set. One of them belongs to A. By the witness test, A is elementary. To see the critical induction step, that chosen witness satisfies the body in M and therefore in A by induction. In the opposite direction a witness in A still works in M by the same induction. Conversely, if A is elementary, reflecting an existential sentence with parameters produces the required witness. This proves the criterion in both directions.

Exercise. Let M be an infinite set in the language of equality alone. Show that every infinite subset A is elementary.

Hint. Look at the finitely many parameters in one defining formula.

Solution. If a witness is a parameter, it is already in A. Otherwise choose a member of A outside the finite parameter list. Interchanging it with the witness fixes the parameters and preserves equality. By isomorphism invariance it carries the witness to another witness. The meeting property follows. We can now construct smaller models and compare them while keeping track of the theory each satisfies.

[Mathlib.ModelTheory.ElementarySubstructures](books/ModelTheory/#proof-ElementarySubstructures).
-/

/-!
# Keeping a model and its theory together

A three-position clock serves as a model of the sentence saying that three ticks return every point to its starting position. It also models the stronger theory obtained by requiring that no point be fixed by a single tick. When we forget the second requirement, does anything about the clock itself need to change?

A model of a theory T is a structure in which every sentence of T holds. For the following constructions we use nonempty models. A bundled model packages the carrier, the interpretations of symbols, the proof that the structure models T, and a guarantee that the carrier is nonempty. Mathlib calls the resulting type Theory.ModelType. This convention matters for languages without constants. The sentence asserting the existence of a point follows automatically for these bundled models.

## Changing the assumptions

Suppose S is a subset of T. Every bundled model of T gives a bundled model of S with exactly the same carrier and interpretations. To check a sentence of S, use the inclusion to regard it as a sentence of T and invoke the given model property. Nonemptiness is unchanged. This construction is ModelType.subtheoryModel. In particular, the original structure continues to satisfy T after we use it as a model of S.

Contrast this operation with taking a reduct. When we discard axioms, the language stays fixed. When we discard symbols, some of the old sentences may no longer be available at all.

Exercise. Write S for the three-tick axiom and T for the two clock axioms together. Give a nonempty model of S that cannot be used as a model of T without changing its interpretation. Can changing the tick on the same carrier help in your example?

Hint. Consider the smallest allowed carrier.

Solution. On a singleton the only possible tick fixes the unique point. Three ticks also fix it, so S holds. The second axiom of T fails, and there is no other tick to try. Passing to a weaker theory can enlarge the collection of available models. We are ready to ask when a collection of requirements admits any model at all.

[Mathlib.ModelTheory.Bundled](books/ModelTheory/#proof-Bundled).
-/

/-!
# What survives identification?

Suppose we want to do arithmetic while remembering only parity. Replacing 5 by 7 in a sum changes its value, yet the old and new sums have the same parity. Replacing 5 by 7 in the assertion that the input is below 6 changes a true statement into a false one. Thus the language matters even before we write a single axiom.

An equivalence relation partitions a set M into classes. Write `[a]` for the class of a. To interpret an n-place function on classes, select one representative per coordinate, apply the original function and take the class of the answer. This prescription works precisely when equivalent inputs give equivalent outputs. A relation needs the corresponding invariance of its truth value. These two requirements, together with the original structure, form a Prestructure in the Lean development. Logical equality on the quotient means equality of classes.

## The calculation behind the construction

For any term t and assignment s, evaluating t on the classes of the assigned elements gives the class of its value in M. This is `Term.realize_quotient_mk`'. We prove it by induction on the expression tree. For a variable both instructions return the class of the same assigned element. Suppose the root applies a function f. By induction every child has value equal to the class of its original value. Use those original values as representatives. The definition of the quotient operation gives exactly the class of f applied to them. Compatibility ensures that this calculation is independent of the representatives. It also covers constants, whose input tuple is empty.

For example, evaluating x times x plus y at the classes of 3 and 6 gives the class of 15. Using 5 and 2 gives the class of 27, the same answer.

## Exercise

Does the corresponding equivalence hold for every formula? As a hint, inspect an equality with two distinct inputs before considering quantifiers.

Take the formula x = y and assign 3 and 5. It is false in the integers and true on the two classes. Invariance of the named relations therefore gives no general reflection theorem for formulas with equality. In the next construction equality of classes will instead measure agreement on a large set of coordinates.

[Mathlib.ModelTheory.Quotients](books/ModelTheory/#proof-Quotients).
-/

/-!
# Truth on a large set of coordinates

Imagine selecting one structure from a family by pointing at a single index. A sentence is accepted when it holds there. We can keep the rules of this selection without naming a preferred point. An ultrafilter U on I is a collection of large subsets containing I, excluding the empty set, closed under finite intersections and supersets, and choosing exactly one of every set and its complement. The sets containing a fixed index give the original example.

Take nonempty structures Mᵢ in one language. A representative is a function choosing one element of each Mᵢ. Identify representatives agreeing on a large set. Functions act coordinatewise. A relation holds when its set of true coordinates is large. Changing finitely many input representatives to equivalent ones preserves the answer because their agreement sets have large intersection. Here finiteness refers to the arity. Each representative may change at many indices.

## Łoś's theorem

`Ultraproduct.sentence_realize` says that a sentence holds in this quotient exactly when the indices where it holds form a large set. We prove the stronger assertion with parameters represented by functions. Terms evaluate coordinatewise by induction. Equalities then follow from the quotient relation and other atoms from its definition. Conjunction corresponds to intersection, and negation to taking complements. The ultrafilter rules give both directions of these steps.

For an existential formula, a witness in the quotient has a representative. By induction its body holds on a large set, so the coordinatewise existential assertion holds there too. Conversely, on the large set where a witness exists, choose one at each index. Elsewhere choose any element, using nonemptiness. The resulting function gives a witness by the induction hypothesis. This step uses choice. Universal quantification follows by negation. With no free variables the assertion becomes the stated theorem.

## Exercise

Why would the cofinite filter on the natural numbers fail? Try a language with a constant c and a unary predicate P.

Let each factor have one element and make P(c) true precisely at the even indices. Neither the even nor the odd set is cofinite. The proposed rule for atoms makes P(c) false, hence its negation true in the quotient. The coordinatewise truth set of that negation is the odd set, which the filter rejects. Closure under intersections alone cannot carry negation.

[Mathlib.ModelTheory.Ultraproducts](books/ModelTheory/#proof-Ultraproducts).
-/

/-!
# Choosing enough witnesses

In the rational order, retaining the elements 0 and 1 leaves their induced two-point order without a point strictly between them. Repairing this defect once adds a midpoint, which immediately creates two smaller intervals to repair. This suggests closing a set under operations that choose witnesses.

For a formula φ with a distinguished variable y and n other positions, introduce an n-place function. At a tuple a it returns some b satisfying φ(a,b) whenever one exists. Otherwise it returns any element of the nonempty ambient structure M. These Skolem functions need not be definable in the original language. Our construction uses formulas of that original language throughout.

## The downward Löwenheim–Skolem theorem

Suppose κ is an infinite cardinal at least as large as the language and a specified subset A of M, and at most the cardinality of M. Then M contains an elementary substructure of size exactly κ containing A. The declaration `exists_elementarySubstructure_card_eq` records the cardinal comparisons with explicit universe changes.

First add enough elements of M to A to obtain a set of size κ. At each successive stage adjoin the values on all available finite tuples of every original function and every new witness function. There are at most κ many formulas because they are finite strings in an alphabet of size at most κ. An infinite set of size κ has just κ many finite tuples. Thus each stage still has size κ, as does the union of the countably many stages.

Every finite tuple from the union already occurs at a single stage, obtained by taking the largest of its finitely many entry stages. The next stage supplies all required function values and witnesses. The union therefore gives an original-language substructure satisfying the Tarski–Vaught test for elementarity. Its initial set supplies the lower bound on size.

## Exercise

A countable language is expanded by a distinct constant naming every real number in the real ordered field. Can the expansion have a countable elementary substructure? Inspect the nullary operations.

Every substructure must contain the interpretation of each constant. It therefore contains every real number. The expanded language has uncountably many symbols, so the bound on the language rules out this misuse of the theorem. We next use fresh constants in the opposite direction, to force a model to grow.

[Mathlib.ModelTheory.Skolem](books/ModelTheory/#proof-Skolem).
-/

/-!
# Putting finite promises together

A theory is satisfiable if some nonempty structure satisfies all its sentences. Finite satisfiability asks for a model of each finite part, allowing a different model each time. For instance, require at least n distinct elements for each positive integer n. A finite selection has a finite model. A model of the entire list must be infinite.

## Compactness

`Theory.isSatisfiable_iff_isFinitelySatisfiable` asserts that these two conditions are equivalent. One direction uses the same model for every finite part. For the converse let I consist of the finite subsets F of the theory T. Choose a nonempty model M(F) of each F. For any finite E in I, the cone above E consists of those F containing E. Intersecting finitely many cones gives the cone above the union, so every such intersection is nonempty.

Extend the filter generated by the cones to an ultrafilter. For clarity, the choice principle here is Zorn's lemma, which gives a maximal element in a nonempty partially ordered set when each chain has an upper bound. Apply it to proper filters extending our filter. The union along a nonempty chain is a proper filter. If a set is missing from a maximal filter, adjoining it must force an empty intersection with some member, so its complement belongs to the filter. This proves the required ultrafilter property.

For each sentence σ of T, the indices satisfying it include the cone above the singleton containing σ. Łoś's theorem now gives σ in the ultraproduct. This single structure satisfies all of T.

## Growing a model

Given an infinite M, choose an infinite κ at least as large as M and its language. Name every element of M and take all true sentences with these names, its elementary diagram. Add κ new constants and require them pairwise distinct. Every finite part can be satisfied in M. In a model obtained by compactness the old names give an elementary embedding, since the diagram records every formula with parameters and every true negation. Apply the downward theorem retaining all names to obtain size exactly κ. This is the upward case of `exists_elementaryEmbedding_card_eq.`

## Exercise

Can a theory axiomatize precisely the finite nonempty structures in a fixed language? Try adding the opening list.

Every finite part would still have a model because there are structures of arbitrarily large finite size. Compactness would produce an infinite model of the purported theory, a contradiction.

[Mathlib.ModelTheory.Satisfiability](books/ModelTheory/#proof-Satisfiability).
-/

/-!
# When formulas can replace one another

In a dense linear order, the statement that some point lies strictly between x and y, in that order, is equivalent to x < y. In the integer order the pair 3 and 4 separates those two formulas. Their equivalence depends on which models we allow.

For formulas with matching variable contexts, semantic implication over T means that in every nonempty model of T and at every assignment, truth of the first forces truth of the second. Equivalence means agreement of truth values throughout. `Theory.iff_iff_imp_and_imp` identifies this with implication in both directions. Indeed, fixing one model and assignment lets us take the two directions of the equivalence separately. Conversely the two implications at that same assignment assemble into the desired equivalence. If T has no model, every pair passes this test vacuously.

## Changing the surrounding formula

Suppose two formulas agree over T. Negating them preserves their agreement because the original truth values coincide. So does conjoining each with a fixed formula. Under a quantifier one must compare the bodies at each extended assignment. Agreement at all these assignments ensures that the same elements serve as witnesses, so the existential assertions agree as well.

`BoundedFormula.all_iff_not_ex_not` provides a particularly useful replacement. A universal statement is equivalent to the negation of an existential counterexample. If the universal statement holds, any proposed counterexample contradicts its instance. Conversely, if there is no counterexample, fix an element. Failure of the body there would supply one, so by classical logic the body holds. The choice of element was arbitrary.

## Exercise

If a new variable does not occur in a formula, may we quantify it universally without changing the answer? Consider what an assignment to the new variable can affect.

An unused position leaves the original evaluation unchanged. A true formula stays true for every extension. Conversely, choose an element of the nonempty model and specialize the universal statement there. This proves the original formula. In the indexed syntax of `BoundedFormula.iff_all_liftAt`, lifting the formula makes room for the unused position. If empty carriers were allowed, a universal quantifier over an empty carrier would turn even a false sentence into a true one.

[Mathlib.ModelTheory.Equivalence](books/ModelTheory/#proof-Equivalence).
-/

/-!
# The direction in which truth travels

What can we learn about a structure by embedding it into a larger one? In a graph consisting of a single isolated vertex, the assertion that every pair of vertices is nonadjacent holds. Add a second vertex joined to the first. The inclusion still identifies an induced subgraph, but the assertion has become false.

A quantifier-free formula is a Boolean combination of atomic observations, allowing truth and falsity. Call a formula universal when it has a block of universal quantifiers followed by a quantifier-free part. Define existential formulas with an existential block instead. A block may be empty. More generally a formula is in prenex form when all its quantifiers occur at the front, possibly alternating.

## A preservation theorem

Let f embed M into N. Transport the parameters along f. Quantifier-free formulas agree in the two structures, universal formulas travel from N to M, and existential formulas travel from M to N. These are the three `realize_embedding` lemmas in IsQF, IsUniversal and IsExistential under BoundedFormula.

To prove the first claim, a variable takes its assigned image, and function compatibility carries this result up every term tree. Equality of term values is preserved by a function and reflected by injectivity. Every named relation is preserved and reflected by the embedding condition. Boolean operations on agreeing truth values agree. For a universal block, take any tuple of M and apply the target assertion at its image. Reflect the quantifier-free assertion just proved. For an existential block, choose a tuple witnessing the assertion in M and carry it to N. This proves all three claims without surjectivity.

## Exercise

Can the formula saying that x has a neighbour be replaced by a quantifier-free formula over the theory of simple graphs? Test the inclusion from the first paragraph.

At the original vertex the assertion is false before the extension and true afterward. A quantifier-free replacement would agree across the embedding, contradicting the example. Even if a formula can be put into prenex form, as `BoundedFormula.iff_toPrenex` guarantees over a theory, its prefix can carry indispensable information. We now collect all observations about a tuple, with no bound on the prefix.

[Mathlib.ModelTheory.Complexity](books/ModelTheory/#proof-Complexity).
-/

/-!
# Which descriptions can a tuple realize?

Choose two points in a linear order. The facts that the first lies below the second and that another point lies between them describe part of their situation. A complete type records the answers to every first-order question about the chosen tuple, including questions with arbitrarily many quantifiers.

To make this precise, introduce a constant for each position of the tuple. A complete type over a theory T is a satisfiable set of sentences in this enlarged language that contains the translated axioms of T and decides every sentence by including it or its negation. It cannot include both because it has a model. In a particular model of T, interpret the new constants as a tuple a. All sentences true under this interpretation form its type, written typeOf in the formalization.

## Existence and omission

`Theory.exists_modelType_is_realized_in` states that every complete type p is the type of a tuple in some model of T. Take a model of the expanded theory p, which exists by satisfiability. Forget the extra constants, retaining their values in a tuple a. The remaining structure satisfies T because p includes its translated axioms. Every sentence of p holds at a. If a sentence is absent from p, its negation belongs to p and holds at a. Hence exactly the sentences of p hold. This proves equality of the two types.

A specified model may omit a type. A model is called κ-saturated if it realizes every complete one-variable type over each subset of its universe of size below κ. Here a type over a subset uses names for that subset and all truths of the model with those names as background theory.

## Exercise

Name every natural number in the usual order of the natural numbers. Can one consistently ask for a point above all those names? Try a finite portion first.

Introduce one more constant c. Any finite list of requirements n < c can be met by choosing c beyond the greatest listed number, or zero for an empty list. Together with the full background theory these constraints are finitely satisfiable. Compactness produces a model. All its true sentences with c form a complete type omitted in the original structure, since each natural number has its own name. Every finite observation may succeed while the whole description remains unrealized there.

[Mathlib.ModelTheory.Types](books/ModelTheory/#proof-Types).
-/

/-!
# A space whose points are descriptions

How can two complete types be close? We may ask them a finite list of questions and compare their answers. In a linear order, types agreeing that x < y can still disagree about the existence of a point between them. Adding that question refines the observation.

Fix the background theory and variables. For a sentence φ in the language with names for these variables, write U(φ) for the types containing it. Declare a set open when it is a union of these basic sets. This defines a topology. Truth covers the whole space and a conjunction expresses an intersection of two basic sets, so intersections of finitely many opens are open. The complement of U(φ) is U(¬φ) because every type decides φ. Thus U(φ) is clopen, meaning simultaneously open and closed. This is `isClopen_typesWith.` Distinct types disagree on a sentence and hence have disjoint open neighbourhoods.

## Why the space is compact

Compactness of a space means every open cover admits a finite subcover. First take a cover by sets U(φ). Suppose no finite subfamily covers. For each finite list of the covering sentences there is a type containing all their negations. A model realizing this type satisfies the background theory and these finitely many negations.

By first-order compactness, one expanded model satisfies the background theory and every such negation. The type of the named tuple misses the entire proposed cover. This contradiction proves the claim for basic opens. For any open cover, replace each of its members by all basic opens contained in it. A finite subcover of the refinement yields a finite subcover of the original by choosing one containing member for each selected basic open. The CompactSpace instance establishes this result by the equivalent ultrafilter criterion.

## Exercise

Show that a clopen subset can always be described by a single sentence. As a hint, cover the subset by basic opens and include its complement in the cover of the space.

Compactness selects finitely many basic opens and possibly the complement. Discard the complement. The chosen basic opens still cover the subset and lie inside it. Disjoin their sentences. A complete type contains the disjunction exactly when it contains some disjunct, as one sees by realizing the type. For an empty union use a contradiction.

[Mathlib.ModelTheory.Topology.Types](books/ModelTheory/#proof-Topology.Types).
-/

/-!
# Assembling a structure in stages

Start with the orders on the first n natural numbers, each included in the next. Their union is the natural order. What if the stages are abstract copies with embeddings between them, so that the same point appears under different names?

Use a nonempty directed preorder of indices. A preorder is reflexive and transitive, and directed means any two indices have a common upper bound. It follows by induction that any finite list of indices has an upper bound. A directed system specifies a structure at each index and embeddings from earlier to later stages. The maps at equal indices are identities, and going through an intermediate stage agrees with going directly.

Represent a point by a stage and an element there. Identify two representatives if their images agree at a common later stage. This is transitive because the two comparison stages themselves have a common upper bound. To evaluate a function or test a relation, move the finite input tuple to one stage. Any two possible choices agree after passing to an upper bound by compatibility of the embeddings. Reflection of relations guarantees the same truth value already held at either chosen stage. The quotient constructed in this way is the direct limit.

## Where the generators live

`DirectLimit.exists_fg_substructure_in_Sigma` states that every finitely generated substructure of the limit is the image of a substructure of some one stage. Choose a finite generating set. Select a representative for each generator and bring these representatives to a common stage. For no generators, take any stage. Generate a substructure there from the chosen elements. Its image contains all the generators and is a substructure, so it contains their closure. Conversely each element of the stage closure is obtained by applying a term to the chosen elements. The canonical embedding commutes with term evaluation, so this image lies in the closure in the limit. Both inclusions follow.

## Exercise

Can one drop finite generation from this result? Return to the first example and remember that its language has no function symbols.

The whole natural order is a substructure of its own limit, yet no finite stage can contain an infinite copy. Each individual element has a representative at some stage. There is no single stage that works simultaneously for all the elements.

[Mathlib.ModelTheory.DirectLimit](books/ModelTheory/#proof-DirectLimit).
-/

/-!
# Extending a match one request at a time

A finite match between two copies of the rational order might send 0 to 5 and 1 to 9. If we want to include the point 1/2 next, any rational strictly between 5 and 9 will do. If instead we want 6 to appear in the range, we must find an unused source point between 0 and 1. These requests run in opposite directions.

A partial equivalence from M to N is an isomorphism between a substructure of M and a substructure of N. We order these matches by extension, requiring every old value to remain fixed. A match is finitely generated when its domain is finitely generated, equivalently when its range is. The extension property from M to N says that any such match can be enlarged to include a prescribed element of M while keeping finite generation.

## The back-and-forth argument

The declaration `equiv_between_cg` starts with countably generated structures M and N, a finitely generated partial equivalence g and the extension property in both directions. It concludes that some isomorphism of the whole structures extends g.

Take countable generating sets for M and N. Assign every generator a turn in a single schedule, indicating which structure it belongs to. Begin with g. For a source request, enlarge the current match by the forward property. For a target request, invert the match, apply the reverse property and invert back. Leave the match unchanged on unused turns.

The union is a function because later stages retain earlier answers. Any finite tuple in its domain occurs at one stage. That stage proves injectivity on pairs, closure under functions and agreement on relations. The same argument for the inverses gives the inverse function on the union of the ranges. Domain and range now contain their respective generating sets, so both are the whole structures. Every stage extended g, hence the final isomorphism does too.

## Exercise

Why bother with requests on the right? Consider the partial matches on the natural order sending the first n numbers to their successors.

Each finite map is an order isomorphism onto its range. Their union covers the entire domain and misses zero in the range. Covering the left alone provides an embedding and gives no reason for surjectivity. This example illustrates the failure of a schedule, without assuming the natural order has the two extension properties.

[Mathlib.ModelTheory.PartialEquiv](books/ModelTheory/#proof-PartialEquiv).
-/

/-!
# Reconstructing a structure from its age

Every finite linear order embeds into the rational order. The same is true for the natural order. Yet these two countable orders disagree about the existence of a first point. A catalogue of finite patterns needs an additional condition to recover the ambient object.

The age of M consists of the finitely generated structures admitting an embedding into M. An ultrahomogeneous structure is one in which every embedding of a finitely generated substructure back into the ambient structure extends to an automorphism, an isomorphism of that structure with itself. The natural order fails this condition. Sending the singleton 0 to the singleton 1 preserves order on that singleton, but an automorphism must preserve the least element.

A Fraïssé class consists of finitely generated structures and is nonempty and countable up to isomorphism. It is closed under finitely generated substructures and their isomorphic copies. Any two members embed into a third, and embeddings from one common member can be amalgamated, meaning the two larger structures embed into another member with both maps agreeing on the common part.

## The uniqueness argument

In a language with at most countably many function symbols, a countable ultrahomogeneous structure with age K is a Fraïssé limit of K. The declaration `IsFraisseLimit.nonempty_equiv` asserts that any two such limits M and N are isomorphic.

Suppose a finitely generated partial equivalence has already been chosen. Enlarge its domain by generating a substructure from that domain and one new element. This remains finitely generated and hence embeds into N by equality of ages. The new embedding may disagree with the old match. On the image of the old domain, undo the new embedding and apply the old match. This correction is an embedding into N from a finitely generated substructure. Extend it to an automorphism by ultrahomogeneity. Postcomposing with the automorphism repairs the disagreement. Interchanging the structures gives the reverse extension property.

For the starting match embed the substructure of M generated by the empty set into N, again using equality of ages. Countability now lets us apply the back-and-forth argument.

## Exercise

Must the resulting isomorphism be unique? Try a countably infinite set in the language with no symbols.

Any finite partial bijection extends by pairing the remaining countably infinite complements. This set is ultrahomogeneous. Both the identity and a permutation exchanging two distinct elements are automorphisms. Uniqueness here concerns the isomorphism class.

[Mathlib.ModelTheory.Fraisse](books/ModelTheory/#proof-Fraisse).
-/

/-!
# Dense orders and the removal of quantifiers

Between any two distinct rationals lies their midpoint. Given a rational, subtracting or adding one produces a smaller or larger rational. These observations verify the extra axioms of DLO, the theory of dense linear orders without endpoints. The language has only the relation ≤. We write x < y for x ≤ y together with x ≠ y. Density demands an intermediate point for every strictly increasing pair.

## Countable categoricity and completeness

Any two countably infinite models of DLO are isomorphic. This is `aleph0_categorical_dlo.` To extend a finite order match, consider a new source point. Its finitely many matched predecessors have a greatest one if any exist. Likewise its matched successors have a least one if any exist. In the target, choose a point between the images of these two bounds by density. With one bound use the absence of endpoints, and with neither choose any point. This preserves every comparison. The same construction works in reverse. Start with the empty match and apply back-and-forth.

The declaration `dlo_isComplete` says the satisfiable theory decides every sentence. Every nonempty model is infinite because it has no greatest point. The downward theorem yields a countably infinite elementary substructure of each model. These substructures are isomorphic by the preceding paragraph, so every two models agree on sentences. The rational order supplies existence.

## A further consequence in prose

A theory eliminates quantifiers when every formula agrees over that theory with a quantifier-free formula. For DLO, replace universal quantifiers using negation and handle an innermost existential. By splitting each comparison into the possibilities less, equal or greater, write its body as a finite disjunction of conjunctions of strict comparisons and equalities. Distribute the existential over this disjunction. In each conjunction discard tautologies and reject contradictions such as x < x. If an equality fixes x, substitute that value. Otherwise keep the conditions independent of x and demand that every lower bound for x be strictly below every upper bound. The same finite-bounds argument proves this condition necessary and sufficient. Repeating removes the entire prefix. The two named formal results above concern categoricity and completeness.

## Exercise

Eliminate x from the demand a < x < b and x ≠ c. Try producing two possible witnesses.

The answer is a < b. Choose d between a and b, then e between a and d. At most one of these distinct choices equals c. Conversely any witness implies a < b by transitivity.

[Mathlib.ModelTheory.Order](books/ModelTheory/#proof-Order).
-/

/-!
# Which structures are simple graphs?

The four-cycle can be described by its vertices 0, 1, 2, 3 and an adjacency rule. Connect successive vertices and connect 3 back to 0. Read every connection in both directions. A walk may return to its starting point, even though no single edge connects a point to itself.

Take a language with one binary symbol E and no function symbols. A structure chooses a carrier V and interprets E by an arbitrary collection of ordered pairs. Such a collection could represent a directed network with loops. To specify a simple graph, require that E(x,x) never holds and that E(x,y) implies E(y,x) for all x and y. We call these two requirements irreflexivity and symmetry.

## From a theory back to a graph

`Theory.simpleGraph_model_iff` states that a structure models the simple graph theory precisely when its interpreted relation is irreflexive and symmetric. A model must satisfy each of the two sentences. Evaluating their universal quantifiers at every vertex or pair of vertices gives the two properties. Conversely the properties verify both sentences at all assignments, and these exhaust the axioms.

There is also a useful round trip. The declaration `structure_simpleGraphOfStructure` says that turning such a model into a simple graph and interpreting that graph as a structure gives the original structure on V. Indeed, a graph edge is defined by testing E on its two endpoints. Interpreting this edge relation again at a two-entry tuple tests E at the first and second entries of that tuple. These entries reconstruct the tuple exactly. This accounts for every relation symbol, and there are no function interpretations to compare. The reverse round trip is SimpleGraph.simpleGraphOfStructure.

## Exercise

Is simple graph theory complete? As a hint, test a sentence that could distinguish two graphs on the same two vertices.

Take one graph with no edges and another with a single undirected edge. Both satisfy the two axioms. The sentence asserting that some two vertices are adjacent is false in the first and true in the second. Thus the theory is satisfiable but incomplete. In contrast to the dense orders, the basic incidence rules leave room for models disagreeing on even a very short sentence. Adding a symbol or an axiom changes which observations can be made or which answers are possible.

[Mathlib.ModelTheory.Graph](books/ModelTheory/#proof-Graph).
-/

/-!
# The two meanings of addition

What does x + y mean before we know what x and y are? Write the expression on a card, then imagine handing it to two readers. One works in the integers, the other in arithmetic modulo five. Both assign three to x and four to y. The first reports seven, the second two. They read exactly the same instruction.

The language of rings has five function symbols. Addition and multiplication take two inputs, negation takes one, and zero and one take none. Equality is available from logic. A term is a finite tree built by applying the symbols to variables and smaller terms. For example, the root of −(x + y) is negation, its child is addition, and its leaves are variables. Merely possessing five operations imposes no algebraic laws on a structure.

## The interpretation of a sum

Let v assign elements of a structure R to the variables. Write val(t) for the value of t under v. Suppose that the operations interpreting our five symbols agree with the named operations on R. Lean records this agreement in CompatibleRing. Then val(s + t) = val(s) + val(t) for any terms s and t. This is `FirstOrder.Ring.realize_add.`

To prove it, apply the evaluation rule at the root. Construct the ordered pair whose first entry is val(s) and whose second entry is val(t). The root instructs us to apply the interpretation of the binary addition symbol to that pair. Compatibility identifies this operation with addition on R in exactly that order. This proves the equation. The argument never interchanges the inputs and hence requires no commutativity.

## Exercise

Are x + 0 and x the same term if we intend to study rings? As a hint, try identifying the root of each tree before choosing a structure.

The first tree has an addition node at the root. The second consists of one variable. They are distinct pieces of syntax. In a ring they take the same value at every assignment because zero is a right identity. This gap between syntax and algebra suggests a useful question. Can we deliberately identify expressions using the laws of commutative rings, then recover a term when we need to write a formula?

[Mathlib.ModelTheory.Algebra.Ring.Basic](books/ModelTheory/#proof-Algebra.Ring.Basic).
-/

/-!
# Choosing a term for a polynomial

How many instructions can compute the same polynomial? In a commutative ring the expressions (x + 1)(x + 1) and x² + x + x + 1 agree on every input. Their trees look quite different. We want to move in both directions between trees and polynomials without having to prescribe one preferred spelling for every polynomial.

The free commutative ring on a set A of variables is the ring of formal polynomials in those variables with integer coefficients. Each polynomial uses only finitely many variables. Write X(a) for the generator indexed by a. An assignment v from A into a commutative ring R determines a unique ring homomorphism from the free ring to R taking X(a) to v(a). Call this map lift(v). It evaluates polynomials by substitution. A ring homomorphism here preserves zero, one, addition, multiplication and negation.

## A choice that survives evaluation

For every polynomial p we can choose a term t whose value under every compatible assignment v is lift(v)(p). The evaluation identity is `FirstOrder.Ring.realize_termOfFreeCommRing.`

Begin in the free ring itself, assigning X(a) to a. Each variable represents its generator. The term −1 represents the negative unit. Sums and products of represented elements are represented by the corresponding sums and products of their terms. These operations suffice because multiplying −1 by itself gives one, addition gives all positive integers, and multiplication by −1 supplies negatives. Thus a term representing p exists. Choose one.

Apply lift(v) to the value of the chosen term in the free ring. Induction on the tree lets us move the homomorphism through every operation, including both constants. At a variable a we obtain v(a). What remains is exactly the evaluation of the chosen term in R. The construction guarantees existence while leaving the shape of the chosen tree unspecified.

## Exercise

Can two different polynomials agree on every input in a particular field? Try the field with two elements.

Yes. At both zero and one, the polynomial X² − X evaluates to zero. Its coefficient at degree two is one, whereas that of the zero polynomial is zero. Equality as functions in one structure can therefore identify more expressions than equality in the free ring.

[Mathlib.ModelTheory.Algebra.Ring.FreeCommRing](books/ModelTheory/#proof-Algebra.Ring.FreeCommRing).
-/

/-!
# Describing common zeros

Can the language of rings describe a circle when its radius is supplied by the reader? Over the real field, the equation x² + y² = r² does so once r is named. If we are given only the coefficient c = −r², the equation x² + y² + c = 0 works just as well. The parameters available to a formula matter.

Let K be a field. A subset of the tuples over K is definable over a set A of parameters if one formula describes membership using constants from A alongside the ordinary language symbols. The support of a polynomial consists of the monomials with nonzero coefficients. Each monomial is determined by its exponents, only finitely many of which are nonzero.

## From a family of equations to one formula

For a finite set S of polynomials over K, the common zero set of the ideal generated by S is definable over the coefficients occurring on their supports. The precise declaration is `FirstOrder.Ring.mvPolynomial_zeroLocus_definable.`

An ideal generated by S consists of finite sums of products h times p, where h is any polynomial and p belongs to S. A tuple annihilating every generator annihilates every such sum. Conversely, each generator belongs to the ideal. Hence it suffices to test the given generators.

For each p in S, write its finitely many nonzero monomials with separate variables in place of their coefficients. This yields an integer polynomial in the original variables and the new ones. Choose a term representing it by the preceding construction. Substitute the named coefficients for the new variables. Equate the result to zero and take the conjunction over S. The evaluation identity shows that a tuple satisfies this single formula exactly when every generator vanishes. Both uses of finiteness are essential to this construction.

## Exercise

Over any field impose x + y = 1 and xy = 0. Determine the common zero set. For a hint, examine what multiplication by a nonzero element can do.

If x is nonzero, multiplication by its inverse forces y = 0 and then x = 1. If x is zero, y = 1 follows immediately. Both resulting pairs satisfy the equations. For an empty family of equations the conjunction is true and every tuple qualifies. The inverse used in our argument raises a new question about the language itself.

[Mathlib.ModelTheory.Algebra.Ring.Definability](books/ModelTheory/#proof-Algebra.Ring.Definability).
-/

/-!
# A field without a division symbol

How can a language with no division symbol distinguish the integers from the rationals? Ask whether every nonzero x admits some y with xy = 1. In the rationals the answer is yes. In the integers the choice x = 2 defeats every candidate y. A quantifier has done the work we might have expected a new symbol to perform.

A field is a commutative ring with distinct zero and one in which every nonzero element has a multiplicative inverse. The formal theory presents this familiar definition economically. Its nine sentences express additive associativity, a left additive identity, left additive cancellation by negation, multiplicative associativity and commutativity, a left multiplicative identity, existence of inverses away from zero, left distributivity and the existence of two distinct elements.

## Recognizing the axioms

For operations compatible with the ring language, satisfaction of each of these sentences is equivalent to its corresponding algebraic assertion. See `FirstOrder.Field.FieldAxiom.realize_toSentence_iff_toProp.`

The proof considers the nine choices. For each of the seven identities, evaluating the outer universal quantifiers supplies an arbitrary tuple of elements. Evaluation of the two terms uses the compatibility rules, and logical equality says that the two resulting elements coincide. Universal quantification gives precisely the identity for every tuple. In the inverse sentence the outer variable supplies x. When x is zero the implication is true. Otherwise the inner quantifier requires an element y whose product with x is one. Finally, the two existential quantifiers in the last sentence supply a pair, and negated equality says that its entries differ. Each interpretation can be read in reverse.

To package such a model as a field in Lean, fieldOfModelField chooses an inverse for each nonzero element and assigns zero as the inverse of zero. This last assignment makes the operation total. It does not imply that zero times its assigned inverse equals one.

## Exercise

Why include the last sentence? Try a carrier with just one element.

There is only one possible value for every operation. All identities are true. No input is different from zero, so the inverse requirement holds vacuously. Only the demand for two distinct elements excludes this structure. In a genuine field we can therefore count repeated sums of one without the first sum already collapsing to zero.

[Mathlib.ModelTheory.Algebra.Field.Basic](books/ModelTheory/#proof-Algebra.Field.Basic).
-/

/-!
# Counting copies of one

What can a sentence about a single numeral reveal? Add one to itself six times. The answer is zero in the fields of two and three elements. An observation about six alone cannot tell those fields apart. The missing information is the first positive time that the running sum returns to zero.

Write n·1 for the sum of n copies of one, starting with the empty sum zero. The characteristic of a field is the least positive n with n·1 = 0, or zero if no such n exists. In positive characteristic p, division with remainder by p shows that n·1 = 0 exactly when p divides n. Indeed, the multiple of p contributes zero and a positive remainder would contradict minimality if it also vanished.

## Three cases for the theory

For a field K with its compatible language structure, K satisfies fieldOfChar(p) exactly when its characteristic is p. This is `FirstOrder.Field.charP_iff_model_fieldOfChar.`

First note that a positive characteristic must be prime. It cannot be one in a field. If the first vanishing sum had length ab with both factors strictly between one and ab, the product of the two shorter nonzero sums would vanish. A field has no zero divisors, since a nonzero factor can be cancelled using its inverse.

For prime p the theory adds the one sentence p·1 = 0. By divisibility the positive characteristic must divide p, so it equals p. Conversely characteristic p ensures this sentence. For p = 0 the theory adds q·1 ≠ 0 for every prime q. These sentences exclude every possible positive characteristic, and all hold in characteristic zero. For any remaining p the theory includes a contradiction, which agrees with the impossibility just proved.

## Exercise

Could a finite selection of the prime exclusions in the zero case suffice? For a hint, multiply all the primes mentioned and add one.

Any prime divisor r of the resulting integer differs from each chosen prime. For the empty selection use two. The field of residues modulo r satisfies every chosen exclusion while having positive characteristic. Thus this particular infinite list cannot be replaced by a finite sublist. The same finite dependence will soon allow whole sentences to pass from one characteristic to many others.

[Mathlib.ModelTheory.Algebra.Field.CharP](books/ModelTheory/#proof-Algebra.Field.CharP).
-/

/-!
# Which sentences survive a change of characteristic?

Consider the assertion that every element has a square root. It fails in the rational field, yet holds in every algebraically closed field. A field is algebraically closed if every nonconstant polynomial in one variable over it has a root. Division by the leading coefficient reduces the test to monic polynomials, those whose leading coefficient is one. For each positive degree n, quantify over the n remaining coefficients and ask for a root. The resulting list together with fieldOfChar(p) forms ACF(p).

## Transfer across primes

For a fixed sentence in the language of rings, ACF(0) entails it exactly when ACF(p) entails it for infinitely many primes p. The result appears as `FirstOrder.Field.ACF_zero_realize_iff_infinite_ACF_prime_realize.`

First suppose the entailment holds in characteristic zero. Compactness supplies a finite set of axioms that already entails the sentence. To see this, add the negation to the theory and extract a finite unsatisfiable subset. The field laws and monic root requirements in that subset hold in every algebraically closed field. Only finitely many prime exclusions remain. Every prime outside that finite list therefore gives the desired entailment.

For the converse we need completeness of ACF(0). Here is why the categoricity argument applies. Algebraic closures of the rationals provide models. All models are infinite because over a finite field the product of the linear factors X − a over all elements a, plus one, has no root. In an uncountable model, a transcendence basis has the cardinality of the field. Indeed, the field is algebraic over the rational function field on the basis, with at most countably many elements per finite choice of variables. Matching two bases of equal size identifies the rational function fields, and uniqueness of algebraic closure extends that identification. Thus two models disagreeing on a sentence would have isomorphic uncountable elementary extensions of equal size by upward Löwenheim–Skolem, a contradiction.

If ACF(0) fails to entail the sentence, it consequently entails its negation. The first argument then leaves at most finitely many primes where the original sentence can hold, since ACF(p) has a model in the algebraic closure of the prime field.

## Exercise

Can the exceptional primes depend on the sentence? Choose a prime r and examine r·1 ≠ 0.

This sentence holds in characteristic zero and fails in exactly characteristic r among the primes. Varying r places any selected prime among the exceptions. The requirement to fix the sentence before varying the characteristic is indispensable.

[Mathlib.ModelTheory.Algebra.Field.IsAlgClosed](books/ModelTheory/#proof-Algebra.Field.IsAlgClosed).
-/

/-!
# Arithmetic with addition alone

What survives if we remove multiplication from our instructions? On the natural numbers, including zero, the expression x + x + x still gives three times x. The variable appears three times because three was fixed when we wrote the expression. There is no comparable recipe that repeats a symbol y times when y itself is an input.

The Presburger language considered here has constants zero and one and one binary function, addition. Equality belongs to logic. We work in the standard natural numbers with their usual operations. A numeral is a shorthand for a term built by starting at zero and adding one the specified number of times. For instance, the formula saying that x equals y + y for some y defines the even numbers. The quantifier permits a description of a set using an auxiliary variable that the reader cannot see in the answer.

## Terms with a fixed coefficient

For a fixed natural number n, define n copies of a term t recursively. Zero copies give the zero term, and each further copy adds one occurrence of t. At any assignment the resulting term evaluates to the sum of n copies of the value of t. The result is called `realize_nsmul` in the presburger namespace. Its formal statement allows any additive monoid with a specified one. Such a monoid has associative addition and a neutral element zero.

The proof is induction on n. At zero both sides are zero. Assume the assertion for n. Evaluation of the new addition node gives the value of the shorter expression plus the value of t. By the induction hypothesis this is exactly n copies followed by one more copy, as required.

## Exercise

Define the relation x ≤ y and the property that x leaves remainder two on division by three. The language contains neither the order relation nor a remainder operation. Think of what a witness could record.

For the relation ask for a natural z satisfying x + z = y. This gives precisely the nonnegative difference when x ≤ y. For the remainder ask for a natural z with x = z + z + z + 1 + 1. Division with remainder shows that every desired x occurs, and the displayed expression ensures that every solution leaves remainder two. The solutions of the second problem form a progression. Higher-dimensional analogues organize the next argument.

[Mathlib.ModelTheory.Arithmetic.Presburger.Basic](books/ModelTheory/#proof-Arithmetic.Presburger.Basic).
-/

/-!
# A geometry of repeating patterns

Which points can be reached from (1, 2) by repeatedly taking either of the steps (2, 0) and (1, 1)? Choosing the first step m times and the second n times gives (1 + 2m + n, 2 + n). Every such pair occurs, and the order of the steps has no effect.

In a finite power of the natural numbers, a linear set consists of a base vector plus all nonnegative integer combinations of a fixed finite family of vectors called periods. The family may be empty, giving just the base. A semilinear set is a finite union of linear sets. This definition includes the empty union. Coordinate projection preserves linearity because projecting the base and periods gives exactly the projected combinations. It therefore preserves semilinearity as well.

## The one-dimensional test

`Nat.isSemilinearSet_iff_ultimately_periodic` identifies the semilinear subsets of the natural numbers. Membership must repeat with some positive period p from some threshold k onward. In symbols, for every x ≥ k, membership of x is equivalent to membership of x + p.

To see this, take one linear set. If every generator is zero, it is a singleton. Otherwise choose a positive generator d. For each residue modulo d attained by the set, select its least element in that residue class. Adding d repeatedly stays in the set and covers every larger number of that class. Thus the set is a finite union of progressions. A common positive multiple of all their steps works beyond every starting point and every exceptional singleton. With no progressions take period one. The same reasoning handles any finite union.

Conversely, suppose we have k and p. Keep the finitely many members below k as singletons. For each member in the interval from k through k + p − 1, include the progression starting there with step p. Repeated application of the membership equivalence, together with division of x − k by p, proves exact coverage.

## Exercise

Describe the set generated from zero by steps four and six. Use residues modulo four.

The least attained numbers in the two even classes are zero and six. All generators are even, so no odd class occurs. The progressions beginning at zero and six with step four yield zero and every even number at least four. Period two works from four onward. The period need not be among the original steps.

[Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs](books/ModelTheory/#proof-Arithmetic.Presburger.Semilinear.Defs).
-/

/-!
# When descriptions overlap

What happens when two witnesses have to work for the same point? A number of the form 1 + 4m can also be of the form 3 + 6n. Reducing the equality modulo six gives 4m congruent to two, so m has remainder two modulo three. The common numbers form the progression 9 + 12t. In several dimensions we need a systematic version of this calculation.

## Recording each step as a column

The matrix description in `Nat.isLinearSet_iff_exists_matrix` says that a linear set is exactly a set of vectors b + Ax as x ranges over natural coefficient vectors of some fixed finite length. To prove this, put a finite list of period vectors into the columns of A and let b be the base. Each row of the matrix product computes the sum of the corresponding coordinates weighted by the step counts. Every choice of counts gives an allowed point and every allowed sum determines a choice of counts. Conversely, use the columns of any such matrix as generators. Repeated columns can be combined by adding their coefficients. With no columns the product is zero.

For two descriptions b + Ax and c + By, the shared points come from solutions of b + Ax = c + By. The general linear equation theorem in this chapter establishes semilinearity of those solutions. Its proof exploits the following closure property. If z, z + u and z + v solve an affine equation, then so does z + u + v. Indeed, adding the last two equalities and cancelling the equality at z proves the assertion. Here the variables of the two descriptions are collected into one tuple z.

The chapter also proves closure under set difference. A useful consequence is IsSemilinearSet.compl. In a finitely generated commutative monoid the whole space is linear, with base zero and the given generators as periods. Taking its difference with the specified semilinear set proves the complement assertion. Finite powers of the natural numbers qualify because the coordinate unit vectors generate them.

## Exercise

Find the intersection of (m, 2m) with (1 + n, 2 + n) as m and n range independently over natural numbers. Use equality of first coordinates to eliminate m.

Substitution gives 2 + 2n = 2 + n, forcing n = 0 and m = 1. The intersection is the singleton containing (1, 2). Its matrix description needs no columns.

[Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic](books/ModelTheory/#proof-Arithmetic.Presburger.Semilinear.Basic).
-/

/-!
# The sentence that addition cannot express

Could quantifiers compensate for the missing multiplication symbol? Suppose a formula described all triples (z, x, y) with z = xy. Repeating the same input in its last two places would give a formula for z = x². Asking whether some such x exists would then describe all squares. The increasing gaps between squares will force a contradiction.

## Translating formulas into sets

In a finite power of the natural numbers the definable sets in our language are exactly the semilinear sets. This is `definable_iff_isSemilinearSet` in the presburger namespace. Allowing natural numbers as parameters leaves the conclusion unchanged.

For one direction write a linear set as b + Ax. Use an existential variable for each step count and one equation for each output coordinate. The entries of A are fixed coefficients, so repeated addition expresses each equation. Finite disjunction describes a finite union. Even the constants can be written as numerals.

For the reverse direction observe by induction that each term evaluates to a constant plus a sum of fixed natural multiples of variables. A variable has one coefficient equal to one, a constant has all coefficients zero, and addition adds the corresponding coefficients. Atomic equalities thus give semilinear sets by the linear equation result. Negation takes complements, conjunction takes intersections, and existential quantification projects away the coordinate of the witness. Each operation preserves semilinearity. Universal quantification is negation of an existential counterexample. Induction on formulas now concludes the proof.

## Why multiplication fails

By the one-dimensional test, the hypothetical set of squares would repeat with period p greater than zero above a threshold k. Choose n at least as large as both k and p. Since n² is a square above or at the threshold, n² + p must be another square. But the next square is n² + 2n + 1, strictly greater than n² + p. This contradiction proves `mul_not_definable.`

## Exercise

Can an infinite definable subset of the naturals have arbitrarily long gaps between consecutive members? Try using a single member above the threshold.

No. Every member beyond the threshold has another member exactly p steps later. Its next member is therefore at most p steps away. Only finitely many smaller members remain, so the largest of their successive gaps and p gives a global bound. This conclusion concerns infinite sets in the standard natural numbers with addition alone.

[Mathlib.ModelTheory.Arithmetic.Presburger.Definability](books/ModelTheory/#proof-Arithmetic.Presburger.Definability).
-/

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

/-!
# Getting the ultrafilter for free

The product proof has left us with a debt. Given all finite lists of requests, can we really decide which sets of lists are large? We shall pay the debt here. It would be enough to invoke a maximality principle. Instead we prove the precise principle we need so that even this step can be checked with Lean's basic library.

## How to keep making choices without a clock

Imagine a collection of acceptable families of sets. A family is better when it contains every set in the old one. Each time a strict improvement exists, choose one. What happens after infinitely many improvements? If the families form a chain, meaning that any two are comparable by inclusion, we can try their union. For filters the critical fact is that any two sets in the union already occur together in one member of the chain.

There is a trap. Our choice of improvement need not respect inclusion. Starting from a smaller family might lead us in a completely different direction. We shall therefore construct the stages reachable by one fixed choice function, and prove that these stages themselves form a chain. There is then a last stage, the union of them all. Its chosen improvement is also a stage. Hence it cannot be strictly larger.

We work first with arbitrary subsets of a type X. Write A ⊑ B for inclusion. In this argument a family of subsets is a predicate on subsets. Its union consists of the elements belonging to some selected subset. Fix a starting subset and an operation f that never shrinks a subset. The inductive definition permits the starting point, one step of f, and unions of nonempty collections of previous stages. No clock or numbering of stages is necessary.
-/

namespace MathBooks.ModelTheory.Maximal

universe u

variable {X : Type u}

def inc (A B : X → Prop) := ∀ x, A x → B x

local infix:50 " ⊑ " => inc

def join (C : (X → Prop) → Prop) (x : X) := ∃ A, C A ∧ A x

theorem chainInc {A B C : X → Prop} (h : A ⊑ B) (k : B ⊑ C) :
    A ⊑ C := fun x a => k x (h x a)

inductive Stage (r : X → Prop) (f : (X → Prop) → X → Prop) :
    (X → Prop) → Prop where
  | root : Stage r f r
  | next {A} : Stage r f A → Stage r f (f A)
  | limit (C : (X → Prop) → Prop) : (∃ A, C A) →
      (∀ A, C A → Stage r f A) → Stage r f (join C)

variable {r : X → Prop} {f : (X → Prop) → X → Prop}

theorem startsBelow (grow : ∀ A, A ⊑ f A) {B} (hb : Stage r f B) :
    r ⊑ B := by
  induction hb with
  | root => exact fun _ h => h
  | next _ ih => exact chainInc ih (grow _)
  | limit C ne _ ih =>
    obtain ⟨A, a⟩ := ne
    exact fun x hx => ⟨A, a, ih A a x hx⟩

/-!
## A barrier at a stage

Call a stage A safe if, for every strictly smaller stage D, its successor f D is still contained in A. Assume for a moment that A is safe. We claim that every stage B either lies inside A or contains all of f A. This stronger comparison will let us prove safety itself.

**Proof.** Induct on the construction of B. The starting point lies in A. At a successor, a stage already containing f A retains it. A proper subset of A has its successor in A by safety, while A itself has successor f A. At a union, if every member lies inside A, so does the union. Otherwise a member contains f A and passes it to the union. This proves the claim.
-/

def Safe (r : X → Prop) (f : (X → Prop) → X → Prop) (A : X → Prop) :=
  ∀ D, Stage r f D → D ⊑ A → ¬ A ⊑ D → f D ⊑ A

theorem barrier (grow : ∀ A, A ⊑ f A) {A} (ha : Stage r f A)
    (ok : Safe r f A) {B} (hb : Stage r f B) : B ⊑ A ∨ f A ⊑ B := by
  induction hb with
  | root => exact .inl (startsBelow grow ha)
  | @next D hd ih =>
    rcases ih with h | h
    · by_cases k : A ⊑ D
      · have eq : D = A :=
          funext fun x => propext ⟨h x, k x⟩
        rw [eq]
        exact .inr (fun _ a => a)
      · exact .inl (ok D hd h k)
    · exact .inr (chainInc h (grow _))
  | limit C _ _ ih =>
    by_cases k : ∃ D, C D ∧ f A ⊑ D
    · obtain ⟨D, d, h⟩ := k
      exact .inr (fun x hx => ⟨D, d, h x hx⟩)
    · left
      rintro x ⟨D, d, hx⟩
      exact ((ih D d).resolve_right (fun e => k ⟨D, d, e⟩)) x hx

/-!
**Safety theorem.** Every stage is safe.

**Proof.** No stage lies strictly below the starting point. Now suppose A is safe and D is strictly below f A. By the barrier at A, the stage D lies inside A. If it is A, its successor is f A. Otherwise safety puts its successor inside A and therefore inside f A.

Finally let D be strictly below a union of safe stages. Some member B of the union must fail to lie in D. Were all of them contained in D, so would be the union. The barrier at B puts D inside B, since the alternative would put even f B inside D. Thus D is strictly smaller than B. Its successor lies in B by safety, as required. We have proved safety without ever assuming that f preserves inclusion.
-/

theorem safety (grow : ∀ A, A ⊑ f A) {A} (ha : Stage r f A) :
    Safe r f A := by
  induction ha with
  | root =>
    intro D hd _ bad
    exact False.elim (bad (startsBelow grow hd))
  | @next B hb ih =>
    intro D hd _ bad
    have db := (barrier grow hb ih hd).resolve_right bad
    by_cases bd : B ⊑ D
    · have eq : D = B := funext fun x => propext ⟨db x, bd x⟩
      rw [eq]
      exact fun _ h => h
    · exact chainInc (ih D hd db bd) (grow B)
  | limit C _ prev ih =>
    intro D hd _ bad
    have member : ∃ B, C B ∧ ¬ B ⊑ D := by
      apply Classical.byContradiction
      intro none
      apply bad
      rintro x ⟨B, b, hx⟩
      exact Classical.byContradiction fun h =>
        none ⟨B, b, fun bd => h (bd x hx)⟩
    obtain ⟨B, b, bd⟩ := member
    have db := (barrier grow (prev B b) (ih B b) hd).resolve_right
      (fun e => bd (chainInc (grow B) e))
    exact fun x hx => ⟨B, b, ih B b D hd db bd x hx⟩

theorem comparable (grow : ∀ A, A ⊑ f A) {A B} (ha : Stage r f A)
    (hb : Stage r f B) : A ⊑ B ∨ B ⊑ A := by
  rcases barrier grow ha (safety grow ha) hb with h | h
  · exact .inr h
  · exact .inl (chainInc (grow A) h)

/-!
## A maximal family

Suppose the acceptable subsets include the starting point and are closed under unions of nonempty chains. For each subset A select a superset B. When A is acceptable, require B to be acceptable too and insist on strict growth whenever possible. If no strict improvement exists choose A. For an unacceptable A there is no requirement beyond inclusion.

Every stage is acceptable by induction, since the comparison theorem justifies taking unions. The union M of all stages is a stage, and the improvement of M is a stage too. Hence that improvement lies in M. Our choice rule implies that every acceptable superset of M lies in M. This is maximality. It does not assert that M contains every other acceptable subset.
-/

def Closed (good : (X → Prop) → Prop) :=
  ∀ C : (X → Prop) → Prop, (∃ A, C A) → (∀ A, C A → good A) →
    (∀ A B, C A → C B → A ⊑ B ∨ B ⊑ A) → good (join C)

theorem maximal (good : (X → Prop) → Prop) (hr : good r)
    (closed : Closed good) :
    ∃ M, r ⊑ M ∧ good M ∧ ∀ B, good B → M ⊑ B → B ⊑ M := by
  have improve (A : X → Prop) : ∃ B, A ⊑ B ∧
      (good A → good B) ∧ (B ⊑ A → ∀ D, good D → A ⊑ D → D ⊑ A) := by
    by_cases h : ∃ D, good D ∧ A ⊑ D ∧ ¬ D ⊑ A
    · obtain ⟨D, ok, ad, da⟩ := h
      exact ⟨D, ad, fun _ => ok, fun e => False.elim (da e)⟩
    · exact ⟨A, fun _ a => a, fun a => a, fun _ D d ad =>
        Classical.byContradiction fun da => h ⟨D, d, ad, da⟩⟩
  let step := fun A => Classical.choose (improve A)
  have grow : ∀ A, A ⊑ step A := fun A => (Classical.choose_spec (improve A)).1
  have valid {A} (ha : Stage r step A) : good A := by
    induction ha with
    | root => exact hr
    | @next B _ ih => exact (Classical.choose_spec (improve B)).2.1 ih
    | limit C ne prev ih =>
      exact closed C ne ih (fun A B a b => comparable grow (prev A a) (prev B b))
  let M := join (Stage r step)
  have hm : Stage r step M :=
    Stage.limit _ ⟨r, Stage.root⟩ (fun _ h => h)
  have back : step M ⊑ M := fun x hx => ⟨step M, Stage.next hm, hx⟩
  exact ⟨M, startsBelow grow hm, valid hm,
    (Classical.choose_spec (improve M)).2.2 back⟩

end MathBooks.ModelTheory.Maximal

/-!
## From maximality to a decision

A proper filter contains the whole index set, is upward closed, is closed under intersections, and excludes the empty set. It meets the union requirement. Indeed, a nonempty chain supplies a member containing the whole set. No member contains the empty set. Upward closure is inherited from the member containing the given set. Finally, two proposed members of the union occur together in the larger of the two filters that supplied them. That filter contains their intersection.

Suppose we want to add a set P to a filter F. The smallest possible extension consists of all sets containing S ∩ P for some S already in F. It contains P by taking S to be the whole set, and contains any old member S by using S itself. To intersect two such sets use the intersection of their two old witnesses. There is exactly one danger. If the empty set enters, some old S is disjoint from P. Then the complement of P was already in F. Conversely that complement would force the empty intersection.

It follows that a maximal proper filter decides P. Either its complement belongs to the filter, or we can adjoin P and maximality says it was there already. Both cannot belong to a proper filter.
-/

namespace MathBooks.ModelTheory.Products

open MathBooks.ModelTheory.Maximal

local infix:50 " ⊑ " => inc

variable {I : Type}

structure Proper (F : (I → Prop) → Prop) : Prop where
  full : F (fun _ => True)
  up : ∀ {P Q}, (∀ i, P i → Q i) → F P → F Q
  meet : ∀ {P Q}, F P → F Q → F (fun i => P i ∧ Q i)
  empty : ¬ F (fun _ => False)

theorem chainUnion : Closed (@Proper I) := by
  intro C ne good linear
  obtain ⟨D, d⟩ := ne
  constructor
  · exact ⟨D, d, (good D d).full⟩
  · rintro P Q le ⟨A, a, hp⟩
    exact ⟨A, a, (good A a).up le hp⟩
  · rintro P Q ⟨A, a, hp⟩ ⟨B, b, hq⟩
    rcases linear A B a b with ab | ba
    · exact ⟨B, b, (good B b).meet (ab P hp) hq⟩
    · exact ⟨A, a, (good A a).meet hp (ba Q hq)⟩
  · rintro ⟨A, a, bad⟩
    exact (good A a).empty bad

def adjoin (F : (I → Prop) → Prop) (P Q : I → Prop) :=
  ∃ S, F S ∧ ∀ i, S i → P i → Q i

theorem stillProper {F : (I → Prop) → Prop} (h : Proper F)
    {P : I → Prop} (free : ¬ F (fun i => ¬ P i)) : Proper (adjoin F P) := by
  constructor
  · exact ⟨_, h.full, fun _ _ _ => True.intro⟩
  · rintro A B le ⟨S, hs, a⟩
    exact ⟨S, hs, fun i s p => le i (a i s p)⟩
  · rintro A B ⟨S, hs, a⟩ ⟨T, ht, b⟩
    exact ⟨_, h.meet hs ht, fun i e p => ⟨a i e.1 p, b i e.2 p⟩⟩
  · rintro ⟨S, hs, empty⟩
    exact free (h.up (fun i s p => empty i s p) hs)

theorem decideSets {F : (I → Prop) → Prop} (h : Proper F) :
    ∃ V : Vote I, F ⊑ V.large := by
  obtain ⟨M, fm, m, last⟩ := maximal Proper h chainUnion
  have rule (P : I → Prop) : M (fun i => ¬ P i) ↔ ¬ M P := by
    constructor
    · intro n p
      exact m.empty (m.up (fun _ e => e.1 e.2) (m.meet n p))
    · intro np
      apply Classical.byContradiction
      intro free
      have larger : M ⊑ adjoin M P :=
        fun S s => ⟨S, s, fun _ x _ => x⟩
      exact np (last _ (stillProper m free) larger P
        ⟨_, m.full, fun _ _ p => p⟩)
  exact ⟨⟨M, m.full, m.up, m.meet, rule⟩, fm⟩

/-!
## All finite requests at once

Return to the finite lists. Say that a list b covers a when it contains every entry of a. The cone of a consists of its covers. Call a set large for now if it contains a cone. The whole space contains the cone of the empty list. A cone always contains its defining list, so the empty set cannot be large. Supersets plainly work. The cone of the concatenation of two lists sits in both original cones, which proves the intersection rule. We have obtained a proper filter.

By the previous theorem there is an ultrafilter extending this filter. It contains the cone of each singleton list. Thus it is fine. No decision can invalidate any of our original requests.

**Compactness for graph formulas.** If every finite list of formulas from an indexed family is simultaneously satisfiable, the entire family is simultaneously satisfiable.

**Proof.** Choose a model with an assignment for each list. Construct the fine ultrafilter just proved to exist and apply the product construction from the preceding chapter. The same assignment in the product works for every request. For the converse, restrict this common solution to any list. The proof uses small graphs and an index type in the same universe. It allows repetitions in a list and free variables shared between formulas.
-/

variable {J : Type}

def covers (b a : List J) := ∀ j ∈ a, j ∈ b

def coneFilter (P : List J → Prop) :=
  ∃ a, ∀ b, covers b a → P b

theorem properCones : Proper (@coneFilter J) := by
  constructor
  · exact ⟨[], fun _ _ => True.intro⟩
  · rintro A B le ⟨a, h⟩
    exact ⟨a, fun b e => le b (h b e)⟩
  · rintro A B ⟨a, h⟩ ⟨b, k⟩
    refine ⟨a ++ b, fun c e => ⟨h c ?_, k c ?_⟩⟩
    · exact fun j hj => e j (List.mem_append.mpr (.inl hj))
    · exact fun j hj => e j (List.mem_append.mpr (.inr hj))
  · rintro ⟨a, h⟩
    exact h a (fun _ e => e)

theorem fineVote : ∃ V : Vote (List J), ∀ j, V.large (fun l => j ∈ l) := by
  obtain ⟨V, contain⟩ := decideSets (properCones (J := J))
  exact ⟨V, fun j => contain _ ⟨[j], fun b e => e j (by simp)⟩⟩

theorem graphCompactness (p : J → FirstOrder) :
    (∃ G : Digraph.{0}, ∃ a : Nat → G.Carrier, ∀ j, (p j).eval G a) ↔
    ∀ l : List J, ∃ H : Digraph.{0}, ∃ s : Nat → H.Carrier,
      ∀ j ∈ l, (p j).eval H s := by
  constructor
  · rintro ⟨G, a, h⟩ l
    exact ⟨G, a, fun j _ => h j⟩
  · intro fin
    obtain ⟨V, fine⟩ := fineVote (J := J)
    let G := fun l => Classical.choose (fin l)
    have ok (l : List J) : ∃ s : Nat → (G l).Carrier,
        ∀ j ∈ l, (p j).eval (G l) s := Classical.choose_spec (fin l)
    exact assemble p V fine G (fun l => Classical.choose (ok l))
      (fun l => Classical.choose_spec (ok l))

/-!
**Exercise.** Where would the proof fail if we allowed each formula on a finite list to use its own assignment?

**Hint.** Use two variables and only equality.

**Solution.** The requirements that the two variables agree and that they differ can each be met in the same two-vertex graph. They cannot share an assignment. In the proof there would be no common row for a variable at a list containing both requests. For sentences this particular difficulty disappears because their truth is independent of the assignment.
-/

end MathBooks.ModelTheory.Products

/-!
# Three arguments to keep at hand

## Where compactness enters a proof

Suppose the observations on a class of structures force a conclusion. How much of that evidence does a proof actually need? In the elementary example of transitivity, two edges and the transitivity law already force the third edge. An infinite theory offers no such obvious stopping point.

Call a family of requirements finitely satisfiable if every finite list of requirements has a common model. Here a requirement is represented by its truth predicate on a type of models. This suppresses syntax, so the compactness assumption below is essential. For arbitrary predicates compactness can fail. On the natural numbers require the chosen number to exceed each given bound. Every finite list has a solution. The whole family has none.

The following finite consequence lemma assumes compactness for failures of the proposed conclusion. In a first-order setting the failure is expressed by the negation of a sentence. Apply compactness to the theory together with that negation. The full first-order compactness theorem appears in the accompanying Satisfiability development.

**Proof.** Suppose that no finite list suffices. For any proposed list there must be a model satisfying the list and falsifying the conclusion, since otherwise that list would suffice. Compactness yields a single countermodel meeting all requirements. This contradicts the stated consequence.
-/

namespace ModelTheoryWorkshop

theorem finiteEvidence {M I : Type} (req : I → M → Prop) (goal : M → Prop)
    (compact :
      (∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m) →
      ∃ m, (∀ i, req i m) ∧ ¬ goal m)
    (forced : ∀ m, (∀ i, req i m) → goal m) :
    ∃ s : List I, ∀ m, (∀ i ∈ s, req i m) → goal m := by
  apply Classical.byContradiction
  intro fail
  have localFailure : ∀ s : List I, ∃ m, (∀ i ∈ s, req i m) ∧ ¬ goal m := by
    intro s
    apply Classical.byContradiction
    intro none
    apply fail
    refine ⟨s, ?_⟩
    intro m hm
    exact Classical.byContradiction (fun bad => none ⟨m, hm, bad⟩)
  obtain ⟨m, hm, bad⟩ := compact localFailure
  exact bad (forced m hm)

/-!
## Eliminating a point between bounds

Consider a dense strict linear order without endpoints. Density means that whenever a is below b, some point lies strictly between them. A strict order is transitive and irreflexive. Linearity makes distinct elements comparable. The endpoint condition means there is a point on either side of each element.

For example, a point above both 2 and 5 but below 6 exists in the rational order. The midpoint of 5 and 6 works. The integers show why the density assumption is important. They satisfy both required comparisons with 6 yet leave no room for the new point.

**Elimination step.** A witness above a and b and below c exists exactly when both a and b are below c. Transitivity gives necessity. Conversely compare a and b. Choose a point between the larger lower bound and c, then use transitivity for the smaller bound. If the bounds coincide, use density once. This proof only uses the displayed properties.
-/

theorem eliminateInterval {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (a b c : A) :
    (∃ z, r a z ∧ r b z ∧ r z c) ↔ r a c ∧ r b c := by
  constructor
  · rintro ⟨z, ha, hb, hc⟩
    exact ⟨step a z c ha hc, step b z c hb hc⟩
  · rintro ⟨ha, hb⟩
    rcases linear a b with h | e | h
    · obtain ⟨z, hz, hc⟩ := dense b c hb
      exact ⟨z, step a b z h hz, hz, hc⟩
    · subst b
      obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, hz, hc⟩
    · obtain ⟨z, hz, hc⟩ := dense a c ha
      exact ⟨z, hz, step b a z h hz, hc⟩

/-!
**Exercise.** Eliminate one existential quantifier in an arbitrary formula of the pure strict order language, assuming the inner formula has no quantifiers.

**Hint.** Put the Boolean combination in disjunctive normal form and distribute the quantifier across its finite disjunction.

**Solution.** Expand a failed strict comparison into equality or the reverse comparison. Similarly replace a disequality by the two possible strict comparisons. Remove reflexive comparisons according to their truth value. Each remaining conjunction either specifies the new point by an equality, in which case substitute that value throughout, or gives finitely many strict upper and lower bounds. Conditions that omit the new variable can be kept unchanged.

When both lists are nonempty require every lower bound to be below every upper bound. These finitely many comparisons suffice by taking a greatest lower entry and a least upper entry and using density. A single nonempty list is handled by the absence of endpoints. With both lists empty use nonemptiness. The resulting disjunction is quantifier-free. Negation converts universal quantification to the existential case. Induction from the innermost binder eliminates all quantifiers. The rest of this workshop formalizes witness elimination for lists of bounds and for finite disjunctions of normalized clauses. The conversion of arbitrary Boolean syntax to that normal form remains a separate step.

## From two inequalities to arbitrarily many

The choice of witness should be uniform in the length of the lists. In the rational order, require a point above 1, 3 and 2 and below 9 and 5. The tightest lower bound is 3 and the tightest upper bound is 5, so 4 works. Repetitions change neither conclusion. A list is useful here because a formula can repeat a parameter and because we can prove statements about lists by induction.

Write r for the strict comparison and use the relation x ≤ y defined by x = y or r x y. Transitivity of r gives transitivity of this auxiliary relation. Totality says that for any two elements at least one dominates the other. In a nonempty list a maximum can be chosen from the entries themselves. To see this, start with the head as the maximum of a singleton. If the tail is nonempty, compare the head with a maximum of the tail. When the head dominates that maximum, transitivity makes the head dominate every tail entry. Otherwise the tail maximum dominates the entire list. The same argument in the reversed relation finds a minimum.

**Theorem.** Given two nonempty lists of strict lower and upper bounds, a common witness exists exactly when every lower entry precedes every upper entry.

**Proof.** Transitivity through a witness gives each requested comparison. In the reverse direction take a maximum lower entry and a minimum upper entry. Both are drawn from their own lists, so the comparisons give a strict inequality between them. Density supplies a point between these two selected entries. Every lower entry either equals the maximum or lies strictly before it. In the latter case use transitivity to reach the witness. Every upper entry either equals the minimum or lies strictly after it, so the same reasoning applies on that side.

**Exercise.** Explain why replacing strict pairwise comparisons by weak ones is insufficient, even when neither list is empty and the order is dense.

**Solution.** Use the singleton list containing 0 on both sides. Their weak comparison holds by equality. A strict witness would satisfy 0 < z < 0 and transitivity would give 0 < 0, contradicting irreflexivity.

The Lean proof isolates the list argument from order theory. The helper only needs a transitive, total relation and returns an entry together with the evidence that it dominates the list. In the theorem we use it once for the weak comparison and once for its reverse.
-/

theorem listDominatingEntry {A : Type} (le : A → A → Prop)
    (trans : ∀ x y z, le x y → le y z → le x z)
    (total : ∀ x y, le x y ∨ le y x) (head : A) (tail : List A) :
    ∃ m, m ∈ head :: tail ∧ ∀ a ∈ head :: tail, le a m := by
  induction tail generalizing head with
  | nil =>
    have reflexive : le head head := (total head head).elim id id
    refine ⟨head, List.mem_cons_self, ?_⟩
    intro a ha
    have same : a = head := List.mem_singleton.mp ha
    simpa [same] using reflexive
  | cons next rest ih =>
    obtain ⟨m, hm, dominates⟩ := ih next
    rcases total head m with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | mem
      · simpa [eq] using h
      · exact dominates a mem
    · refine ⟨head, List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with eq | mem
      · subst a
        exact (total head head).elim id id
      · exact trans a m head (dominates a mem) h

theorem eliminateFiniteInterval {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (lo hi : A) (lower upper : List A) :
    (∃ z, (∀ a ∈ lo :: lower, r a z) ∧
      (∀ b ∈ hi :: upper, r z b)) ↔
    (∀ a ∈ lo :: lower, ∀ b ∈ hi :: upper, r a b) := by
  let weak := fun x y => (x : A) = y ∨ r x y
  have weakTrans : ∀ x y z, weak x y → weak y z → weak x z := by
    intro x y z hxy hyz
    rcases hxy with eq | hxy
    · cases eq
      exact hyz
    rcases hyz with eq | hyz
    · cases eq
      exact Or.inr hxy
    · exact Or.inr (step x y z hxy hyz)
  have weakTotal : ∀ x y, weak x y ∨ weak y x := by
    intro x y
    rcases linear x y with xy | eq | yx
    · exact Or.inl (Or.inr xy)
    · exact Or.inl (Or.inl eq)
    · exact Or.inr (Or.inr yx)
  constructor
  · rintro ⟨z, left, right⟩ a ha b hb
    exact step a z b (left a ha) (right b hb)
  · intro comparisons
    obtain ⟨a, ha, greatest⟩ := listDominatingEntry weak weakTrans weakTotal lo lower
    obtain ⟨b, hb, least⟩ := listDominatingEntry (fun x y => weak y x)
      (fun x y z hxy hyz => weakTrans z y x hyz hxy)
      (fun x y => (weakTotal x y).symm) hi upper
    obtain ⟨z, left, right⟩ := dense a b (comparisons a ha b hb)
    refine ⟨z, ?_, ?_⟩
    · intro x hx
      rcases greatest x hx with eq | lt
      · simpa [eq] using left
      · exact step x a z lt left
    · intro y hy
      rcases least y hy with eq | lt
      · simpa [eq] using right
      · exact step z b y right lt

/-!
## What if there is no bound on one side?

Take the rational constraints 7 < z and 11 < z, with no upper bound.
There is no pair of bounds to compare, and a witness such as 12 exists.
In the nonpositive rational numbers the constraint 0 < z would fail.
An upper endpoint can therefore obstruct a witness even in a dense order.
The missing condition here is that every point has a strictly greater point.
For an upper list with no lower bounds, we need the corresponding condition
in the opposite direction.

**Lemma.** Let r be transitive, with any two elements strictly comparable
unless they are equal. Assume a nonempty domain and assume each point has
a strictly greater point. Then every finite list has a point strictly above
all its entries.

**Proof.** For the empty list choose any point. For a head a and a tail,
induction supplies a witness w for the tail. If a precedes w, then w
serves again. If a equals w, take a point above w. If w precedes a,
take a point above a. Transitivity shows that every tail entry precedes
the new point in the last two cases.
-/

theorem existsBeyondBounds {A : Type} [Nonempty A] (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (unbounded : ∀ x, ∃ y, r x y) (bounds : List A) :
    ∃ z, ∀ x ∈ bounds, r x z := by
  induction bounds with
  | nil =>
    obtain ⟨z⟩ := ‹Nonempty A›
    exact ⟨z, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a tail ih =>
    obtain ⟨w, hw⟩ := ih
    rcases linear a w with aw | eq | wa
    · refine ⟨w, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact aw
      · exact hw x hx
    · subst a
      obtain ⟨z, wz⟩ := unbounded w
      refine ⟨z, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact wz
      · exact step x w z (hw x hx) wz
    · obtain ⟨z, az⟩ := unbounded a
      refine ⟨z, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact az
      · exact step x w z (hw x hx) (step w a z wa az)

/-!
**Theorem.** In a nonempty dense strict linear order without endpoints,
a point strictly between two finite lists of bounds exists if and only if
every lower entry precedes every upper entry. The lists may be empty.

**Proof.** Every witness yields the comparisons by transitivity. If both
lists are nonempty, the finite interval theorem selects a witness between
the greatest lower entry and the least upper entry. If the upper list is
empty, the preceding lemma yields a point above the lower list. If the
lower list is empty, apply that lemma in the reversed order to obtain a
point below the upper list. With two empty lists either application gives
a point because the domain is nonempty.
-/

theorem eliminateBounds {A : Type} [Nonempty A] (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (lower upper : List A) :
    (∃ z, (∀ a ∈ lower, r a z) ∧ (∀ b ∈ upper, r z b)) ↔
    (∀ a ∈ lower, ∀ b ∈ upper, r a b) := by
  constructor
  · rintro ⟨z, left, right⟩ a ha b hb
    exact step a z b (left a ha) (right b hb)
  · intro comparisons
    cases lower with
    | nil =>
      have reverseLinear : ∀ x y, r y x ∨ x = y ∨ r x y := by
        intro x y
        rcases linear x y with xy | eq | yx
        · exact Or.inr (Or.inr xy)
        · exact Or.inr (Or.inl eq)
        · exact Or.inl yx
      obtain ⟨z, hz⟩ := existsBeyondBounds (fun x y => r y x)
        (fun x y z xy yz => step z y x yz xy) reverseLinear below upper
      exact ⟨z, fun _ ha => False.elim (List.not_mem_nil ha), hz⟩
    | cons a rest =>
      cases upper with
      | nil =>
        obtain ⟨z, hz⟩ := existsBeyondBounds r step linear above (a :: rest)
        exact ⟨z, hz, fun _ hb => False.elim (List.not_mem_nil hb)⟩
      | cons b more =>
        exact (eliminateFiniteInterval r step linear dense a b rest more).mpr comparisons

/-!
**Exercise.** A finite lower list contains a point a. The same point
occurs in the upper list. Show that no strict witness can exist, even if
the domain itself has no endpoints. This also explains why the weak
comparisons proposed in the preceding exercise are insufficient.

**Solution.** If there were a witness z, membership in the two lists
would give a before z and z before a. Their composition contradicts
irreflexivity at a.
-/

theorem noWitnessAtSharedBound {A : Type} (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (irrefl : ∀ x, ¬ r x x) (lower upper : List A)
    (a : A) (ha : a ∈ lower) (hb : a ∈ upper) :
    ¬ ∃ z, (∀ x ∈ lower, r x z) ∧ (∀ y ∈ upper, r z y) := by
  rintro ⟨z, left, right⟩
  exact irrefl a (step a z a (left a ha) (right a hb))

/-!
## Equalities determine the witness

Consider a conjunction that requires 2 < z, z = 4 and z < 7. The equality
tells us what to substitute for z. The resulting checks are 2 < 4 and 4 < 7.
Adding z = 5 makes the same substitution fail that equality. This argument
does not use density. Density becomes useful when inequalities leave
the choice of z open.

A normalized order clause records four kinds of requirements. A proposition
called the side condition records tests that do not involve the witness.
Three finite lists record the points that the witness must equal, precede,
or follow. All parameters have already been interpreted as elements of the
order. A witness satisfies the clause if the side condition is true, it equals
every prescribed point, it lies above all lower bounds, and it lies below all
upper bounds. Empty lists contribute no requirements.
-/

structure OrderClause (A : Type) where
  side : Prop
  pins : List A
  lower : List A
  upper : List A

def OrderClause.Holds {A : Type} (c : OrderClause A)
    (r : A → A → Prop) (z : A) : Prop :=
  c.side ∧ (∀ a ∈ c.pins, z = a) ∧
    (∀ a ∈ c.lower, r a z) ∧ (∀ b ∈ c.upper, r z b)

def OrderClause.Checks {A : Type} (c : OrderClause A)
    (r : A → A → Prop) : Prop :=
  match c.pins with
  | a :: _ => c.Holds r a
  | [] => c.side ∧ (∀ a ∈ c.lower, ∀ b ∈ c.upper, r a b)

/-!
**Theorem.** Under the hypotheses of the finite bounds theorem, a
normalized clause has a witness exactly when its checks hold. If the
list of equalities is nonempty, the checks substitute the first pinned
value throughout. Otherwise, the checks require the side condition and
all the lower-to-upper comparisons.

**Proof.** When there is a first pinned value a, every witness equals a
because a belongs to the list. Substituting that equality in the
hypothesis gives the checks. Conversely, if the checks hold, choose a.
With an empty list of equalities, no equation constrains the witness.
A witness gives the side condition and the pairwise comparisons via the
finite bounds theorem. Given the side condition and those comparisons,
the same theorem supplies a witness. The equality requirement is then
vacuous.
-/

theorem OrderClause.exists_iff_checks {A : Type} [Nonempty A]
    (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (c : OrderClause A) :
    (∃ z, c.Holds r z) ↔ c.Checks r := by
  unfold OrderClause.Checks
  cases pinsEq : c.pins with
  | nil =>
    have bounds := eliminateBounds r step linear dense above below c.lower c.upper
    constructor
    · rintro ⟨z, h⟩
      rcases h with ⟨side, _, left, right⟩
      exact ⟨side, bounds.mp ⟨z, left, right⟩⟩
    · rintro ⟨side, checks⟩
      obtain ⟨z, left, right⟩ := bounds.mpr checks
      refine ⟨z, side, ?_, left, right⟩
      intro a ha
      exact False.elim (List.not_mem_nil (pinsEq ▸ ha))
  | cons a rest =>
    constructor
    · rintro ⟨z, h⟩
      have mem : a ∈ c.pins := pinsEq.symm ▸ List.mem_cons_self
      have equal : z = a := h.2.1 a mem
      exact equal ▸ h
    · intro h
      exact ⟨a, h⟩

/-!
## Disjunctions of normalized clauses

Suppose one branch of a formula requires z = a and a second requires z = b.
The disjunction holds for some z whenever either branch has a witness.
The witnesses need not satisfy both branches. The same reasoning applies
to a finite list of normalized clauses.

**Corollary.** Some point satisfies a member of a finite list of normalized
order clauses if and only if some member passes its checks.

**Proof.** A point and the clause it satisfies give a successful check
for that very clause, by the previous theorem. Conversely choose a
clause whose checks succeed and apply the reverse implication to obtain
a witness for it. If the list is empty, neither side
can provide a clause.
-/

theorem exists_disjunction_iff_checks {A : Type} [Nonempty A]
    (r : A → A → Prop)
    (step : ∀ x y z, r x y → r y z → r x z)
    (linear : ∀ x y, r x y ∨ x = y ∨ r y x)
    (dense : ∀ x y, r x y → ∃ z, r x z ∧ r z y)
    (above : ∀ x, ∃ y, r x y) (below : ∀ x, ∃ y, r y x)
    (clauses : List (OrderClause A)) :
    (∃ z, ∃ c ∈ clauses, c.Holds r z) ↔
    (∃ c ∈ clauses, c.Checks r) := by
  constructor
  · rintro ⟨z, c, hc, holds⟩
    exact ⟨c, hc, (OrderClause.exists_iff_checks r step linear dense above below c).mp
      ⟨z, holds⟩⟩
  · rintro ⟨c, hc, checks⟩
    obtain ⟨z, holds⟩ :=
      (OrderClause.exists_iff_checks r step linear dense above below c).mpr checks
    exact ⟨z, c, hc, holds⟩

/-!
**Exercise.** Two distinct points a and b both occur in the equality list
of one clause. Prove that the clause has no witness in any structure,
regardless of the comparison relation.

**Solution.** A witness would equal a and would also equal b. Reversing
the first equality and composing it with the second gives a = b, a
contradiction. No hypothesis about the comparison relation is used.
-/

theorem OrderClause.noWitnessOfDistinctPins {A : Type} (c : OrderClause A)
    (r : A → A → Prop) (a b : A)
    (ha : a ∈ c.pins) (hb : b ∈ c.pins) (different : a ≠ b) :
    ¬ ∃ z, c.Holds r z := by
  rintro ⟨z, h⟩
  exact different ((h.2.1 a ha).symm.trans (h.2.1 b hb))

/-!
## Types, saturation and counting

A complete one-type records the formulas in one variable, with parameters from a fixed set, true of a possible element in an elementary extension. Two elements have the same type if every such test agrees. A type is realized in a given structure if one of its elements passes exactly the recorded tests. In a saturated structure, types over small parameter sets have realizations already inside it. More precisely, for an infinite cardinal κ, one calls a structure κ-saturated when it realizes every complete one-type over subsets of size less than κ.

In the rationals the infinitely many conditions saying that the new element exceeds each integer are finitely satisfiable. No rational realizes them. By compactness with the elementary diagram there is an elementary extension containing such an element. The set of integer parameters is countable. This example obstructs saturation over countable parameter sets, while saying nothing against saturation over finite sets.

**Counting principle.** Suppose every profile in a family has a witness. If two profiles receive the same witness, then they agree at each test, since a test has one truth value at that witness. Extensionality makes the profiles equal. The lemma below concerns a chosen realization map. Asking whether such a map exists is a separate mathematical problem.
-/

theorem distinctProfiles {M I P : Type} (truth : I → M → Prop)
    (profile : P → I → Prop) (choose : P → M)
    (realizes : ∀ p i, truth i (choose p) ↔ profile p i)
    (separates : ∀ p q, (∀ i, profile p i ↔ profile q i) → p = q) :
    Function.Injective choose := by
  intro p q e
  apply separates
  intro i
  rw [← realizes, ← realizes, e]

/-!
**Exercise.** How many complete one-types are there over a countably infinite subset A in the pure equality theory of infinite sets? How does this compare with the rational order over all rational parameters?

**Hint.** Compare a new point with every named element. In an order, think about a cut.

**Solution.** In pure equality, eliminating a bound variable means either substituting a forced value or avoiding finitely many forbidden values. An infinite domain always permits the second choice. Thus a point is described completely by being one of the named elements or by being different from all of them. The last possibility is consistent by compactness. There are countably many types.

For the rational order, each irrational real defines a different cut of the rationals. Every finite set of its strict comparisons holds at some rational. Compactness of the elementary diagram supplies a realization in an elementary extension. Distinct cuts differ on a rational comparison. This gives at least continuum many types. There are only countably many formulas with rational parameters, so their sets number at most continuum many. This contrast is the starting point of stability theory. A complete theory in a countable language is called omega-stable if over each countable parameter set it has at most countably many complete one-types. The preceding calculations separate the two examples.
-/

end ModelTheoryWorkshop
