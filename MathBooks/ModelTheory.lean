import Init

set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Model Theory

This draft opens volume F8 with relational embeddings, graph formulas,
elementary extensions, back-and-forth arguments, and first-order
satisfaction for arbitrary one-sorted signatures.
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
The example above uses the identity on the Boolean carrier. It is
injective. Since the source has no edges, there is no source edge
whose image could fail to be an edge. To rule out reflection, test
the ordered pair false, true. The target edge exists, while the
source relation declares the same pair false.
-/

def twoIsolatedVertices : Digraph where
  Carrier := Bool
  edge _ _ := False

def arrow : Digraph where
  Carrier := Bool
  edge x y := x = false ∧ y = true

theorem identity_preserves_edges_without_reflecting :
    (∀ {x y : Bool}, id x = id y → x = y) ∧
    (∀ x y, twoIsolatedVertices.edge x y → arrow.edge (id x) (id y)) ∧
    ¬ (∀ x y, arrow.edge (id x) (id y) → twoIsolatedVertices.edge x y) := by
  refine ⟨fun h => h, fun _ _ h => False.elim h, ?_⟩
  intro reflects
  exact reflects false true ⟨rfl, rfl⟩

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


/-!
# Closed sentences and theories

A sentence has no free variables. Its truth should make sense even when
there are no elements available to fill a variable slot. Our earlier
semantics accepts a total assignment from the natural numbers. That
interface cannot evaluate a sentence directly on an empty carrier,
because it would require a value for index zero before the formula
has introduced any variable.

For the graph language we can enforce the context in the type of each
formula. With n available slots, a variable belongs to Fin n, the
indices from zero through n minus one. An existential quantifier takes
a body with one more slot and returns a formula in the original context.
The extension puts the chosen vertex in slot zero. The old entries
occupy the successor slots. A formula in context zero is a sentence.

For example, a loop can be expressed by quantifying one vertex and
testing the edge from slot zero to itself. Writing an edge atom directly
in context zero would instead require an impossible index in Fin 0.
-/

inductive ScopedGraphFormula : Nat → Type where
  | eq {n} : Fin n → Fin n → ScopedGraphFormula n
  | edge {n} : Fin n → Fin n → ScopedGraphFormula n
  | neg {n} : ScopedGraphFormula n → ScopedGraphFormula n
  | conj {n} : ScopedGraphFormula n → ScopedGraphFormula n → ScopedGraphFormula n
  | ex {n} : ScopedGraphFormula (n + 1) → ScopedGraphFormula n

def ScopedGraphFormula.eval (G : Digraph.{u}) :
    {n : Nat} → ScopedGraphFormula n → (Fin n → G.Carrier) → Prop
  | _, .eq i j, s => s i = s j
  | _, .edge i j, s => G.edge (s i) (s j)
  | _, .neg p, s => ¬ p.eval G s
  | _, .conj p q, s => p.eval G s ∧ q.eval G s
  | _, .ex p, s => ∃ x, p.eval G (Fin.cases x s)

abbrev GraphSentence := ScopedGraphFormula 0

def GraphSentence.holds (G : Digraph.{u}) (p : GraphSentence) : Prop :=
  p.eval G Fin.elim0

/-!
## Two sentences that test the semantics

The sentence saying there is a vertex binds a variable and compares it
with itself. Given a vertex, reflexivity verifies the body. Conversely,
a proof of satisfaction already contains the required vertex. Thus the
sentence is equivalent to nonemptiness.

The loop sentence uses exactly the same binder, but its body checks an
edge instead of equality. The evaluation rule gives a witness exactly
when some vertex has a loop. On an empty graph both existential sentences
are false. Their negations are true.
-/

def vertexSentence : GraphSentence := .ex (.eq 0 0)

def loopSentence : GraphSentence := .ex (.edge 0 0)

theorem vertexSentence_holds_iff (G : Digraph.{u}) :
    vertexSentence.holds G ↔ Nonempty G.Carrier := by
  exact ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, rfl⟩⟩

theorem loopSentence_holds_iff (G : Digraph.{u}) :
    loopSentence.holds G ↔ ∃ x, G.edge x x :=
  Iff.rfl

/-!
## Models and semantic consequence

A graph theory specifies which sentences are required. A model satisfies
each required sentence. Semantic consequence means that every model of
the theory satisfies the proposed conclusion. In Lean we fix a universe
for the carriers of the graphs being tested.

**Exercise.** Show that the theory requiring a loop entails that the graph
is nonempty. Then show that the theory requiring nonemptiness does not
entail a loop.

**Solution.** In a model of the first theory choose a loop witness. That
witness is itself a vertex. For the reverse implication, use the graph
with one isolated vertex. It satisfies the nonemptiness requirement,
but its sole vertex has no loop. One countermodel suffices to refute
semantic consequence.
-/

def GraphModels (G : Digraph.{u}) (T : GraphSentence → Prop) : Prop :=
  ∀ p, T p → p.holds G

def GraphEntails (T : GraphSentence → Prop) (p : GraphSentence) : Prop :=
  ∀ G : Digraph.{u}, GraphModels G T → p.holds G

theorem loop_entails_vertex :
    GraphEntails.{u} (fun p => p = loopSentence) vertexSentence := by
  intro G model
  obtain ⟨x, _⟩ := (loopSentence_holds_iff G).mp (model loopSentence rfl)
  exact (vertexSentence_holds_iff G).mpr ⟨x⟩

theorem vertex_does_not_entail_loop :
    ¬ GraphEntails.{0} (fun p => p = vertexSentence) loopSentence := by
  intro consequence
  have model : GraphModels isolated (fun p => p = vertexSentence) := by
    intro p hp
    subst p
    exact (vertexSentence_holds_iff isolated).mpr ⟨()⟩
  obtain ⟨x, hx⟩ := (loopSentence_holds_iff isolated).mp (consequence isolated model)
  exact hx

/-!
## Adding assumptions and discharging them

Suppose every model of a theory T satisfies p. Adding requirements to T
cannot produce a countermodel to p. A model of the enlarged theory
already satisfies T and therefore satisfies p. This is monotonicity of
semantic consequence. It concerns the set of required sentences, so adding
requirements narrows the class of models while expanding the set of
consequences.

An intermediate theory can also serve as a bridge. Suppose each sentence
required by S follows from T, and q follows from S. A model of T then
satisfies every requirement of S, so it satisfies q. This is semantic cut.
No finiteness assumption on either theory is needed.
-/

theorem graphEntails_mono {T S : GraphSentence → Prop} {p : GraphSentence}
    (includes : ∀ r, T r → S r) (hp : GraphEntails.{u} T p) :
    GraphEntails.{u} S p := by
  intro G model
  exact hp G (fun r hr => model r (includes r hr))

theorem graphEntails_cut {T S : GraphSentence → Prop} {q : GraphSentence}
    (bridge : ∀ p, S p → GraphEntails.{u} T p)
    (hq : GraphEntails.{u} S q) : GraphEntails.{u} T q := by
  intro G model
  exact hq G (fun p hp => bridge p hp G model)

/-!
### The semantic deduction theorem

Write the material conditional as the negation of the conjunction of
p with the negation of q. If the conditional holds and p holds, assuming
that q fails gives the forbidden conjunction. Classical double-negation
elimination then yields q. Conversely, if p implies q, that conjunction
would assert both q and its negation.

Now fix a theory T. To derive the conditional from T, take a model of T
and suppose that p holds in it. This model meets the extra requirement p,
so any consequence q of the enlarged theory holds there. In the other
direction, a model of the enlarged theory already satisfies T and p.
Apply the conditional in that model to obtain q.
-/

def graphConditional (p q : GraphSentence) : GraphSentence :=
  .neg (.conj p (.neg q))

theorem graphConditional_holds_iff (G : Digraph.{u}) (p q : GraphSentence) :
    (graphConditional p q).holds G ↔ (p.holds G → q.holds G) := by
  change (¬ (p.holds G ∧ ¬ q.holds G)) ↔ (p.holds G → q.holds G)
  exact ⟨fun h hp => Classical.byContradiction (fun hq => h ⟨hp, hq⟩),
    fun h hbad => hbad.2 (h hbad.1)⟩

theorem graphEntails_deduction (T : GraphSentence → Prop) (p q : GraphSentence) :
    GraphEntails.{u} (fun r => T r ∨ r = p) q ↔
      GraphEntails.{u} T (graphConditional p q) := by
  constructor
  · intro consequence G model
    apply (graphConditional_holds_iff G p q).mpr
    intro hp
    apply consequence G
    intro r hr
    rcases hr with hr | rfl
    · exact model r hr
    · exact hp
  · intro consequence G model
    have conditional := consequence G (fun r hr => model r (Or.inl hr))
    exact (graphConditional_holds_iff G p q).mp conditional (model p (Or.inr rfl))

/-!
**Exercise.** Show that the conditional “if there is a loop, there is a
vertex” holds in every graph, including the empty graph.

**Solution.** The earlier consequence from the loop assumption supplies
the premise of the deduction theorem with the empty theory. Thus the
conditional holds in every model of the empty theory. Every graph is such
a model, since the empty theory has no required sentences.
-/

theorem loop_conditional_valid (G : Digraph.{u}) :
    (graphConditional loopSentence vertexSentence).holds G := by
  have consequence : GraphEntails.{u} (fun r => False ∨ r = loopSentence)
      vertexSentence := by
    apply graphEntails_mono _ loop_entails_vertex
    intro r hr
    exact Or.inr hr
  exact ((graphEntails_deduction (fun _ => False) loopSentence vertexSentence).mp
    consequence) G (fun _ h => h.elim)


/-!
## Finding countermodels by adding a negation

A theory is satisfiable if some graph models it. In this section all
graphs are taken from a fixed carrier universe. An unsatisfiable theory
entails every sentence, since there is no model in which any conclusion
could fail. Thus an entailment may hold for two different reasons:
its models force the conclusion, or there are no models at all.

To test whether T entails p, add the negation of p to T. Any model of
the enlarged theory is exactly a countermodel to the original
entailment. Indeed, the enlarged theory requires each sentence of T
and also the negation of p. Conversely, a model of T in which p is
false satisfies that extra requirement.

**Proof of the entailment criterion.** If T entails p, a model of the
enlargement would satisfy both p and its negation. If the enlargement
is unsatisfiable, take any model of T. Assuming p false in that model
would produce a model of the enlargement. Classical reasoning then
gives p. The proof therefore separates the construction of a
countermodel from the classical step that rules out failure.
-/

def GraphSatisfiable (T : GraphSentence → Prop) : Prop :=
  ∃ G : Digraph.{u}, GraphModels G T

theorem graphEntails_iff_unsatisfiable_negation (T : GraphSentence → Prop)
    (p : GraphSentence) :
    GraphEntails.{u} T p ↔
      ¬ GraphSatisfiable.{u} (fun r => T r ∨ r = .neg p) := by
  constructor
  · intro entails ⟨G, enlarged⟩
    have hp := entails G (fun r hr => enlarged r (Or.inl hr))
    have hn : ¬ p.holds G := enlarged (.neg p) (Or.inr rfl)
    exact hn hp
  · intro impossible G model
    apply Classical.byContradiction
    intro hn
    apply impossible
    refine ⟨G, ?_⟩
    intro r hr
    rcases hr with hr | rfl
    · exact model r hr
    · exact hn

/-!
**Exercise.** In the universe of ordinary small types, show that
requiring a vertex and forbidding loops gives a satisfiable theory.
Explain why the same example cannot satisfy a requirement that every
vertex carry a loop.

**Solution.** Use the graph with a single isolated vertex. Its carrier
contains the unique element of the unit type, so the vertex sentence
holds. By definition its edge relation is always false, so a loop
witness is impossible. A requirement that every vertex carry a loop
would in particular require a loop at that unique vertex.
-/

theorem vertex_and_no_loop_satisfiable :
    GraphSatisfiable.{0} (fun r => r = vertexSentence ∨ r = .neg loopSentence) := by
  refine ⟨isolated, ?_⟩
  intro r hr
  rcases hr with rfl | rfl
  · exact (vertexSentence_holds_iff isolated).mpr ⟨()⟩
  · intro h
    obtain ⟨x, hx⟩ := (loopSentence_holds_iff isolated).mp h
    exact hx

theorem isolated_refutes_every_vertex_has_loop :
    ¬ GraphSentence.holds isolated (.neg (.ex (.neg (.edge 0 0)))) := by
  intro everyVertex
  exact everyVertex ⟨(), fun edge => edge⟩

/-!
## Transporting theories along graph isomorphisms

Two graphs can be described with different vertex names and still have
the same structure. An embedding that is surjective changes only those
names. For example, reverse the names of the two vertices in the graph
with a single directed edge, and relabel the edges accordingly. Then the
renaming is an isomorphism. Merely reversing the edge while keeping the
vertex map fixed would not satisfy the edge condition for an embedding.

We now prove that this kind of renaming preserves the truth of scoped
formulas. The result includes closed sentences on the empty graph. In
context zero the two environments agree because there is no variable
index at which they could differ. No default vertex is needed.

**Assignment lemma.** Transporting an environment extended by a
witness gives the environment obtained by transporting the old
entries and then extending with the transported witness. At index zero
both sides give the image of the witness. At a successor index they
give the image of the same old entry.

**Invariance theorem.** Induct on the formula, with the environment
left arbitrary. Equality uses injectivity and the fact that functions
send equal arguments to equal results. The edge case uses the two
directions of the embedding's edge condition. Negation and conjunction
follow by applying the equivalences for their immediate subformulas.
For an existential formula, map a source witness forward. In the reverse
direction use surjectivity to choose a preimage of the target witness.
In both directions the assignment lemma permits the induction hypothesis
to be applied to the body.
-/

private theorem map_scoped_extend {A : Type u} {B : Type v} {n : Nat}
    (f : A → B) (s : Fin n → A) (x : A) :
    (fun i => f (Fin.cases x s i)) = Fin.cases (f x) (fun i => f (s i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

theorem ScopedGraphFormula.eval_iff_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (onto : ∀ y, ∃ x, f.map x = y)
    {n : Nat} (p : ScopedGraphFormula n) (s : Fin n → G.Carrier) :
    p.eval H (fun i => f.map (s i)) ↔ p.eval G s := by
  induction p with
  | eq i j => exact ⟨fun h => f.injective h, fun h => congrArg f.map h⟩
  | edge i j => exact f.edge_iff (s i) (s j)
  | neg p ih =>
    change (¬ p.eval H (fun i => f.map (s i))) ↔ ¬ p.eval G s
    exact ⟨fun h hp => h ((ih s).mpr hp), fun h hp => h ((ih s).mp hp)⟩
  | conj p q ihp ihq => exact and_congr (ihp s) (ihq s)
  | ex p ih =>
    change (∃ y, p.eval H (Fin.cases y (fun i => f.map (s i)))) ↔
      ∃ x, p.eval G (Fin.cases x s)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := onto y
      rw [← map_scoped_extend f.map s x] at hy
      exact ⟨x, (ih (Fin.cases x s)).mp hy⟩
    · rintro ⟨x, hx⟩
      refine ⟨f.map x, ?_⟩
      rw [← map_scoped_extend f.map s x]
      exact (ih (Fin.cases x s)).mpr hx

/-!
**Corollary.** Isomorphic graphs satisfy the same graph sentences, and
therefore model exactly the same theories. To prove the first claim,
apply invariance with the unique environment on zero slots. To prove
the second, take an arbitrary required sentence and use the first claim.
The argument has no restriction on the number of required sentences.
-/

theorem graphSentence_holds_iff_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (onto : ∀ y, ∃ x, f.map x = y) (p : GraphSentence) :
    p.holds H ↔ p.holds G := by
  have eqEnv : (fun i : Fin 0 => f.map (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → H.Carrier) := by
    funext i
    exact Fin.elim0 i
  have invariant := p.eval_iff_of_surjective f onto Fin.elim0
  rw [eqEnv] at invariant
  exact invariant

theorem graphModels_iff_of_surjective {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (onto : ∀ y, ∃ x, f.map x = y) (T : GraphSentence → Prop) :
    GraphModels H T ↔ GraphModels G T := by
  constructor
  · intro model p hp
    exact (graphSentence_holds_iff_of_surjective f onto p).mp (model p hp)
  · intro model p hp
    exact (graphSentence_holds_iff_of_surjective f onto p).mpr (model p hp)

/-!
**Exercise.** Let an embedding be surjective. If its source satisfies
T and its target fails p, prove that the source itself refutes the
claim that T entails p. The target may live in a different carrier
universe from the source.

**Solution.** Transport failure of p from the target to the source:
if p held in the source, isomorphism invariance would make it true in
the target. Now the source models T and fails p, so use it as a
countermodel in its own universe. There is no need to move a graph
between universes.
-/

theorem graphEntails_refuted_at_isomorphic_copy {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) (onto : ∀ y, ∃ x, f.map x = y)
    {T : GraphSentence → Prop} {p : GraphSentence}
    (model : GraphModels G T) (fails : ¬ p.holds H) :
    ¬ GraphEntails.{u} T p := by
  intro consequence
  exact fails ((graphSentence_holds_iff_of_surjective f onto p).mpr (consequence G model))


/-!
# Which sentences survive an embedding?

An induced subgraph can lose an edge when one endpoint is removed.
It cannot acquire an edge between the vertices it keeps. This difference
predicts how two sentences behave. Having an edge persists when we
enlarge a graph by an embedding. Having no edges persists when we pass
to an induced subgraph. Both claims depend on which vertices can be
chosen as witnesses, and both extend to formulas with parameters.

A formula is quantifier-free if it is built from equality and edge
atoms using negation and conjunction. We record this syntactic
condition as a predicate on the scoped formulas from the previous
chapter. There is a rule for each permitted constructor. In particular,
there is no rule for an existential binder.
-/

inductive ScopedGraphFormula.QuantifierFree : {n : Nat} → ScopedGraphFormula n → Prop
  | eq {n} (i j : Fin n) : QuantifierFree (.eq i j)
  | edge {n} (i j : Fin n) : QuantifierFree (.edge i j)
  | neg {n} {p : ScopedGraphFormula n} :
      QuantifierFree p → QuantifierFree (.neg p)
  | conj {n} {p q : ScopedGraphFormula n} :
      QuantifierFree p → QuantifierFree q → QuantifierFree (.conj p q)

/-!
**Lemma.** A quantifier-free formula has the same truth value at an
assignment and at its image under a graph embedding.

**Proof.** Induct on the construction of the quantifier-free formula.
For equality, injectivity reflects equality and congruence preserves it.
For an edge atom, use the defining condition on the embedding. The two
Boolean operations preserve equivalences: negate the equivalence for
the operand, or combine the equivalences for the two conjuncts.
-/

theorem ScopedGraphFormula.QuantifierFree.eval_iff_embedding
    {G : Digraph.{u}} {H : Digraph.{v}} (f : Embedding G H)
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.QuantifierFree)
    (s : Fin n → G.Carrier) :
    p.eval H (fun i => f.map (s i)) ↔ p.eval G s := by
  induction hp with
  | eq i j => exact ⟨fun h => f.injective h, fun h => congrArg f.map h⟩
  | edge i j => exact f.edge_iff (s i) (s j)
  | neg hp ih => exact not_congr ih
  | conj hp hq ihp ihq => exact and_congr ihp ihq

/-!
## Existential truth moves to the larger graph

A formula in the existential fragment consists of a possibly empty
prefix of existential quantifiers followed by a quantifier-free
formula. Negation is allowed in the final formula. It does not wrap
an existential binder inside that formula.

**Theorem.** An embedding carries truth of an existential formula
at a source assignment to truth at its image.

**Proof.** Induct on the prefix. With no binders, apply the
quantifier-free lemma. If the first binder has witness x, choose its
image as the target witness. The assignment identity from the
preceding chapter identifies the two ways to transport the longer
assignment. The induction hypothesis then supplies truth of the body.
-/

inductive ScopedGraphFormula.Existential : {n : Nat} → ScopedGraphFormula n → Prop
  | matrix {n} {p : ScopedGraphFormula n} : p.QuantifierFree → Existential p
  | bind {n} {p : ScopedGraphFormula (n + 1)} : Existential p → Existential (.ex p)

theorem ScopedGraphFormula.Existential.eval_of_embedding
    {G : Digraph.{u}} {H : Digraph.{v}} (f : Embedding G H)
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.Existential)
    (s : Fin n → G.Carrier) :
    p.eval G s → p.eval H (fun i => f.map (s i)) := by
  induction hp with
  | matrix h => exact (h.eval_iff_embedding f s).mpr
  | bind h ih =>
    rintro ⟨x, hx⟩
    refine ⟨f.map x, ?_⟩
    rw [← map_scoped_extend f.map s x]
    exact ih (Fin.cases x s) hx

/-!
## Universal truth moves to the smaller graph

A universal binder is expressed as the negation of an existential
counterexample. If its body is true at every vertex, a counterexample
is impossible. Conversely, if there is no counterexample, classical
reasoning shows that the body holds at each vertex. This also handles
an empty carrier, where there is no possible counterexample.

A universal formula consists of a possibly empty prefix of universal
binders followed by a quantifier-free formula. For an embedding,
universal truth in the target gives universal truth in the source.
To see the inductive step, pick an arbitrary source vertex and apply
the target's universal assertion at its image. Reflect the resulting
body by induction, using the assignment identity once more.
-/

def ScopedGraphFormula.all {n : Nat} (p : ScopedGraphFormula (n + 1)) :
    ScopedGraphFormula n :=
  .neg (.ex (.neg p))

theorem ScopedGraphFormula.eval_all_iff {G : Digraph.{u}} {n : Nat}
    (p : ScopedGraphFormula (n + 1)) (s : Fin n → G.Carrier) :
    p.all.eval G s ↔ ∀ x, p.eval G (Fin.cases x s) := by
  constructor
  · intro h x
    exact Classical.byContradiction (fun hx => h ⟨x, hx⟩)
  · intro h counterexample
    obtain ⟨x, hx⟩ := counterexample
    exact hx (h x)

inductive ScopedGraphFormula.Universal : {n : Nat} → ScopedGraphFormula n → Prop
  | matrix {n} {p : ScopedGraphFormula n} : p.QuantifierFree → Universal p
  | bind {n} {p : ScopedGraphFormula (n + 1)} : Universal p → Universal p.all

theorem ScopedGraphFormula.Universal.eval_of_embedding
    {G : Digraph.{u}} {H : Digraph.{v}} (f : Embedding G H)
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.Universal)
    (s : Fin n → G.Carrier) :
    p.eval H (fun i => f.map (s i)) → p.eval G s := by
  induction hp with
  | matrix h => exact (h.eval_iff_embedding f s).mp
  | bind h ih =>
    intro target
    apply (ScopedGraphFormula.eval_all_iff _ s).mpr
    intro x
    have hx := (ScopedGraphFormula.eval_all_iff _ _).mp target (f.map x)
    rw [← map_scoped_extend f.map s x] at hx
    exact ih (Fin.cases x s) hx

/-!
**Corollary.** If every requirement of a graph theory is universal,
an induced subgraph of a model also models the theory. In context
zero there are no values to transport. The source empty assignment
maps to the target empty assignment, by equality of functions on
Fin 0. Apply universal reflection to each required sentence.
-/

theorem graphModels_of_embedding_of_universal
    {G : Digraph.{u}} {H : Digraph.{v}} (f : Embedding G H)
    {T : GraphSentence → Prop} (universal : ∀ p, T p → p.Universal)
    (model : GraphModels H T) : GraphModels G T := by
  intro p hp
  have eqEnv : (fun i : Fin 0 => f.map (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → H.Carrier) := by
    funext i
    exact Fin.elim0 i
  apply (universal p hp).eval_of_embedding f Fin.elim0
  rw [eqEnv]
  exact model p hp

/-!
## Exercises and solutions

**Exercise 1.** Which slot represents the first witness in the
sentence “there exist x and y with an edge from x to y”? Identify its
fragment and show that this truth need not reflect along embeddings.

**Solution.** In the edge atom, x is in slot one and y is in slot zero.
The two existential binders and the edge atom exhibit membership in
the existential fragment. In the two-vertex arrow, false and true
witness the sentence. The graph on a single isolated vertex embeds at
false, but contains no edge. The condition on an embedding constrains
only pairs of vertices in its image.

**Exercise 2.** Show that the opposite direction also fails for
universal formulas. Use the same embedding.

**Solution.** Require every ordered pair to lack an edge, using two
universal binders and a negated edge atom. This is universal. The
isolated graph satisfies it, while the ordered pair false, true
violates it in the arrow. Losing universal truth when adding vertices
is consistent with reflecting that truth from a larger graph.
-/

def someEdgeSentence : GraphSentence := .ex (.ex (.edge 1 0))

def noEdgesSentence : GraphSentence :=
  (ScopedGraphFormula.all (ScopedGraphFormula.all (.neg (.edge 1 0))))

theorem someEdge_exists_only_in_arrow :
    someEdgeSentence.Existential ∧ someEdgeSentence.holds arrow ∧
      ¬ someEdgeSentence.holds isolated := by
  refine ⟨.bind (.bind (.matrix (.edge 1 0))), ⟨false, true, rfl, rfl⟩, ?_⟩
  rintro ⟨x, y, h⟩
  exact h

theorem noEdges_holds_only_in_isolated :
    noEdgesSentence.Universal ∧ noEdgesSentence.holds isolated ∧
      ¬ noEdgesSentence.holds arrow := by
  refine ⟨.bind (.bind (.matrix (.neg (.edge 1 0)))), ?_, ?_⟩
  · apply (ScopedGraphFormula.eval_all_iff _ _).mpr
    intro x
    apply (ScopedGraphFormula.eval_all_iff _ _).mpr
    intro y h
    exact h
  · intro h
    have h₁ := (ScopedGraphFormula.eval_all_iff _ _).mp h false
    have h₂ := (ScopedGraphFormula.eval_all_iff _ _).mp h₁ true
    exact h₂ ⟨rfl, rfl⟩


/-!
## Negating a quantifier prefix

“The graph has no edges” and “the graph has an edge” describe the
same test with opposite outcomes. The first property has a universal
prefix and the second has an existential prefix. The difference comes
from how a negation crosses a binder: to refute that every vertex works,
find a vertex that fails; to refute that some vertex works, show that
every vertex fails. In both cases leave the order of the bound variables
unchanged. Only the kind of each binder and the sign of the final
quantifier-free matrix change.

**Theorem.** Given an existential formula in context n, there is a
universal formula in the same context whose truth is equivalent to
failure of the given formula. One formula works uniformly for all
graphs in the chosen carrier universe and all assignments.

**Proof.** Induct on the existential prefix. At the matrix, ordinary
negation remains quantifier-free and gives exactly the desired truth
condition. At a binder, take the universal formula supplied by induction
for the body and bind its new variable universally. If the original
existential is false, no assignment extended by one vertex can satisfy
its body. Each extension therefore satisfies the new body. Conversely,
if the new body holds for every vertex, any witness for the original
existential contradicts the equivalence at that witness. The graph and
assignment enter only after the new formula has been chosen.
-/

theorem ScopedGraphFormula.Existential.negation_universal
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.Existential) :
    ∃ q : ScopedGraphFormula n, q.Universal ∧
      ∀ (G : Digraph.{u}) (s : Fin n → G.Carrier), q.eval G s ↔ ¬ p.eval G s := by
  induction hp with
  | matrix h =>
    exact ⟨_, .matrix (.neg h), fun _ _ => Iff.rfl⟩
  | bind h ih =>
    obtain ⟨q, hq, equiv⟩ := ih
    refine ⟨q.all, .bind hq, fun G s => ?_⟩
    rw [ScopedGraphFormula.eval_all_iff]
    constructor
    · intro hforall hex
      obtain ⟨x, hx⟩ := hex
      exact (equiv G (Fin.cases x s)).mp (hforall x) hx
    · intro hnot x
      exact (equiv G (Fin.cases x s)).mpr (fun hx => hnot ⟨x, hx⟩)

/-!
**Theorem.** Given a universal formula in context n, there is an
existential formula in that context whose truth is equivalent to
failure of the given formula, uniformly in the graph and assignment.

**Proof.** At the matrix again take its negation. At a universal
binder, the induction hypothesis identifies failure of the body at a
particular vertex with truth of the new body there. A witness for the
new existential formula is therefore a counterexample to the original
universal. For the reverse implication, suppose there is no such witness.
Then for every vertex the original body cannot fail, since a failure
would give a witness via the induction hypothesis. Classical
double-negation elimination yields truth of the original body at each
vertex, contradicting failure of the universal formula.
-/

theorem ScopedGraphFormula.Universal.negation_existential
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.Universal) :
    ∃ q : ScopedGraphFormula n, q.Existential ∧
      ∀ (G : Digraph.{u}) (s : Fin n → G.Carrier), q.eval G s ↔ ¬ p.eval G s := by
  induction hp with
  | matrix h =>
    exact ⟨_, .matrix (.neg h), fun _ _ => Iff.rfl⟩
  | @bind n p hp ih =>
    obtain ⟨q, hq, equiv⟩ := ih
    refine ⟨.ex q, .bind hq, fun G s => ?_⟩
    change (∃ x, q.eval G (Fin.cases x s)) ↔ ¬ p.all.eval G s
    rw [ScopedGraphFormula.eval_all_iff]
    constructor
    · rintro ⟨x, hx⟩ hforall
      exact (equiv G (Fin.cases x s)).mp hx (hforall x)
    · intro hnot
      apply Classical.byContradiction
      intro noWitness
      apply hnot
      intro x
      exact Classical.byContradiction (fun hn =>
        noWitness ⟨x, (equiv G (Fin.cases x s)).mpr hn⟩)

/-!
**Exercise.** Prove that having an edge and having no edges are
complementary in every graph, including the empty graph.

**Solution.** A witness pair for the edge contradicts the assertion
that every pair fails the edge test. Conversely, if there is no witness
pair, pick any two vertices. An edge between them would give a witness
pair, so the edge test must fail. The second argument also establishes
the assertion when there is no pair to choose, because the nested
universal is then vacuously true.
-/

theorem noEdges_holds_iff_not_someEdge (G : Digraph.{u}) :
    noEdgesSentence.holds G ↔ ¬ someEdgeSentence.holds G := by
  constructor
  · intro h
    rintro ⟨x, y, hedge⟩
    have hx := (ScopedGraphFormula.eval_all_iff _ _).mp h x
    exact (ScopedGraphFormula.eval_all_iff _ _).mp hx y hedge
  · intro h
    apply (ScopedGraphFormula.eval_all_iff _ _).mpr
    intro x
    apply (ScopedGraphFormula.eval_all_iff _ _).mpr
    intro y hedge
    exact h ⟨x, y, hedge⟩


/-!
## When quantifiers alternate

Consider the sentence “every vertex has a successor.” Choose a vertex
universally and then choose a successor existentially. The body is the
edge from index one to index zero. The witness for the second binder
may depend on the value chosen by the first binder. The semantic
characterization below makes that dependence explicit. Apply the
universal evaluation lemma to the outer binder. The inner binder
then gives an existential witness, and evaluating the two slots gives
exactly the claimed edge.
-/

def everyVertexHasSuccessor : GraphSentence :=
  (ScopedGraphFormula.ex (.edge 1 0)).all

theorem everyVertexHasSuccessor_holds_iff (G : Digraph.{u}) :
    everyVertexHasSuccessor.holds G ↔ ∀ x : G.Carrier, ∃ y, G.edge x y := by
  exact ScopedGraphFormula.eval_all_iff _ _

/-!
### Truth can fail when the graph grows

Start with a single vertex carrying a loop. It is its own successor.
Embed this graph at false into the Boolean graph with exactly one
edge, a loop at false. The embedding is injective because the source
has one vertex, and its edge test compares that loop with itself.
The other vertex, true, is isolated. If it had a successor, the
definition of the target edge would force true to be false.
Thus the sentence holds before the embedding and fails afterwards.
-/

def oneLoop : Digraph where
  Carrier := Unit
  edge _ _ := True

def loopWithIsolatedVertex : Digraph where
  Carrier := Bool
  edge x y := x = false ∧ y = false

def oneLoopIntoLarger : Embedding oneLoop loopWithIsolatedVertex where
  map _ := false
  injective {x y} _ := by cases x; cases y; rfl
  edge_iff _ _ := ⟨fun _ => True.intro, fun _ => ⟨rfl, rfl⟩⟩

theorem successor_truth_can_fail_in_extension :
    everyVertexHasSuccessor.holds oneLoop ∧
      ¬ everyVertexHasSuccessor.holds loopWithIsolatedVertex := by
  constructor
  · exact (everyVertexHasSuccessor_holds_iff oneLoop).mpr
      (fun _ => ⟨(), True.intro⟩)
  · intro h
    obtain ⟨y, hy⟩ := (everyVertexHasSuccessor_holds_iff _).mp h true
    have impossible : true = false := hy.1
    cases impossible

/-!
### Exercise: truth can fail when the graph shrinks

**Exercise.** Embed the single isolated vertex into a graph that
satisfies the successor sentence. Verify the embedding condition
and evaluate the sentence in both graphs.

**Solution.** Use the two-vertex directed cycle, with an edge
precisely when its endpoints differ. Send the isolated vertex to
false. The map is injective and neither graph has a loop at the
retained vertex. In the cycle each vertex has the other vertex as
a successor. In the source there are no edges, so the unique
vertex fails the successor requirement. The two examples together
show why the one-direction results for existential and universal
prefixes do not extend to arbitrary alternating prefixes.
-/

def directedTwoCycle : Digraph where
  Carrier := Bool
  edge x y := x ≠ y

def isolatedIntoTwoCycle : Embedding isolated directedTwoCycle where
  map _ := false
  injective {x y} _ := by cases x; cases y; rfl
  edge_iff _ _ := ⟨fun noRefl => noRefl rfl, False.elim⟩

theorem successor_truth_can_fail_in_subgraph :
    everyVertexHasSuccessor.holds directedTwoCycle ∧
      ¬ everyVertexHasSuccessor.holds isolated := by
  constructor
  · apply (everyVertexHasSuccessor_holds_iff directedTwoCycle).mpr
    intro x
    cases x
    · exact ⟨true, fun h => by cases h⟩
    · exact ⟨false, fun h => by cases h⟩
  · intro h
    exact source_has_no_successor ((everyVertexHasSuccessor_holds_iff _).mp h ())


/-!
# What survives a graph homomorphism?

An embedding compares the edge relations in both directions and
keeps distinct vertices distinct. Sometimes an application asks
for less. To show that there is a directed walk of length two,
we only need each of its two edges to remain an edge. The map
may identify vertices, and the image graph may have edges absent
from the original graph.

A graph homomorphism is a function on vertices taking every edge
to an edge. Every embedding is a homomorphism: use the
source-to-target direction of the edge equivalence. For example,
the arrow graph maps to a single vertex with a loop. The two ends
of its edge become the endpoints of that loop.

## Positive existential formulas

In our graph language, take the fragment built from equality and
edge atoms using conjunction and existential quantification. We
call these formulas positive existential here. The fragment
contains no disjunction because we are working with conjunctive
queries. A walk of length two is an example; a requirement that
the three vertices be distinct would need negated equality.

**Theorem.** Let a graph homomorphism carry an assignment to a
target graph. Any formula in this fragment that holds at the
source assignment also holds at the transported assignment.

**Proof.** Induct on the fragment derivation. Equality is carried
forward by applying the map to both sides. The edge case is
exactly the homomorphism property. For a conjunction use
induction on both clauses. At an existential binder take the image
of a source witness. Extending the assignment and then applying
the map agrees with applying the map first and extending it by
the image witness, by the assignment lemma in the chapter on
closed sentences. Induction now gives truth of the body.
-/

structure DigraphHom (G : Digraph.{u}) (H : Digraph.{v}) where
  map : G.Carrier → H.Carrier
  map_edge : ∀ {x y}, G.edge x y → H.edge (map x) (map y)

def Embedding.toDigraphHom {G : Digraph.{u}} {H : Digraph.{v}}
    (f : Embedding G H) : DigraphHom G H where
  map := f.map
  map_edge h := (f.edge_iff _ _).mpr h

inductive ScopedGraphFormula.PositiveExistential :
    {n : Nat} → ScopedGraphFormula n → Prop
  | eq {n} (i j : Fin n) : PositiveExistential (.eq i j)
  | edge {n} (i j : Fin n) : PositiveExistential (.edge i j)
  | conj {n} {p q : ScopedGraphFormula n} :
      PositiveExistential p → PositiveExistential q → PositiveExistential (.conj p q)
  | ex {n} {p : ScopedGraphFormula (n + 1)} :
      PositiveExistential p → PositiveExistential (.ex p)

theorem ScopedGraphFormula.PositiveExistential.eval_of_hom
    {G : Digraph.{u}} {H : Digraph.{v}} (f : DigraphHom G H)
    {n : Nat} {p : ScopedGraphFormula n} (hp : p.PositiveExistential)
    (s : Fin n → G.Carrier) :
    p.eval G s → p.eval H (fun i => f.map (s i)) := by
  induction hp with
  | eq i j => exact congrArg f.map
  | edge i j => exact f.map_edge
  | conj hp hq ihp ihq =>
    rintro ⟨h1, h2⟩
    exact ⟨ihp s h1, ihq s h2⟩
  | ex hp ih =>
    rintro ⟨x, hx⟩
    refine ⟨f.map x, ?_⟩
    rw [← map_scoped_extend f.map s x]
    exact ih (Fin.cases x s) hx

/-!
**Corollary.** Truth of a positive existential sentence is
preserved by a homomorphism. Apply the theorem in context zero.
The image of the empty assignment is the empty assignment:
if the two functions differed, there would have to be a slot
where they differ, but there are no slots.
-/

theorem GraphSentence.holds_of_hom_of_positiveExistential
    {G : Digraph.{u}} {H : Digraph.{v}} (f : DigraphHom G H)
    {p : GraphSentence} (hp : p.PositiveExistential) (h : p.holds G) :
    p.holds H := by
  have eqEnv : (fun i : Fin 0 => f.map (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → H.Carrier) := by
    funext i
    exact Fin.elim0 i
  have target := hp.eval_of_hom f Fin.elim0 h
  rw [eqEnv] at target
  exact target

/-!
## Exercises and solutions

**Exercise 1.** Express the existence of a directed walk of
length two as a closed formula in the fragment and show that
the property is preserved by every graph homomorphism.

**Solution.** Bind the start, middle and end vertices in that
order. At the matrix they occupy slots two, one and zero,
respectively. Conjoin the edge from two to one and the edge
from one to zero. This matrix belongs to the fragment by the two
edge rules and the conjunction rule. Apply the existential rule
three times and use the closed-sentence corollary.
-/

def twoEdgeWalk : GraphSentence :=
  .ex (.ex (.ex (.conj (.edge 2 1) (.edge 1 0))))

theorem twoEdgeWalk_holds_of_hom {G : Digraph.{u}} {H : Digraph.{v}}
    (f : DigraphHom G H) (h : twoEdgeWalk.holds G) : twoEdgeWalk.holds H :=
  GraphSentence.holds_of_hom_of_positiveExistential f
    (.ex (.ex (.ex (.conj (.edge 2 1) (.edge 1 0))))) h

/-!
**Exercise 2.** Find a homomorphism along which truth of a
positive existential sentence fails to reflect.

**Solution.** Map both vertices of the arrow graph to the
single vertex of the loop graph. The target loop witnesses
the sentence saying that a loop exists. In the arrow graph
an edge must start at false and end at true. If an edge were
a loop, its source and target would be equal, forcing false
to equal true. The witness therefore has no counterpart in the
source, even though the homomorphism reaches every target vertex.
-/

def arrowCollapse : DigraphHom arrow oneLoop where
  map _ := ()
  map_edge _ := True.intro

theorem loop_truth_need_not_reflect_along_hom :
    loopSentence.PositiveExistential ∧ loopSentence.holds oneLoop ∧
      ¬ loopSentence.holds arrow := by
  refine ⟨.ex (.edge 0 0), ⟨(), True.intro⟩, ?_⟩
  rintro ⟨x, hx⟩
  have impossible : false = true := hx.1.symm.trans hx.2
  cases impossible

end MathBooks.ModelTheory
