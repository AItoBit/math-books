import Lean

/-!
# Model Theory

This preview opens volume F8 with a chapter on relational embeddings.
The graduate curriculum allocates 450 pages to the completed volume.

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

end MathBooks.ModelTheory
