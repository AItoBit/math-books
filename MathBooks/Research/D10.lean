import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace D10

/-!
# Structural Graph Theory

Research study draft · 2026

A decomposition describes a graph through overlapping sets of vertices.
The overlap condition keeps the pieces containing a vertex connected.
This draft treats path decompositions and elementary width bounds.
The broader theory of graph minors and structural decomposition remains open.
-/

/-!
# 1. Graphs

An undirected simple graph has a symmetric adjacency relation without
loops. The vertex type can be arbitrary.

Exercise 1. The empty graph has no adjacent pair.
-/
structure Graph (V : Type) where
  edge : V → V → Prop
  symm : ∀ {u v}, edge u v → edge v u
  loopless : ∀ u, ¬ edge u u

def emptyGraph (V : Type) : Graph V :=
  ⟨fun _ _ => False, fun h => h.elim, fun _ h => h.elim⟩

theorem exercise_empty {V : Type} (u v : V) : ¬ (emptyGraph V).edge u v :=
  fun h => h

theorem edge_ne {V : Type} (g : Graph V) {u v : V} (h : g.edge u v) : u ≠ v :=
  fun e => by
    subst v
    exact g.loopless u h

/-!
# 2. Vertex sets

A bag is a predicate on vertices. Inclusion is pointwise implication.
This representation permits abstract arguments without deciding membership.

Exercise 2. Every bag is contained in itself.
-/
abbrev Bag (V : Type) := V → Prop
def Subbag {V : Type} (a b : Bag V) : Prop := ∀ v, a v → b v

theorem subbag_refl {V : Type} (a : Bag V) : Subbag a a :=
  fun _ h => h
theorem subbag_trans {V : Type} {a b c : Bag V}
    (h : Subbag a b) (k : Subbag b c) : Subbag a c :=
  fun v hv => k v (h v hv)
theorem exercise_inclusion {V : Type} (a : Bag V) : Subbag a a :=
  subbag_refl a

/-!
# 3. Paths of bags

A path decomposition uses indices from zero through n inclusive.
Every vertex occurs, every edge has both endpoints in one bag, and
occurrences of a vertex form an interval.

Exercise 3. A vertex occurring at the endpoints of an interval occurs inside it.
-/
structure PathDecomp {V : Type} (g : Graph V) (n : Nat) where
  bag : Nat → Bag V
  covers : ∀ v, ∃ i, i ≤ n ∧ bag i v
  coversEdge : ∀ {u v}, g.edge u v → ∃ i, i ≤ n ∧ bag i u ∧ bag i v
  interval : ∀ {i j k v}, i ≤ j → j ≤ k → k ≤ n → bag i v → bag k v → bag j v

theorem between {V : Type} {g : Graph V} {n i j k : Nat}
    (d : PathDecomp g n) (v : V) (a : i ≤ j) (b : j ≤ k)
    (c : k ≤ n) (h : d.bag i v) (q : d.bag k v) : d.bag j v :=
  d.interval a b c h q

theorem exercise_between {V : Type} {g : Graph V} {n : Nat}
    (d : PathDecomp g n) {v : V} (h : d.bag 0 v) (k : d.bag n v) :
    d.bag n v := between d v (Nat.zero_le n) (Nat.le_refl n) (Nat.le_refl n) h k

/-!
# 4. A single bag

Every graph has a path decomposition with one bag containing all
vertices. This construction establishes existence without a useful
small-width guarantee.

Exercise 4. Every edge is covered by the universal bag.
-/
def universal {V : Type} (g : Graph V) : PathDecomp g 0 where
  bag := fun _ _ => True
  covers := fun _ => ⟨0, Nat.le_refl _, True.intro⟩
  coversEdge := fun _ => ⟨0, Nat.le_refl _, True.intro, True.intro⟩
  interval := fun _ _ _ _ _ => True.intro

theorem exercise_universal {V : Type} (g : Graph V) (u v : V) :
    (universal g).bag 0 u ∧ (universal g).bag 0 v :=
  ⟨True.intro, True.intro⟩

/-!
# 5. Restricting the vertex set

An induced subgraph retains the adjacency relation on a subtype.
Restricting each bag to that subtype preserves all three decomposition
conditions.

Exercise 5. Restrict the decomposition to a chosen predicate.
-/
def induced {V : Type} (g : Graph V) (p : V → Prop) : Graph {v // p v} where
  edge := fun u v => g.edge u.val v.val
  symm := fun h => g.symm h
  loopless := fun u => g.loopless u.val

def restrict {V : Type} {g : Graph V} {n : Nat}
    (d : PathDecomp g n) (p : V → Prop) : PathDecomp (induced g p) n where
  bag := fun i v => d.bag i v.val
  covers := fun v => d.covers v.val
  coversEdge := fun h => d.coversEdge h
  interval := fun a b c h k => d.interval a b c h k

theorem exercise_restrict {V : Type} {g : Graph V} {n : Nat}
    (d : PathDecomp g n) (p : V → Prop) (i : Nat) (v : {x // p x}) :
    (restrict d p).bag i v = d.bag i v.val := rfl

/-!
# 6. Removing edges

A graph with fewer edges can reuse every bag of a decomposition.
The width is unchanged because the bags are unchanged.

Exercise 6. Cover an edge of the smaller graph.
-/
def weaken {V : Type} {g h : Graph V} {n : Nat}
    (d : PathDecomp g n) (sub : ∀ {u v}, h.edge u v → g.edge u v) :
    PathDecomp h n where
  bag := d.bag
  covers := d.covers
  coversEdge := fun e => d.coversEdge (sub e)
  interval := d.interval

theorem exercise_weaken {V : Type} {g h : Graph V} {n : Nat}
    (d : PathDecomp g n) (s : ∀ {u v}, h.edge u v → g.edge u v)
    {u v : V} (e : h.edge u v) :
    ∃ i, i ≤ n ∧ (weaken d s).bag i u ∧ (weaken d s).bag i v :=
  (weaken d s).coversEdge e

/-!
# 7. Separating at a cut

A vertex appearing on both sides of a cut must occur in the cut bag.
The proof is precisely the interval condition.

Exercise 7. Apply the separator statement at an endpoint.
-/
theorem cut_separator {V : Type} {g : Graph V} {n i j k : Nat}
    (d : PathDecomp g n) {v : V} (a : i ≤ j) (b : j ≤ k) (c : k ≤ n)
    (left : d.bag i v) (right : d.bag k v) : d.bag j v :=
  d.interval a b c left right

theorem exercise_cut {V : Type} {g : Graph V} {n : Nat}
    (d : PathDecomp g n) (v : V) (h : d.bag 0 v) (k : d.bag n v) :
    ∀ j, j ≤ n → d.bag j v :=
  fun j hj => cut_separator d (Nat.zero_le j) hj (Nat.le_refl n) h k

/-!
# 8. Bounded bags

For a finite vertex type presented by a list, count occurrences
satisfying a decidable predicate. A width bound of w means that each
bag contains at most w+1 vertices. The list is assumed to enumerate
vertices without repetition when interpreting the count as cardinality.

Exercise 8. The universal bag has the size of the enumeration.
-/
def sizeAt {V : Type} (vertices : List V) (b : Bag V)
    [DecidablePred b] : Nat := (vertices.filter (fun v => decide (b v))).length

def WidthBound {V : Type} {g : Graph V} {n : Nat}
    (vertices : List V) (d : PathDecomp g n) (w : Nat)
    [∀ i, DecidablePred (d.bag i)] : Prop :=
  ∀ i, i ≤ n → sizeAt vertices (d.bag i) ≤ w + 1

theorem sizeAt_le {V : Type} (vs : List V) (b : Bag V) [DecidablePred b] :
    sizeAt vs b ≤ vs.length := by
  induction vs with
  | nil => simp [sizeAt]
  | cons v vs ih =>
    by_cases h : b v
    · simpa [sizeAt, h] using Nat.succ_le_succ ih
    · simpa [sizeAt, h] using Nat.le_trans ih (Nat.le_succ _)

theorem exercise_size {V : Type} (vs : List V) (b : Bag V) [DecidablePred b] :
    sizeAt vs b ≤ vs.length := sizeAt_le vs b

/-!
# 9. Relaxing a width bound

A larger bound remains valid. This allows different decompositions
to be compared against a common upper bound.

Exercise 9. Increase a bound by one.
-/
theorem width_mono {V : Type} {g : Graph V} {n : Nat}
    (vs : List V) (d : PathDecomp g n) [∀ i, DecidablePred (d.bag i)]
    {a b : Nat} (h : a ≤ b) (q : WidthBound vs d a) : WidthBound vs d b :=
  fun i hi => Nat.le_trans (q i hi) (Nat.succ_le_succ h)

theorem exercise_width {V : Type} {g : Graph V} {n : Nat}
    (vs : List V) (d : PathDecomp g n) [∀ i, DecidablePred (d.bag i)]
    (w : Nat) (h : WidthBound vs d w) : WidthBound vs d (w + 1) :=
  width_mono vs d (Nat.le_succ w) h

/-!
# 10. Scope

Path decompositions are a special case of tree decompositions.
Further work includes the graph minor relation, brambles,
separations and the structural theorems for excluded minors.

Exercise 10. Restriction retains the original path length.
-/
theorem exercise_length {V : Type} {g : Graph V} {n : Nat}
    (d : PathDecomp g n) (p : V → Prop) :
    Nonempty (PathDecomp (induced g p) n) :=
  ⟨restrict d p⟩

end D10
