import Std

set_option warningAsError true
set_option doc.verso true
set_option doc.verso.suggestions false

namespace P10

/-!
# Percolation and Lattice Models

Research study draft · 2026

A bond configuration selects open edges in a lattice. Connectivity
is the existence of a finite path through open edges. This draft
proves deterministic connectivity and crossing properties that
hold for every configuration. Probability laws, critical thresholds
and scaling limits require further development.
-/

/-!
# 1. Open paths

A path starts at a vertex and extends along open edges. The
relation is reflexive, so a vertex is connected to itself even
when no edge is open.

Exercise 1. A single open edge gives a connection.
-/
inductive Reach {V : Type} (edge : V → V → Prop) : V → V → Prop
  | refl (v : V) : Reach edge v v
  | tail {u v w : V} : Reach edge u v → edge v w → Reach edge u w

theorem exercise_edge {V : Type} {e : V → V → Prop} {u v : V}
    (h : e u v) : Reach e u v := Reach.tail (Reach.refl u) h

/-!
# 2. Concatenation

A path from u to v and a path from v to w combine to
give a path from u to w.

Exercise 2. Join two open connections.
-/
theorem reach_trans {V : Type} {e : V → V → Prop} {u v w : V}
    (h : Reach e u v) (k : Reach e v w) : Reach e u w := by
  induction k with
  | refl => exact h
  | tail _ edge ih => exact Reach.tail ih edge

theorem exercise_join {V : Type} {e : V → V → Prop} {a b c : V}
    (h : Reach e a b) (k : Reach e b c) : Reach e a c :=
  reach_trans h k

/-!
# 3. Reversing paths

When open edges are symmetric, every path can be reversed.
A single edge is reversed by symmetry and a longer path by
repeated concatenation.

Exercise 3. Reverse an open connection.
-/
theorem reach_symm {V : Type} {e : V → V → Prop}
    (sym : ∀ {u v}, e u v → e v u) {u v : V}
    (h : Reach e u v) : Reach e v u := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ edge ih =>
    exact reach_trans (Reach.tail (Reach.refl _) (sym edge)) ih

theorem exercise_reverse {V : Type} {e : V → V → Prop}
    (sym : ∀ {u v}, e u v → e v u) {u v : V} (h : e u v) :
    Reach e v u := Reach.tail (Reach.refl _) (sym h)

/-!
# 4. Opening more bonds

A larger set of open edges preserves every existing path.
This deterministic monotonicity underlies coupling arguments.

Exercise 4. Transfer a path into a larger configuration.
-/
theorem reach_mono {V : Type} {e f : V → V → Prop}
    (sub : ∀ {u v}, e u v → f u v) {u v : V} (h : Reach e u v) :
    Reach f u v := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ edge ih => exact Reach.tail ih (sub edge)

theorem exercise_mono {V : Type} {e f : V → V → Prop}
    (sub : ∀ {u v}, e u v → f u v) {u v : V} (h : e u v) :
    Reach f u v := reach_mono sub (Reach.tail (Reach.refl _) h)

/-!
# 5. Crossing events

A crossing connects some vertex on the starting side of a
region to some vertex on the opposite side. We represent each
side by a predicate on vertices.

Exercise 5. A crossing survives the opening of additional edges.
-/
def Crosses {V : Type} (e : V → V → Prop) (left right : V → Prop) : Prop :=
  ∃ u v, left u ∧ right v ∧ Reach e u v

theorem crossing_mono {V : Type} {e f : V → V → Prop}
    (sub : ∀ {u v}, e u v → f u v) {l r : V → Prop}
    (h : Crosses e l r) : Crosses f l r := by
  obtain ⟨u,v,hu,hv,p⟩ := h
  exact ⟨u,v,hu,hv,reach_mono sub p⟩

theorem exercise_crossing {V : Type} {e : V → V → Prop}
    {l r : V → Prop} (u v : V) (hu : l u) (hv : r v) (h : e u v) :
    Crosses e l r := ⟨u,v,hu,hv,Reach.tail (Reach.refl _) h⟩

/-!
# 6. Closed cuts

A cut separates vertices into a chosen side and its complement.
If no open edge leaves that side, a path starting there remains
inside it.

Exercise 6. A closed cut blocks a crossing.
-/
theorem stays_inside {V : Type} {e : V → V → Prop} (p : V → Prop)
    (closed : ∀ {u v}, p u → e u v → p v) {u v : V}
    (hu : p u) (h : Reach e u v) : p v := by
  induction h with
  | refl => exact hu
  | tail _ edge ih => exact closed ih edge

theorem no_crossing {V : Type} {e : V → V → Prop} (p : V → Prop)
    (closed : ∀ {u v}, p u → e u v → p v) :
    ¬ Crosses e p (fun v => ¬ p v) := by
  intro h
  obtain ⟨u,v,hu,hv,path⟩ := h
  exact hv (stays_inside p closed hu path)

/-!
# 7. Clusters

The cluster of a vertex consists of all vertices it can reach.
For symmetric edges, reachability gives an equivalence relation.

Exercise 7. Two vertices in a cluster are connected.
-/
def Cluster {V : Type} (e : V → V → Prop) (u v : V) : Prop := Reach e u v
theorem cluster_self {V : Type} (e : V → V → Prop) (u : V) :
    Cluster e u u := Reach.refl _
theorem cluster_equal_reach {V : Type} {e : V → V → Prop}
    (sym : ∀ {u v}, e u v → e v u) {u v w : V}
    (hv : Cluster e u v) (hw : Cluster e u w) : Reach e v w :=
  reach_trans (reach_symm sym hv) hw
theorem exercise_cluster {V : Type} {e : V → V → Prop}
    (sym : ∀ {u v}, e u v → e v u) {u v : V}
    (h : Cluster e u v) : Cluster e v u := reach_symm sym h

/-!
# 8. Nested configurations

If one configuration opens fewer bonds than another, the
cluster of any vertex can only grow.

Exercise 8. Transfer cluster membership.
-/
theorem cluster_mono {V : Type} {e f : V → V → Prop}
    (sub : ∀ {u v}, e u v → f u v) (u v : V) :
    Cluster e u v → Cluster f u v := reach_mono sub

theorem exercise_same {V : Type} {e : V → V → Prop} {u v : V}
    (h : Cluster e u v) : Cluster e u v := h

/-!
# 9. Two routes

A path may use edges from either of two subnetworks.
Connections in either subnetwork remain valid in their union.

Exercise 9. Connect through the left subnetwork.
-/
def joinEdges {V : Type} (e f : V → V → Prop) (u v : V) : Prop := e u v ∨ f u v
theorem left_sub {V : Type} (e f : V → V → Prop) {u v : V}
    (h : Reach e u v) : Reach (joinEdges e f) u v :=
  reach_mono (fun x => Or.inl x) h
theorem right_sub {V : Type} (e f : V → V → Prop) {u v : V}
    (h : Reach f u v) : Reach (joinEdges e f) u v :=
  reach_mono (fun x => Or.inr x) h
theorem exercise_two_routes {V : Type} (e f : V → V → Prop) {u v w : V}
    (h : Reach e u v) (k : Reach f v w) : Reach (joinEdges e f) u w :=
  reach_trans (left_sub e f h) (right_sub e f k)

/-!
# 10. Scope

These statements hold pointwise for any bond configuration.
A percolation model additionally specifies a probability
measure on configurations and a graph or lattice.

Exercise 10. Concatenate a crossing with a continuation.
-/
theorem extend_connection {V : Type} {e : V → V → Prop}
    {u v w : V} (h : Reach e u v) (k : Reach e v w) : Reach e u w :=
  reach_trans h k

end P10
