import Std

namespace MathBooks.CombinatorialOptimization

/-!
# Combinatorial Optimization · Certificates for discrete problems

Undergraduate study edition, December 2026, for Lean 4.36.0.
The chapters focus on certificates checked with inequalities and
induction. A certificate travels with an answer and can be verified
without repeating the search that produced it. The material assumes
basic graph terminology, arithmetic and induction on lists.
-/

/-!
## 1. Path costs and feasible potentials

Let w(u,v) be an edge cost and p(v) a potential. A bound of the form
p(v) ≤ p(u) + w(u,v) means a single edge cannot increase potential
by more than its cost. On a directed graph, use a separate premise
for membership of each edge. We work with a complete edge-cost function
so the statement below can use lists of vertices directly.
-/
def pathCost {V : Type} (w : V → V → Int) (start : V) : List V → Int
  | [] => 0
  | next :: rest => w start next + pathCost w next rest

def endpoint {V : Type} (start : V) : List V → V
  | [] => start
  | next :: rest => endpoint next rest

/-!
**C7.1.1. Potential lower bound.** The increase in potential from the
start to the final vertex is at most the path cost. For an empty list,
the increase and cost are zero. Otherwise apply the single-edge
inequality to the first step and the induction hypothesis to the
remaining steps. Adding the bounds cancels the intermediate potential.
-/
theorem potential_lower_bound {V : Type} (w : V → V → Int) (p : V → Int)
    (feasible : ∀ u v, p v ≤ p u + w u v) (start : V) (route : List V) :
    p (endpoint start route) ≤ p start + pathCost w start route := by
  induction route generalizing start with
  | nil => simp [endpoint, pathCost]
  | cons next rest ih =>
    have step := feasible start next
    have suffix := ih next
    simp only [endpoint, pathCost]
    omega

/-!
**Exercise C7.1.E1.** A candidate route has cost equal to the potential
increase. Prove that the candidate is shortest among the routes with
the same final vertex. Solution. Apply the lower bound to the rival
route and rewrite its endpoint. The lower bound equals the candidate
cost, yielding the desired comparison.
-/
theorem shortest_with_certificate {V : Type} (w : V → V → Int) (p : V → Int)
    (feasible : ∀ u v, p v ≤ p u + w u v) (start : V) (candidate rival : List V)
    (sameEnd : endpoint start rival = endpoint start candidate)
    (tight : p (endpoint start candidate) = p start + pathCost w start candidate) :
    pathCost w start candidate ≤ pathCost w start rival := by
  have bound := potential_lower_bound w p feasible start rival
  rw [sameEnd, tight] at bound
  omega

/-!
## 2. Capacity bounds and flow certificates

A cut partitions the vertices into two sets. For a feasible flow,
each forward cut edge has flow bounded by its capacity. Consequently
the sum of forward flows is bounded by the summed capacities. In a
network, conservation cancels internal flow terms when summing vertex
balances. The net flow across the cut is the sum of forward flows
minus backward flows. We formalize the bounding step for lists of
forward terms and a nonnegative aggregate backward flow.
-/
def boundedTerms : List (Nat × Nat) → Prop
  | [] => True
  | (flow, capacity) :: rest => flow ≤ capacity ∧ boundedTerms rest

/-!
**C7.2.1. Additive capacity bound.** For the empty list there is no
flow and no capacity. In the nonempty list add the first term's bound
to the bound for the tail. This induction works for parallel edges
because the list counts each edge separately.
-/
theorem forward_capacity_bound (edges : List (Nat × Nat)) (valid : boundedTerms edges) :
    (edges.map Prod.fst).sum ≤ (edges.map Prod.snd).sum := by
  induction edges with
  | nil => simp
  | cons edge rest ih =>
    obtain ⟨flow, capacity⟩ := edge
    change flow ≤ capacity ∧ boundedTerms rest at valid
    simp only [List.map_cons, List.sum_cons]
    have tailBound := ih valid.2
    exact Nat.add_le_add valid.1 tailBound

/-!
**Exercise C7.2.E1.** Assume one candidate attains the cut capacity
and another flow has a forward sum at most that capacity. Why can
the latter not improve the value? Solution. Subtracting a nonnegative
backward flow can only reduce the rival's forward sum. The natural
number subtraction in this exercise assumes that the flow value is
interpreted as a nonnegative quantity.
-/
theorem attaining_capacity_certifies (edges : List (Nat × Nat))
    (valid : boundedTerms edges) (backward candidate : Nat)
    (attains : candidate = (edges.map Prod.snd).sum) :
    (edges.map Prod.fst).sum - backward ≤ candidate := by
  have bound := forward_capacity_bound edges valid
  omega

/-!
## 3. Matching and covering certificates

A matching consists of edges sharing no endpoint. A vertex cover
meets every edge. Each matching edge can therefore choose a cover
vertex, and distinct matching edges must choose distinct vertices.
The next result isolates the corresponding counting argument in
a finite list of chosen vertex identifiers.
-/

/-!
**C7.3.1. Distinct representatives give a bound.** If the list of
chosen vertices has no duplicates and every chosen vertex belongs
to the cover list, its length is at most the length of the cover.
The standard-library lemma used by Lean removes chosen elements
one at a time, using distinctness to retain the remaining inclusion.
-/
theorem matching_cover_count {V : Type} [DecidableEq V]
    (chosen cover : List V) (distinct : chosen.Nodup)
    (included : ∀ v, v ∈ chosen → v ∈ cover) : chosen.length ≤ cover.length :=
  distinct.length_le_of_subset included

end MathBooks.CombinatorialOptimization
