module

public import Mathlib.Topology.UniformSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathBooks.CombinatorialOptimization

noncomputable section

/-!
# Combinatorial Optimization · Feasibility, Bounds, and Discrete Certificates

December 2026 · AItoBit Mathematics Series · Undergraduate

How do we know that a shortest path is shortest, a cut is minimum, or a
matching cannot be enlarged? A certificate is information that lets a
reader check such a claim without rerunning the algorithm that found the
candidate. This course assembles basic certificates for discrete
optimization and illustrates several relaxation methods.

Prerequisites are graph terminology, linear inequalities, and induction.
Chapters 1–5 develop elementary certificates. Chapters 6–9 connect them
to convex descriptions and general set structures. Chapters 10–12 treat
relaxations and routing. Each exercise is followed by a written and a
machine-checked solution. The mathematics is at undergraduate depth,
with finite and low-dimensional models made explicit.
-/

/-!
## 1. Graphs, paths, and certificates

A path here is a starting vertex followed by a list of visited
vertices. Its cost is the sum of step costs. Our model defines a cost
between every pair of vertices. For a graph with forbidden edges one
must additionally require that each represented step belong to the edge
set. The empty path has zero cost and ends where it begins.
-/
def pathCost {V : Type} (w : V → V → Int) (start : V) : List V → Int
  | [] => 0
  | next :: rest => w start next + pathCost w next rest

def endpoint {V : Type} (start : V) : List V → V
  | [] => start
  | next :: rest => endpoint next rest

theorem path_cost_append {V : Type} (w : V → V → Int) (start : V) (p q : List V) :
    pathCost w start (p++q)=pathCost w start p+pathCost w (endpoint start p) q := by
  induction p generalizing start with
  | nil => simp [pathCost, endpoint]
  | cons next p ih => simp [pathCost, endpoint, ih, add_assoc]

/-!
**Exercise 1A.** Compute the cost of a path with one step.
Solution. The recursive definition contributes w(u,v) and no later cost.
-/
theorem one_edge_cost {V : Type} (w : V → V → Int) (u v : V) :
    pathCost w u [v]=w u v := by simp [pathCost]

/-!
**Exercise 1B.** Concatenate two lists of steps. Prove that the
endpoint is obtained by following the second list after the first.
Solution. Induct on the first list. The empty case is immediate.
For a first step, take it and use the assertion for the remaining list.
-/
theorem endpoint_append {V : Type} (u : V) (p q : List V) :
    endpoint u (p++q)=endpoint (endpoint u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons v p ih => exact ih v

/-!
## 2. Linear relaxations and dual bounds

A linear relaxation enlarges the feasible set so that it contains
all the original integer choices. For maximization, any upper bound
on the relaxed objective also bounds the integer problem. A
nonnegative combination of constraints can supply such an upper bound
without finding the relaxed maximizer.
-/
theorem two_constraint_bound (a b ax bx l m : ℝ)
    (first : ax≤a) (second : bx≤b) (lpos : 0≤l) (mpos : 0≤m) :
    l*ax+m*bx≤l*a+m*b :=
  add_le_add (mul_le_mul_of_nonneg_left first lpos) (mul_le_mul_of_nonneg_left second mpos)

/-!
**Exercise 2A.** Bound 5x+3y using x+y≤4 and x≤2.
Solution. Multiply the first constraint by three and the second by
two, then add. The result is 5x+3y≤16.
-/
theorem resource_lp_bound (x y : ℝ) (total : x+y≤4) (single : x≤2) :
    5*x+3*y≤16 := by linarith

/-!
**Exercise 2B.** Give an integer point attaining this bound within
the nonnegative quadrant. Solution. The point (2,2) saturates both
constraints and reaches objective 16.
-/
theorem resource_lp_attainment :
    ∃ x y : Int, 0≤x ∧ 0≤y ∧ x+y≤4 ∧ x≤2 ∧ 5*x+3*y=16 := by
  refine ⟨2,2,?_⟩
  norm_num

/-!
## 3. Shortest paths and exchange arguments

A potential p is feasible for costs w when p(v)≤p(u)+w(u,v)
for each available step. Along a path, adding these inequalities
cancels the intermediate potentials. The potential increase gives
a lower bound on the path cost. In spanning tree arguments, a
different certificate emerges from exchanging one edge with
another and comparing the resulting costs.
-/
theorem potential_lower_bound {V : Type} (w : V → V → Int) (p : V → Int)
    (feasible : ∀ u v, p v≤p u+w u v) (start : V) (route : List V) :
    p (endpoint start route)≤p start+pathCost w start route := by
  induction route generalizing start with
  | nil => simp [endpoint,pathCost]
  | cons next rest ih =>
    have step := feasible start next
    have suffix := ih next
    simp only [endpoint,pathCost]
    omega

/-!
**Exercise 3A.** A candidate reaches its potential lower bound.
Why can no rival with the same destination be shorter? Solution.
Apply the lower bound to the rival and replace its endpoint by the
common destination. The lower bound equals the candidate cost.
-/
theorem shortest_with_certificate {V : Type} (w : V → V → Int) (p : V → Int)
    (feasible : ∀ u v, p v≤p u+w u v) (start : V) (candidate rival : List V)
    (sameEnd : endpoint start rival=endpoint start candidate)
    (tight : p (endpoint start candidate)=p start+pathCost w start candidate) :
    pathCost w start candidate≤pathCost w start rival := by
  have bound := potential_lower_bound w p feasible start rival
  rw [sameEnd,tight] at bound
  omega

/-!
**Exercise 3B.** Suppose replacing an edge preserves the spanning
tree property and the new edge costs no more. Show the tree cost
cannot increase. Solution. The cost of the common edges appears on
both sides. Compare just the removed and inserted edge.
-/
theorem edge_exchange_cost (common old new : Int) (cheaper : new≤old) :
    common+new≤common+old := by omega

/-!
## 4. Flows and cuts

Flow conservation cancels contributions of internal edges when vertex
balances are summed over one side of a cut. A cut upper bound then
follows by bounding every forward edge by its capacity. Reverse
flow can only lower the net flux. We verify the summation bound
for a list of forward edges.
-/
def boundedTerms : List (Nat × Nat) → Prop
  | [] => True
  | (flow, capacity) :: rest => flow≤capacity ∧ boundedTerms rest

theorem forward_capacity_bound (edges : List (Nat × Nat)) (valid : boundedTerms edges) :
    (edges.map Prod.fst).sum≤(edges.map Prod.snd).sum := by
  induction edges with
  | nil => simp
  | cons edge rest ih =>
    obtain ⟨flow,capacity⟩ := edge
    change flow≤capacity ∧ boundedTerms rest at valid
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add valid.1 (ih valid.2)

/-!
**Exercise 4A.** If one solution attains cut capacity, show that the
net forward-minus-backward total of another feasible solution cannot
exceed it. Solution. The forward total is at most capacity and
subtracting a natural backward total cannot increase it.
-/
theorem attaining_capacity_certifies (edges : List (Nat × Nat))
    (valid : boundedTerms edges) (backward candidate : Nat)
    (attains : candidate=(edges.map Prod.snd).sum) :
    (edges.map Prod.fst).sum-backward≤candidate := by
  have bound := forward_capacity_bound edges valid
  omega

/-!
**Exercise 4B.** Calculate the maximum possible net flux through
forward edges of capacities 3 and 5 and a reverse edge with
nonnegative flow. Solution. The forward sum is at most eight, and
the subtraction can only decrease this.
-/
theorem two_crossing_edges (x y backward : Nat) (hx : x≤3) (hy : y≤5) :
    x+y-backward≤8 := by omega

/-!
## 5. Matchings and augmenting paths

A matching is a set of edges without shared endpoints. An alternating
path switches between matched and unmatched edges. If both endpoints
are unmatched and the alternation begins and ends with unmatched
edges, flipping membership along the path increases the matching
size by one. The local feasibility proof checks that internal
vertices retain one incident matched edge after flipping.
-/
theorem alternating_augmentation_count (common removed added : Nat)
    (alternation : added=removed+1) : common+added=common+removed+1 := by omega

/-!
**Exercise 5A.** Bound a matching by the size of a vertex cover.
Solution. Choose a covering vertex for each matched edge. A vertex
cannot represent two distinct matching edges, so the resulting list
has no duplicates and is contained in the cover.
-/
theorem matching_cover_count {V : Type} [DecidableEq V]
    (chosen cover : List V) (distinct : chosen.Nodup)
    (included : ∀ v, v∈chosen → v∈cover) : chosen.length≤cover.length :=
  distinct.length_le_of_subset included

/-!
**Exercise 5B.** An alternating cycle has equally many matched and
unmatched edges. What happens to the size when flipping the cycle?
Solution. Replace the removed count by the equal added count, so
the total size is unchanged.
-/
theorem alternating_cycle_count (common removed added : Nat) (equal : removed=added) :
    common+added=common+removed := by omega

/-!
## 6. A matching relaxation and the odd-set inequality

An inequality requiring at most one unit incident to any vertex
is necessary for a matching indicator. On a triangle it is not
sufficient to describe the convex hull of matchings. Assigning
one half to each edge satisfies all three vertex inequalities but
gives total edge weight three halves. An integer matching has at
most one edge.
-/
theorem triangle_fractional_feasible :
    ∃ x y z : ℝ, x+y≤1 ∧ y+z≤1 ∧ z+x≤1 ∧ 1<x+y+z := by
  refine ⟨1/2,1/2,1/2,?_⟩
  norm_num

/-!
**Exercise 6A.** Prove the integer upper bound for the triangle.
Solution. Adding all three constraints bounds twice the edge sum
by three. Integrality therefore bounds the sum by one.
-/
theorem triangle_integral_bound (x y z : Int) (a : x+y≤1) (b : y+z≤1) (c : z+x≤1) :
    x+y+z≤1 := by omega

/-!
**Exercise 6B.** Show that the same addition gives a sharp real
upper bound of three halves. Solution. For real coordinates, divide
the sum of the three constraints by two. The half assignment is tight.
-/
theorem triangle_real_bound (x y z : ℝ) (a : x+y≤1) (b : y+z≤1) (c : z+x≤1) :
    x+y+z≤3/2 := by linarith

/-!
## 7. Total unimodularity in a two-row example

A matrix is totally unimodular when every square minor has
determinant 0, 1 or −1. Integer right-hand sides then interact well
with basic solutions. We check the basic two-dimensional mechanism:
when a two-by-two determinant is ±1, Cramer's numerators are integers
and division by the determinant preserves integrality.
-/
theorem unimodular_two_by_two (a b c d u v : Int)
    (det : a*d-b*c=1 ∨ a*d-b*c=-1) :
    ∃ x y : Int, a*x+b*y=u ∧ c*x+d*y=v := by
  rcases det with positive | negative
  · refine ⟨d*u-b*v,a*v-c*u,?_⟩
    constructor
    · calc
        a*(d*u-b*v)+b*(a*v-c*u)=(a*d-b*c)*u := by ring
        _=u := by rw [positive,one_mul]
    · calc
        c*(d*u-b*v)+d*(a*v-c*u)=(a*d-b*c)*v := by ring
        _=v := by rw [positive,one_mul]
  · refine ⟨-(d*u-b*v),-(a*v-c*u),?_⟩
    constructor
    · calc
        a*(-(d*u-b*v))+b*(-(a*v-c*u))=-(a*d-b*c)*u := by ring
        _=u := by rw [negative,neg_neg,one_mul]
    · calc
        c*(-(d*u-b*v))+d*(-(a*v-c*u))=-(a*d-b*c)*v := by ring
        _=v := by rw [negative,neg_neg,one_mul]

/-!
**Exercise 7A.** Solve x+y=u and y=v over the integers.
Solution. The triangular basis has determinant one. Substitute
y=v and take x=u−v.
-/
theorem upper_unit_triangular (u v : Int) : ∃ x y : Int, x+y=u ∧ y=v := by
  exact ⟨u-v,v,by omega,rfl⟩

/-!
**Exercise 7B.** Explain why determinant two can obstruct integrality.
Solution. The equation 2x=1 has no integer x, since doubling any
integer gives an even result.
-/
theorem determinant_two_obstruction : ¬∃ x : Int, 2*x=1 := by
  rintro ⟨x,h⟩
  omega

/-!
## 8. Matroid exchange and greedy weights

In a matroid, independent sets satisfy an augmentation rule.
It lets a smaller independent set accept some element of a
larger independent set. For the elementary uniform matroid,
independence means cardinality at most a fixed rank. Adding a new
element preserves independence as long as there is room. For
weight comparisons, each exchange alters only the swapped elements.
-/
theorem uniform_augmentation (size rank : Nat) (room : size<rank) : size+1≤rank := by omega

/-!
**Exercise 8A.** Replace an element of weight a by one of weight
b≥a. Solution. The common contribution cancels, leaving the
comparison between b and a.
-/
theorem exchange_weight_order (common a b : Int) (ordered : a≤b) :
    common+a≤common+b := by omega

/-!
**Exercise 8B.** On a ground set with three objects of ordered
weights a≥b≥c, prove that keeping the first two is at least as
good as either other two-object choice. Solution. Compare the
differing weights for each choice. The common weight cancels.
-/
theorem uniform_three_greedy (a b c : Int) (ab : b≤a) (bc : c≤b) :
    a+c≤a+b ∧ b+c≤a+b := by constructor <;> omega

/-!
## 9. Submodular functions

Submodularity captures diminishing returns: an extra item provides
no greater marginal gain against a larger background. A two-variable
example is F(x,y)=αx+βy−γxy with γ≥0. Turning x from zero to one
adds α−γy. This gain decreases as y increases.
-/
def twoItemValue (a b penalty x y : ℝ) : ℝ := a*x+b*y-penalty*x*y

theorem diminishing_gain (a b penalty y z : ℝ) (positive : 0≤penalty) (ordered : y≤z) :
    twoItemValue a b penalty 1 z-twoItemValue a b penalty 0 z ≤
      twoItemValue a b penalty 1 y-twoItemValue a b penalty 0 y := by
  unfold twoItemValue
  nlinarith only [mul_le_mul_of_nonneg_left ordered positive]

/-!
**Exercise 9A.** Evaluate the interaction at the set containing both
items. Solution. The value is α+β−γ. The interaction decreases the
sum of the two singleton values by γ.
-/
theorem two_item_overlap (a b penalty : ℝ) :
    twoItemValue a b penalty 1 1=a+b-penalty := by
  unfold twoItemValue
  ring

/-!
**Exercise 9B.** Compare the sum of singleton values with the union
value plus the empty-set value. Solution. Expanding everything leaves
γ as the difference, which is nonnegative.
-/
theorem two_item_submodular (a b penalty : ℝ) (positive : 0≤penalty) :
    twoItemValue a b penalty 1 1+twoItemValue a b penalty 0 0≤
      twoItemValue a b penalty 1 0+twoItemValue a b penalty 0 1 := by
  unfold twoItemValue
  nlinarith

/-!
## 10. Approximation by threshold rounding

A fractional vertex cover gives each vertex a number between zero
and one. Every edge requires the sum at its endpoints to be at least
one. Rounding each endpoint with value at least one half up to one
produces a valid integral cover. If both endpoints stayed below the
threshold their sum would be below one.
-/
theorem cover_round_edge (x y : ℝ) (covered : 1≤x+y) : 1/2≤x ∨ 1/2≤y := by
  by_cases hx : 1/2≤x
  · exact Or.inl hx
  · exact Or.inr (by linarith [lt_of_not_ge hx])

/-!
**Exercise 10A.** Bound the rounded indicator by twice its fractional
value. Solution. If x≥1/2, the round-up value is one and 2x≥1.
Otherwise the round-up value is zero and x is nonnegative.
-/
theorem cover_round_cost (x : ℝ) (nonnegative : 0≤x) :
    (if 1/2≤x then (1:ℝ) else 0)≤2*x := by
  split <;> rename_i h <;> linarith

/-!
**Exercise 10B.** Apply the edge certificate to both edges of a path
with three vertices. Solution. Each edge has a fractional sum of at
least one, so on each edge one endpoint passes the threshold.
-/
theorem cover_round_two_edges (x y z : ℝ) (first : 1≤x+y) (second : 1≤y+z) :
    (1/2≤x ∨ 1/2≤y) ∧ (1/2≤y ∨ 1/2≤z) :=
  ⟨cover_round_edge x y first, cover_round_edge y z second⟩

/-!
## 11. Vector relaxations for cuts

In a cut, signs assigned to vertices describe the two sides. With
signs s and t, the quantity (1−st)/2 is one for opposite sides and
zero for the same side. A vector relaxation replaces signs with
unit vectors and their product with a dot product. The resulting
local objective is a multiple of the squared vector distance.
A rounding theorem is needed to turn a vector solution into a cut.
-/
theorem unit_vector_edge (x y u v : ℝ) (unit1 : x^2+y^2=1) (unit2 : u^2+v^2=1) :
    (1-(x*u+y*v))/2=((x-u)^2+(y-v)^2)/4 := by nlinarith

/-!
**Exercise 11A.** Compute the contribution of opposite signs.
Solution. Their product is −1, so the expression is (1+1)/2=1.
-/
theorem opposite_sign_edge : (1-(1:ℝ)*(-1))/2=1 := by norm_num

/-!
**Exercise 11B.** Compute the contribution of two identical
unit vectors. Solution. Their dot product is one, so the edge score
is zero. Equivalently, the squared distance vanishes.
-/
theorem equal_vector_edge (x y : ℝ) (unit : x^2+y^2=1) :
    (1-(x*x+y*y))/2=0 := by nlinarith

/-!
## 12. Routing and metric shortcutting

In a metric routing problem, revisiting a vertex can be removed by
joining its neighbors directly. The triangle inequality ensures
that the shortcut is no longer than the old two-step route.
This local operation is used in metric travelling-salesman
approximations. A full algorithm also constructs an appropriate
walk and justifies coverage of every required vertex.
-/
theorem shortcut_cost {V : Type} (d : V → V → ℝ)
    (triangle : ∀ x y z, d x z≤d x y+d y z) (u v w : V) :
    d u w≤d u v+d v w := triangle u v w

/-!
**Exercise 12A.** Apply two shortcuts to a path of three steps.
Solution. First bound d(a,c) by d(a,b)+d(b,c).
Then bound d(a,e) by d(a,c)+d(c,e) and combine.
-/
theorem two_shortcuts {V : Type} (d : V → V → ℝ)
    (triangle : ∀ x y z, d x z≤d x y+d y z) (a b c e : V) :
    d a e≤d a b+d b c+d c e := by linarith [triangle a c e, triangle a b c]

/-!
**Exercise 12B.** If a spanning tree lower-bounds the optimal tour and
a traversal costs twice the tree weight, bound the traversal by twice
the optimum. Solution. Multiply the lower-bound inequality by two.
-/
theorem doubled_tree_bound (tree optimum walk : ℝ) (lower : tree≤optimum) (twice : walk=2*tree) :
    walk≤2*optimum := by linarith

/-!
## References and further study

- Alexander Schrijver, *Combinatorial Optimization*. See the treatment
  of matchings, flows, polyhedra, and matroids.
- David P. Williamson and David B. Shmoys, *The Design of Approximation
  Algorithms*. See linear relaxations, rounding, cuts, and metric routing.

The checked statements capture the specified certificates and finite
models. A complete treatment of matching algorithms, matroid intersection,
semidefinite rounding guarantees, and approximation ratios for complete
routing algorithms requires additional results.
-/

end
end MathBooks.CombinatorialOptimization
