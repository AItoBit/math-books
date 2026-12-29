import Mathlib.Data.Fintype.Prod

import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option doc.verso true
set_option doc.verso.suggestions false

namespace TopologicalData

open Relation Finset

variable {X Y Z I : Type*}

/-!
# Topological Data Analysis

**Filtrations, connectivity and stability**

When distances move a little, an edge may enter a graph earlier or later. A single changed edge can merge two large clusters. We follow features through the scale parameter to ask what a perturbation actually preserves.

## A route through the proofs

The catalogue preparation is G5, C5, P3. Read each argument first with the formulas alone. Then match its hypotheses with the variables in the Lean declaration. The symbol ℝ means the real numbers. The term Fintype records a finite indexing type. A proof beginning with intro names inputs and assumptions. The tactic rw applies an equality, and simp simplifies with a collection of rules. The lines following by belong to the proof.

This working edition checks the named results at their stated scope. Questions in the research discussion are invitations to investigate. Cited papers supply context for further study.

# 1. From distances to a filtration

## The threshold is part of the data analysis

Imagine a survey that reports the separation between each pair of sampling sites. At one kilometer the network may appear fragmented. At twenty kilometers it may look connected. Which conclusion should be trusted? The more informative question asks how the two pictures are related, and how far the transition could move under measurement error.

We start with a type $`X` of points and a function $`d:X\times X\to\mathbb R`. A metric will be the guiding example. Individual proofs will name precisely which metric properties they use. A finite subset of $`X` can serve as the vertex set of a simplex. A simplicial complex is a collection of finite subsets closed under taking subsets. A filtration is a collection of complexes indexed by a scale $`r` in which every simplex present at $`r` remains present at all larger scales.

The Lean predicates below accept arbitrary subsets. To obtain the usual abstract complexes, apply them to finite subsets. This avoids carrying a finiteness proof through arguments that use only inclusion. In the metric examples scales are nonnegative. All balls and distance tests in this development include their boundary.

## Two rules for admitting a simplex

The Vietoris–Rips rule admits $`A` at scale $`r` if $`d(x,y)\le r` for all ordered pairs of points in $`A`. It uses $`r` as a bound on the diameter, with no factor of two. Its input can be a table of dissimilarities.
-/

def rips (d : X → X → ℝ) (r : ℝ) (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, d x y ≤ r

/-!
The Čech rule asks for one center $`z\in X` with $`d(z,x)\le r` for every $`x\in A`. In a metric this is the common intersection test for the radius-$`r` balls. The ambient space for the center matters. If only the observed sites are allowed as centers, the resulting complex can differ from the one formed in a surrounding Euclidean space. Here the type $`X` specifies the available ambient points. A sample may be a proper subset of $`X`.
-/

def cech (d : X → X → ℝ) (r : ℝ) (A : Set X) : Prop :=
  ∃ z, ∀ x ∈ A, d z x ≤ r

/-!
**Face property for Rips.** Let $`B\subseteq A` and suppose $`A` passes the pairwise test. For each $`x,y\in B` use inclusion to place both points in $`A`, then apply its test. Every pair in $`B` passes.
-/

theorem rips_face {d : X → X → ℝ} {r : ℝ} {A B : Set X}
    (h : rips d r A) (hBA : B ⊆ A) : rips d r B :=
  fun x hx y hy => h x (hBA hx) y (hBA hy)

/-!
**Filtration property for Rips.** If $`r\le s`, compose each pairwise bound at scale $`r` with the inequality $`r\le s`. Thus the same simplex persists at $`s`.
-/

theorem rips_grows {d : X → X → ℝ} {r s : ℝ} {A : Set X}
    (h : rips d r A) (hrs : r ≤ s) : rips d s A :=
  fun x hx y hy => (h x hx y hy).trans hrs

/-!
**Face property for Čech.** Recover the witness $`z` for $`A`. For any $`x\in B` the inclusion $`B\subseteq A` allows the original bound $`d(z,x)\le r`. Choose the very same $`z` for $`B`. A different choice of center for each vertex would fail to prove the existential statement.
-/

theorem cech_face {d : X → X → ℝ} {r : ℝ} {A B : Set X}
    (h : cech d r A) (hBA : B ⊆ A) : cech d r B := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun x hx => hz x (hBA hx)⟩

/-!
**Filtration property for Čech.** Keep the witness fixed and enlarge the radius by transitivity of the order. This proves the scale inclusion without finding an optimal center.
-/

theorem cech_grows {d : X → X → ℝ} {r s : ℝ} {A : Set X}
    (h : cech d r A) (hrs : r ≤ s) : cech d s A := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, fun x hx => (hz x hx).trans hrs⟩

/-!
## Comparing conventions

**Theorem.** For a nonempty simplex, the Rips test at $`r` implies the Čech test at $`r`. Under symmetry and the triangle inequality, the Čech test at $`r` implies the Rips test at $`2r`.

**Proof of the first inclusion.** Choose any vertex $`x` in the nonempty simplex. The pairwise bound against that vertex makes it a valid center. This argument requires no metric axiom. Its only use of nonemptiness is to produce that center.
-/

theorem rips_to_cech {d : X → X → ℝ} {r : ℝ} {A : Set X}
    (ha : A.Nonempty) (h : rips d r A) : cech d r A := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, h x hx⟩

/-!
**Proof of the second inclusion.** Take a common center $`z`. For $`x,y\in A`, the triangle inequality and symmetry give

$$`d(x,y)\le d(x,z)+d(z,y)=d(z,x)+d(z,y)\le 2r.`

Apply this estimate to all ordered pairs. The code reverses one of the two distances explicitly before using linear arithmetic.
-/

theorem cech_to_rips {d : X → X → ℝ} {r : ℝ} {A : Set X}
    (hs : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (h : cech d r A) : rips d (2 * r) A := by
  obtain ⟨z, hz⟩ := h
  intro x hx y hy
  have htri := ht x z y
  rw [hs x z] at htri
  linarith [hz x hx, hz y hy]

/-!
**Solved problem.** A computer implementation describes its Rips scale by a radius $`\rho` and joins points separated by at most $`2\rho`. Which parameter should be supplied to the pairwise rule above?

**Solution.** Set $`r=2\rho` in that rule. The second inclusion then sends a Čech simplex at radius $`\rho` to the implementation's Rips simplex at radius $`\rho`. Recording this translation prevents an accidental second factor of two when comparing results from different software.

# 2. Maps between observations

## One inequality per ordered pair

Suppose a second observation system has points $`Y`, dissimilarity $`e` and a map $`f:X\to Y` associating each original site with a new one. We measure the expansion of $`f` by a one-sided additive budget,

$$`e(f(x),f(y))\le d(x,y)+\delta.`

When $`\delta` is nonnegative, short edges stay short after allowing that much extra scale. Collapse is allowed. Two old sites may even have the same new representative. Such a map gives information in a single direction. A comparison in the other direction will require more evidence.
-/

def expands (d : X → X → ℝ) (e : Y → Y → ℝ) (f : X → Y) (δ : ℝ) : Prop :=
  ∀ x y, e (f x) (f y) ≤ d x y + δ

/-!
**Composition law.** Suppose $`g:Y\to Z` has expansion budget $`\varepsilon` from $`e` to a dissimilarity $`q`. Then $`g\circ f` has budget $`\delta+\varepsilon`.

**Proof.** First apply the bound for $`g` to $`f(x),f(y)`, then the bound for $`f` to $`x,y`. In detail,

$$`q(gf(x),gf(y))\le e(f(x),f(y))+\varepsilon\le d(x,y)+\delta+\varepsilon.`

Associativity of real addition gives the required form. Retaining separate letters for the two budgets is useful when one map is a high-quality reconstruction and the other a coarse projection.
-/

theorem expands_comp {d : X → X → ℝ} {e : Y → Y → ℝ} {q : Z → Z → ℝ}
    {f : X → Y} {g : Y → Z} {δ ε : ℝ}
    (h : expands d e f δ) (k : expands e q g ε) :
    expands d q (g ∘ f) (δ + ε) := by
  intro x y
  simp only [Function.comp_apply]
  linarith [h x y, k (f x) (f y)]

/-!
## Simplicial images

**Rips image theorem.** The image of any Rips simplex at scale $`r` is a Rips simplex at $`r+\delta`.

**Proof.** Pick two vertices of the image. Membership in the image supplies representatives $`x,y\in A`. Apply the expansion bound and then use $`d(x,y)\le r`. No uniqueness of representatives is used. This is why a many-to-one map can still define the simplicial comparison.
-/

theorem rips_image {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {δ r : ℝ} {A : Set X} (h : expands d e f δ) (ha : rips d r A) :
    rips e (r + δ) (f '' A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (h x y).trans (add_le_add (ha x hx y hy) le_rfl)

/-!
**Čech image theorem.** Under the same expansion bound the image of a Čech simplex at scale $`r` passes the Čech test at $`r+\delta`.

**Proof.** Let $`z` be the witness for $`A`. Use $`f(z)` as the new witness. For each image point, choose a preimage $`x\in A` and estimate

$$`e(f(z),f(x))\le d(z,x)+\delta\le r+\delta.`

The formal hypothesis on $`f` includes its value at $`z`. This can be a real restriction if the observations form a small part of the space in which centers are sought.
-/

theorem cech_image {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {δ r : ℝ} {A : Set X} (h : expands d e f δ) (ha : cech d r A) :
    cech e (r + δ) (f '' A) := by
  obtain ⟨z, hz⟩ := ha
  use f z
  rintro _ ⟨x, hx, rfl⟩
  exact (h z x).trans (add_le_add (hz x hx) le_rfl)

/-!
**Solved problem.** A data table supplies pairwise distances only on the observed vertices. A proposed map is specified only on those vertices. Which comparison can be deduced immediately from a bound on every tabulated pair?

**Solution.** The Rips image theorem uses exactly those comparisons. The Čech image theorem also applies if the allowable centers are among the same vertices. For an external ambient center the proof asks for its image and the expansion inequalities involving it. A table confined to observed pairs does not supply those premises. The obstruction lies in the witness step of the proof, even if both complexes use the same reported scale.

# 3. Single linkage as a path relation

## Chains can cross a long gap

For a metric, the edges of the Rips complex determine its connected components. It suffices to know which vertices can be joined by a finite chain of allowed steps. We work with a slightly more general undirected graph. For an arbitrary dissimilarity, declare an edge at scale $`r` when either $`d(x,y)\le r` or $`d(y,x)\le r`. Under symmetry these alternatives coincide. For asymmetric data this is an explicit choice of graph and need not equal the pairwise simplex rule, which tests both directions.
-/

def edge (d : X → X → ℝ) (r : ℝ) (x y : X) : Prop :=
  d x y ≤ r ∨ d y x ≤ r

/-!
Write $`x\sim_r y` when there is a chain of such edges from $`x` to $`y`, allowing a chain of length zero. The reflexive transitive closure in Lean is generated by a stationary path and the operation of appending one edge. Its induction principle will let us prove properties of every finite chain without selecting a shortest one.
-/

def linked (d : X → X → ℝ) (r : ℝ) : X → X → Prop :=
  ReflTransGen (edge d r)

/-!
A stationary path gives $`x\sim_r x` at every scale. In this graph model the vertex set is fixed even at scales with no allowed edges.
-/

theorem stay (d : X → X → ℝ) (r : ℝ) (x : X) : linked d r x x :=
  ReflTransGen.refl

/-!
Any ordered comparison $`d(x,y)\le r` supplies one of the two edge witnesses. Taking that single edge gives $`x\sim_r y`.
-/

theorem direct {d : X → X → ℝ} {r : ℝ} {x y : X}
    (h : d x y ≤ r) : linked d r x y :=
  ReflTransGen.single (Or.inl h)

/-!
**Reversal.** A path from $`x` to $`y` gives a path from $`y` to $`x`.

**Proof.** Induct on the path. A stationary path reverses to itself. If a path ends with an edge from $`b` to $`y`, exchange the two alternatives of the edge predicate to get an edge from $`y` to $`b`. Follow this edge by the reversed prefix supplied by the induction hypothesis.
-/

theorem reverse {d : X → X → ℝ} {r : ℝ} {x y : X}
    (h : linked d r x y) : linked d r y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact (ReflTransGen.single (r := edge d r) (Or.symm h)).trans ih

/-!
**Concatenation.** A path from $`x` to $`y` followed by one from $`y` to $`z` yields a path from $`x` to $`z`. This is transitivity of the closure. It uses one common scale.
-/

theorem join_paths {d : X → X → ℝ} {r : ℝ} {x y z : X}
    (h : linked d r x y) (k : linked d r y z) : linked d r x z :=
  ReflTransGen.trans h k

/-!
## Mapping and enlarging paths

**Path mapping lemma.** Suppose $`f:X\to Y` sends every ordered comparison $`d(a,b)\le r` to $`e(f(a),f(b))\le s`. Then $`x\sim_r y` implies $`f(x)\sim_s f(y)`, using the respective dissimilarities.

**Proof.** Map a stationary path to a stationary path. At an appended edge, apply the comparison hypothesis in the orientation selected by that edge. The resulting disjunction gives a target edge that can be appended to the path obtained by induction.
-/

theorem path_map {d : X → X → ℝ} {e : Y → Y → ℝ} {r s : ℝ} {x y : X}
    (f : X → Y) (hf : ∀ a b, d a b ≤ r → e (f a) (f b) ≤ s)
    (h : linked d r x y) : linked e s (f x) (f y) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih =>
    apply ReflTransGen.tail ih
    exact Or.imp (hf _ _) (hf _ _) h

/-!
**Persistence.** If $`r\le s` then every path at $`r` is a path at $`s`. Apply the mapping lemma to the identity map. Every step bound passes to the larger scale by transitivity.
-/

theorem later {d : X → X → ℝ} {r s : ℝ} {x y : X}
    (hrs : r ≤ s) (h : linked d r x y) : linked d s x y :=
  path_map (e := d) id (fun _ _ ha => ha.trans hrs) h

/-!
**Bottleneck inequality.** A path from $`x` to $`y` at $`r` and a path from $`y` to $`z` at $`s` give a path from $`x` to $`z` at $`\max(r,s)`. Enlarge the two paths to this common scale, then concatenate them. Thus the scale cost of concatenation is governed by the largest step.
-/

theorem bottleneck {d : X → X → ℝ} {r s : ℝ} {x y z : X}
    (h : linked d r x y) (k : linked d s y z) :
    linked d (max r s) x z :=
  join_paths (later (le_max_left _ _) h) (later (le_max_right _ _) k)

/-!
**Path stability.** Under expansion budget $`\delta`, a path at $`r` maps to a path at $`r+\delta`. For every step use the inequality for $`f` and add $`\delta` to the step bound. The mapping lemma transports the full chain. There is no accumulation of error with the number of edges because the same target threshold works for all steps.
-/

theorem path_stability {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {δ r : ℝ} {x y : X} (hf : expands d e f δ) (h : linked d r x y) :
    linked e (r + δ) (f x) (f y) :=
  path_map f (fun a b ha => (hf a b).trans (add_le_add ha le_rfl)) h

/-!
## Positive and negative certificates

To certify connectivity one can supply a chain. To rule it out one can label all vertices by colors from an arbitrary type. The label must agree across every allowed ordered comparison.

**Cut lemma.** If $`d(a,b)\le r` implies $`c(a)=c(b)` for every ordered pair, then $`x\sim_r y` implies $`c(x)=c(y)`.

**Proof.** Induct on the path. At a stationary path use reflexivity. For the final edge use the color equality for its witnessed orientation, reversing that equality when necessary. Compose it with equality along the prefix. Thus two endpoints of different colors cannot be linked.
-/

theorem cut_certificate {d : X → X → ℝ} {r : ℝ} {x y : X}
    (color : X → Y) (h : ∀ a b, d a b ≤ r → color a = color b)
    (k : linked d r x y) : color x = color y := by
  induction k with
  | refl => rfl
  | tail _ hk ih =>
    rcases hk with h₁ | h₂
    · exact ih.trans (h _ _ h₁)
    · exact ih.trans (h _ _ h₂).symm

/-!
**Solved problem.** Find a path certificate on the real line at threshold one whose endpoints fail the direct distance test.

**Solution.** Use the successive vertices zero, one and two. Each step has absolute difference one. The concatenation lemma proves connectivity, while the absolute endpoint difference is two. This is a precise instance of chaining in single linkage.
-/

theorem chain_example :
    linked (fun a b : ℝ => |a - b|) 1 0 2 ∧ ¬ |(0 : ℝ) - 2| ≤ 1 := by
  constructor
  · exact join_paths (y := (1 : ℝ)) (direct (by norm_num)) (direct (by norm_num))
  · norm_num

/-!
# 4. The persistence object in degree zero

## What should a component be called?

An implementation of a clustering algorithm often stores a representative for each component. Representatives can change when rows are reordered, even if the partition remains fixed. For mathematical comparisons we want an object whose equality is exactly agreement of components.

The stationary path, reversal and concatenation results make the path relation an equivalence relation. In Lean a set together with an equivalence relation is recorded as a setoid. We give the three proofs in the order reflexivity, symmetry and transitivity.
-/

def pathSetoid (d : X → X → ℝ) (r : ℝ) : Setoid X where
  r := linked d r
  iseqv := ⟨stay d r, fun h => reverse h, fun h k => join_paths h k⟩

/-!
Define $`P_d(r)` as the quotient of $`X` by this relation. A point of $`P_d(r)` is a component. The notation $`[x]_r` means the class containing $`x`. This is a set-valued persistence object. We retain the individual components and the maps between them. No field of coefficients or construction of a chain complex enters its definition.
-/

def components (d : X → X → ℝ) (r : ℝ) :=
  Quotient (pathSetoid d r)

def label (d : X → X → ℝ) (r : ℝ) (x : X) : components d r :=
  Quotient.mk (pathSetoid d r) x

/-!
**Class equality.** One has $`[x]_r=[y]_r` if and only if $`x\sim_r y`. The forward direction uses exactness of the quotient relation. The backward direction uses the rule identifying equivalent representatives. This bridge allows subsequent equalities of components to be proved by constructing ordinary paths.
-/

theorem label_iff {d : X → X → ℝ} {r : ℝ} {x y : X} :
    label d r x = label d r y ↔ linked d r x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-!
## The maps remember which components merge

For $`r\le s`, define $`m_{r,s}:P_d(r)\to P_d(s)` by $`m_{r,s}([x]_r)=[x]_s`. This definition must give the same answer if the input is presented by another vertex of the same component. The persistence lemma proves precisely the required implication $`x\sim_r y\Rightarrow x\sim_s y`.
-/

def merge (d : X → X → ℝ) {r s : ℝ} (hrs : r ≤ s) :
    components d r → components d s :=
  Quotient.map id (fun _ _ h => later hrs h)

/-!
**Identity law.** The map from a scale to itself fixes every component. By quotient induction write the component as $`[x]_r`. The map leaves its representative unchanged, so the two classes are definitionally equal.
-/

theorem merge_identity (d : X → X → ℝ) (r : ℝ) (c : components d r) :
    merge d (le_refl r) c = c := by
  refine Quotient.inductionOn c ?_
  intro x
  rfl

/-!
**Composition law.** For $`r\le s\le t`, merging first to $`s` and then to $`t` gives the same answer as merging directly to $`t`. Choose a representative $`x` of the input by quotient induction. Both procedures end at $`[x]_t`. The two laws together specify a coherent diagram over the ordered scale parameter.
-/

theorem merge_comp (d : X → X → ℝ) {r s t : ℝ} (h : r ≤ s) (k : s ≤ t)
    (c : components d r) :
    merge d k (merge d h c) = merge d (h.trans k) c := by
  refine Quotient.inductionOn c ?_
  intro x
  rfl

/-!
**Surjectivity.** Every merge map is onto. Given a class at $`s`, write it as $`[x]_s` and choose $`[x]_r` as its preimage. The fixed vertex set is essential to this argument. A filtration with new vertices arriving at later scales requires a different analysis.
-/

theorem merge_onto (d : X → X → ℝ) {r s : ℝ} (h : r ≤ s) :
    Function.Surjective (merge d h) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  exact ⟨label d r x, rfl⟩

/-!
**Component counts.** If the two component sets are finite, their cardinalities satisfy

$$`|P_d(s)|\le |P_d(r)|\qquad(r\le s).`

Apply the finite cardinality inequality for the surjection just obtained. The formal theorem asks for finite structures on the component sets themselves. It can therefore be used even when the underlying set of vertices has not been enumerated.
-/

theorem count_falls (d : X → X → ℝ) {r s : ℝ} (h : r ≤ s)
    [Fintype (components d r)] [Fintype (components d s)] :
    Fintype.card (components d s) ≤ Fintype.card (components d r) :=
  Fintype.card_le_of_surjective (merge d h) (merge_onto d h)

/-!
**Solved problem.** Why is an equality of component counts at two isolated scales a weaker input than a description of the merge map?

**Solution.** The count has no argument accepting a component. The merge map accepts a particular class $`[x]_r` and returns $`[x]_s`, recording the fate of that component. Its composition law can be used to track the same component through any intermediate scale. When an analysis needs to follow a specified site, the representative formula supplies exactly the missing operation.

# 5. Comparing two persistence diagrams of sets

## A map of shifted scale

We use the term diagram here for a family of sets with structure maps. A persistence diagram drawn as a collection of birth and death points will enter later as a different object.

Let $`f` have expansion budget $`\delta`. At every scale it induces a map

$$`F_r:P_d(r)\longrightarrow P_e(r+\delta),\qquad [x]_r\longmapsto[f(x)]_{r+\delta}.`

Path stability supplies the proof of well-definedness required by the quotient map. Representatives linked at scale $`r` have linked images at the shifted scale.
-/

def shift {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {δ : ℝ} (hf : expands d e f δ) (r : ℝ) :
    components d r → components e (r + δ) :=
  Quotient.map f (fun _ _ h => path_stability hf h)

/-!
**Naturality.** For $`r\le s` the following two operations agree. One can first change data sets at $`r` and then merge from $`r+\delta` to $`s+\delta`, or first merge to $`s` and then change data sets there.

**Proof.** Represent an arbitrary input by $`x`. Both operations return the class of $`f(x)` at $`s+\delta`. This representative argument proves equality of outputs for every input. It is the commutative square required of a map between the diagrams.
-/

theorem shift_natural {d : X → X → ℝ} {e : Y → Y → ℝ} {f : X → Y}
    {δ r s : ℝ} (hf : expands d e f δ) (h : r ≤ s) (c : components d r) :
    merge e (add_le_add h le_rfl) (shift hf r c) = shift hf s (merge d h c) := by
  refine Quotient.inductionOn c ?_
  intro x
  rfl

/-!
## A round trip with unequal budgets

Suppose $`g:Y\to X` has expansion budget $`\varepsilon`. Assume $`r\le r+\delta+\varepsilon` and that every point $`x` has a direct comparison

$$`d(g(f(x)),x)\le r+\delta+\varepsilon.`

**Round-trip theorem.** The composite $`G_{r+\delta}F_r` equals the ordinary merge from $`r` to $`r+\delta+\varepsilon`.

**Proof.** On a representative $`x` the composite produces the class of $`g(f(x))`. The merge produces the class of $`x`. The given comparison is a one-edge path at the common target scale, and class equality follows. This argument works even if the returned vertex differs from the original vertex.
-/

theorem roundtrip {d : X → X → ℝ} {e : Y → Y → ℝ}
    {f : X → Y} {g : Y → X} {δ ε r : ℝ}
    (hf : expands d e f δ) (hg : expands e d g ε)
    (hr : r ≤ r + δ + ε) (hgf : ∀ x, d (g (f x)) x ≤ r + δ + ε)
    (c : components d r) :
    shift hg (r + δ) (shift hf r c) = merge d hr c := by
  refine Quotient.inductionOn c ?_
  intro x
  exact label_iff.mpr (direct (hgf x))

/-!
## How much of the target is reached?

**Shifted surjection.** Suppose every $`y\in Y` admits a point $`x` with $`e(f(x),y)\le r+\delta`. Then $`F_r` is onto.

**Proof.** Pick a representative $`y` of the target class and the associated point $`x`. The class of $`x` maps to the class of $`f(x)`, which agrees with the given class by the single-edge criterion. Thus an approximate covering of the target vertices gives exact surjectivity at the level of components.
-/

theorem shift_onto {d : X → X → ℝ} {e : Y → Y → ℝ}
    {f : X → Y} {δ r : ℝ} (hf : expands d e f δ)
    (dense : ∀ y, ∃ x, e (f x) y ≤ r + δ) :
    Function.Surjective (shift hf r) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro y
  obtain ⟨x, hx⟩ := dense y
  exact ⟨label d r x, label_iff.mpr (direct hx)⟩

/-!
**Count comparison.** With finite component sets the same covering condition implies $`|P_e(r+\delta)|\le|P_d(r)|`. Apply the finite cardinality bound to the shifted surjection. The shifted scale on the left is important. It is where the covering edges are known to exist.
-/

theorem shifted_count {d : X → X → ℝ} {e : Y → Y → ℝ}
    {f : X → Y} {δ r : ℝ} (hf : expands d e f δ)
    (dense : ∀ y, ∃ x, e (f x) y ≤ r + δ)
    [Fintype (components d r)] [Fintype (components e (r + δ))] :
    Fintype.card (components e (r + δ)) ≤ Fintype.card (components d r) :=
  Fintype.card_le_of_surjective (shift hf r) (shift_onto hf dense)

/-!
**Solved design problem.** A registration algorithm provides approximate inverse maps. Which errors must a review distinguish?

**Solution.** The expansion errors control whether each individual shifted map exists. The return errors compare the compositions with the ordinary merges. A covering error can independently certify surjectivity of one shifted map. A bound on any one of these tasks should be fed into its corresponding theorem. For example, the shifted surjection proof uses one nearby preimage for each target point, with no need to map all pairs of target points back to the source.

# 6. Correspondences and interleaving

## A relation in place of a registration

A resampled data set need not have the same number of points as the original. A correspondence is a relation $`R\subseteq X\times Y` for which every point on each side participates in at least one pair. Its distortion is bounded by $`\delta` when for every two pairs $`(x,y),(x',y')` of the relation,

$$`e(y,y')\le d(x,x')+\delta,\qquad d(x,x')\le e(y,y')+\delta.`

These inequalities compare even those pairs of matches that share a coordinate. Precisely such pairs will control the round trips. The Lean predicate below contains the inequalities. The two coverage conditions are explicit arguments of the selection theorem.
-/

def distortion (d : X → X → ℝ) (e : Y → Y → ℝ) (R : X → Y → Prop)
    (δ : ℝ) : Prop :=
  ∀ x y x' y', R x y → R x' y' →
    e y y' ≤ d x x' + δ ∧ d x x' ≤ e y y' + δ

/-!
## Selecting maps in both directions

**Selection theorem.** Suppose both dissimilarities vanish on the diagonal and $`R` is a correspondence of distortion at most $`\delta`. There exist maps $`f:X\to Y` and $`g:Y\to X`, each with expansion budget $`\delta`, for which

$$`d(gf(x),x)\le\delta,\qquad e(fg(y),y)\le\delta.`

**Proof.** For each $`x` choose $`f(x)` related to it. For each $`y` independently choose $`g(y)` related to it. Apply the first distortion inequality to $`(a,f(a))` and $`(b,f(b))` to get the expansion of $`f`. Apply the other inequality to $`(g(a),a)` and $`(g(b),b)` for $`g`.

Now compare $`(g(f(x)),f(x))` to $`(x,f(x))`. The second coordinates agree, so their dissimilarity vanishes. The remaining inequality gives the return bound on $`X`. Likewise $`(g(y),f(g(y)))` and $`(g(y),y)` have equal first coordinates, giving the return bound on $`Y`. No consistency requirement was placed on the two choices.
-/

theorem select_maps {d : X → X → ℝ} {e : Y → Y → ℝ} {R : X → Y → Prop}
    {δ : ℝ} (h : distortion d e R δ) (hd : ∀ x, d x x = 0)
    (he : ∀ y, e y y = 0) (left : ∀ x, ∃ y, R x y)
    (right : ∀ y, ∃ x, R x y) :
    ∃ f : X → Y, ∃ g : Y → X, expands d e f δ ∧ expands e d g δ ∧
      (∀ x, d (g (f x)) x ≤ δ) ∧ (∀ y, e (f (g y)) y ≤ δ) := by
  choose f hf using left
  choose g hg using right
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · exact fun a b => (h _ _ _ _ (hf a) (hf b)).1
  · exact fun a b => (h _ _ _ _ (hg a) (hg b)).2
  · intro x
    simpa only [he, zero_add] using (h _ _ _ _ (hg (f x)) (hf x)).2
  · intro y
    simpa only [hd, zero_add] using (h _ _ _ _ (hf (g y)) (hg y)).1

/-!
## Interleaving the component diagrams

A $`\delta`-interleaving over nonnegative scales consists of natural families $`F_r` and $`G_r` shifted by $`\delta` in opposite directions such that both round trips agree with the ordinary structure maps to scale $`r+2\delta`. In particular, this asks for identities of maps across scales. Comparing just the number of components at each scale leaves out those identities.

**Stability theorem.** A correspondence as above with $`\delta\ge0` yields a $`\delta`-interleaving of the component diagrams over all nonnegative scales.

**Proof.** Select $`f` and $`g` once for the whole scale range. The shifted maps arise from their expansion bounds. Their naturality follows from the previously proved square. Fix $`r\ge0`. The inequalities $`r\le r+\delta+\delta` and $`\delta\le r+\delta+\delta` hold by nonnegativity. The two return bounds from the selection theorem are therefore strong enough for the round-trip theorem in both directions. Apply that theorem first to $`f,g` and then to $`g,f`.

The Lean conclusion quantifies over a single pair of maps before quantifying over the scales. The order of quantifiers ensures that the same registration is used throughout the diagram.
-/

theorem interleave {d : X → X → ℝ} {e : Y → Y → ℝ} {R : X → Y → Prop}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : distortion d e R δ) (hd : ∀ x, d x x = 0)
    (he : ∀ y, e y y = 0) (left : ∀ x, ∃ y, R x y)
    (right : ∀ y, ∃ x, R x y) :
    ∃ (f : X → Y) (g : Y → X) (hf : expands d e f δ) (hg : expands e d g δ),
      ∀ r : ℝ, 0 ≤ r →
      (∀ c : components d r, shift hg (r + δ) (shift hf r c) =
        merge d (show r ≤ r + δ + δ by linarith) c) ∧
      (∀ c : components e r, shift hf (r + δ) (shift hg r c) =
        merge e (show r ≤ r + δ + δ by linarith) c) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := select_maps h hd he left right
  refine ⟨f, g, hf, hg, ?_⟩
  intro r hr
  constructor
  · exact roundtrip hf hg (by linarith) (fun x => by linarith [hgf x])
  · exact roundtrip hg hf (by linarith) (fun y => by linarith [hfg y])

/-!
## Does the arbitrary selection survive?

**Theorem.** If $`f` and $`g` both select partners from the same relation from $`X` to $`Y`, and both shifts are defined with budget $`\delta`, their induced maps coincide at every $`r\ge0` whenever the source diagonal vanishes and distortion is bounded by $`\delta`.

**Proof.** By function extensionality fix a component, and by quotient induction fix its representative $`x`. Compare the pairs $`(x,f(x))` and $`(x,g(x))`. Distortion gives $`e(f(x),g(x))\le d(x,x)+\delta=\delta`. Since $`\delta\le r+\delta`, the representatives define the same target class. Equality has been shown at every input.
-/

theorem choice_independent {d : X → X → ℝ} {e : Y → Y → ℝ}
    {R : X → Y → Prop} {δ r : ℝ} (hr : 0 ≤ r) (h : distortion d e R δ)
    (hd : ∀ x, d x x = 0) {f g : X → Y}
    (hf : expands d e f δ) (hg : expands d e g δ)
    (hfR : ∀ x, R x (f x)) (hgR : ∀ x, R x (g x)) :
    shift hf r = shift hg r := by
  funext c
  refine Quotient.inductionOn c ?_
  intro x
  apply label_iff.mpr
  apply direct
  have hh := (h _ _ _ _ (hfR x) (hgR x)).1
  rw [hd] at hh
  linarith

/-!
**Solved problem.** A large correspondence has several equally acceptable matches for many sites. Should an implementation enumerate every possible selection to check whether its component map is stable?

**Solution.** Once the distortion inequalities and coverage have been certified for the whole relation, the selection independence theorem applies to any two choices from it. A single selection suffices for the induced component map at each allowed scale. The conclusion concerns the fixed relation. Replacing that relation by another one can change the available comparisons.

For the broader program of comparing geometric complexes through persistence, see Chazal, de Silva and Oudot, *Persistence stability for geometric complexes*. The development here gives a direct set-level proof for components. Higher homology and general stability of persistence diagrams require additional arguments.

# 7. A calculus of matched intervals

## A second input format

We next start from a finite collection of intervals. This is a new input assumption. We do not infer a barcode decomposition from the component diagrams just studied. The aim is to understand what a proposed matching of intervals certifies, including the consequences for statistics computed from the matched endpoints.

Write $`B_i=(b_i,d_i)` for a birth and death pair, encoding the half-open interval $`[b_i,d_i)`. Ordinary bars satisfy $`b_i<d_i`. We also allow $`b_i=d_i` as a diagonal placeholder. A finite index set $`I` retains multiplicity, so two positions may carry equal endpoints. All endpoints are real here. An essential class with infinite death would need a separate convention.

For $`s\le t`, a bar spans the query window if $`b_i\le s` and $`t<d_i`. Define the window rank $`\rho_B(s,t)` to be the number of bars satisfying these comparisons. The strict right endpoint ensures that a bar dying at $`t` is already absent at the queried time.
-/

def lives (B : ℝ × ℝ) (s t : ℝ) : Prop := B.1 ≤ s ∧ t < B.2

noncomputable def rankCount [Fintype I] (B : I → ℝ × ℝ) (s t : ℝ) : ℕ :=
  (univ.filter fun i => (B i).1 ≤ s ∧ t < (B i).2).card

/-!
**Restriction.** If $`r\le s\le t\le u` then $`\rho_B(r,u)\le\rho_B(s,t)`.

**Proof.** A bar born by $`r` is born by $`s`. A bar dying strictly after $`u` dies strictly after $`t`. Hence the first filtered set of indices is contained in the second. Take cardinalities. The algebraic implication holds without using the middle comparison $`s\le t`, which is supplied by the window interpretation.
-/

theorem rank_restrict [Fintype I] (B : I → ℝ × ℝ) {r s t u : ℝ}
    (hrs : r ≤ s) (htu : t ≤ u) : rankCount B r u ≤ rankCount B s t := by
  apply card_le_card
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, hi₁.trans hrs, htu.trans_lt hi₂⟩

/-!
## Endpoint errors and short bars

Assume a matching has been expressed by giving two families a common index set, inserting diagonal placeholders when necessary. A pair $`B=(b,d)` and $`C=(b',d')` is $`\delta`-close if each endpoint differs from its partner by at most $`\delta`. The formal definition writes the four directional inequalities explicitly.
-/

def closeBar (B C : ℝ × ℝ) (δ : ℝ) : Prop :=
  B.1 ≤ C.1 + δ ∧ C.1 ≤ B.1 + δ ∧
  B.2 ≤ C.2 + δ ∧ C.2 ≤ B.2 + δ

/-!
Closeness is symmetric. Exchange the first two inequalities and then the last two. This simple rearrangement will give both directions of the landscape comparison.
-/

theorem close_reverse {B C : ℝ × ℝ} {δ : ℝ} (h : closeBar B C δ) :
    closeBar C B δ :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-!
**Length estimate.** For a matched pair,

$$`d-b\le d'-b'+2\delta.`

**Proof.** Use $`d\le d'+\delta` and $`b'\le b+\delta`. Subtract the lower bound on $`b` from the upper bound on $`d`. The two endpoint errors add because a bar can both start earlier and end later.
-/

theorem length_loss {B C : ℝ × ℝ} {δ : ℝ} (h : closeBar B C δ) :
    B.2 - B.1 ≤ C.2 - C.1 + 2 * δ := by
  linarith [h.2.1, h.2.2.1]

/-!
**Diagonal criterion.** A bar with $`b\le d` admits a partner $`(m,m)` at tolerance $`\delta` exactly when $`d-b\le2\delta`.

**Necessity.** Apply the length estimate to a partner of zero length and simplify.
-/

theorem diagonal_limit {B : ℝ × ℝ} {m δ : ℝ} (h : closeBar B (m,m) δ) :
    B.2 - B.1 ≤ 2 * δ := by
  simpa using length_loss h

/-!
**Sufficiency.** Choose $`m=(b+d)/2`. The distances to both endpoints are $`(d-b)/2`, at most $`\delta`. More explicitly, $`b\le m\le d` and the assumed length bound gives $`m\le b+\delta` and $`d\le m+\delta`. These comparisons supply all four inequalities. The construction covers a bar of length exactly $`2\delta`.
-/

theorem diagonal_match {B : ℝ × ℝ} {δ : ℝ} (hb : B.1 ≤ B.2)
    (hl : B.2 - B.1 ≤ 2 * δ) :
    ∃ m, closeBar B (m,m) δ := by
  use (B.1 + B.2) / 2
  unfold closeBar
  dsimp
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-!
**Solved problem.** A cleaning rule deletes very short bars before attempting a match. What proof obligation should accompany each deletion at tolerance $`\delta`?

**Solution.** Store the midpoint as the proposed diagonal partner and verify the length inequality. The diagonal criterion supplies a complete certificate in either direction. A deleted bar with length strictly greater than $`2\delta` cannot be justified by any diagonal partner at this tolerance. The criterion says nothing about whether matching to another genuine bar would have been preferable.

## Erosion of a query window

**Survival lemma.** If $`B` and $`C` are $`\delta`-close and $`B` spans the enlarged query $`[s-\delta,t+\delta]`, then $`C` spans $`[s,t]`.

**Proof.** The partner's birth is at most $`b+\delta\le s`. For its death use $`t+\delta<d\le d'+\delta`, so $`t<d'`. The strict inequality at death has survived the error estimate.
-/

theorem survive {B C : ℝ × ℝ} {s t δ : ℝ}
    (h : closeBar B C δ) (hl : lives B (s - δ) (t + δ)) :
    lives C s t := by
  constructor
  · linarith [h.2.1, hl.1]
  · linarith [h.2.2.1, hl.2]

/-!
**Rank bound.** Given the common indexing and the endpoint inequalities at every index,

$$`\rho_B(s-\delta,t+\delta)\le\rho_C(s,t).`

Apply the survival lemma separately to every index in the first filtered set. Each belongs to the second filtered set at that same index, so cardinality is monotone. Reversing the pairs by symmetry yields the corresponding comparison with the roles exchanged.
-/

theorem erosion [Fintype I] (B C : I → ℝ × ℝ) {δ : ℝ}
    (h : ∀ i, closeBar (B i) (C i) δ) (s t : ℝ) :
    rankCount B (s - δ) (t + δ) ≤ rankCount C s t := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, survive (h i) (mem_filter.mp hi).2⟩

/-!
This explains why a window can be more robust than a point query at an endpoint. The estimate charges a margin on each side. It cannot guarantee equality of ranks at the original pair of scales.

# 8. Landscapes and sampling error

## Tents built from one bar

For an interval $`B=(b,d)` define the tent function

$$`T_B(t)=\max(0,\min(t-b,d-t)).`

The smaller distance to the endpoints is the radius available before leaving the interval, clipped at zero outside. The tent is a continuous summary of endpoint locations in which a diagonal placeholder contributes zero. Our proofs use only its defining order operations.
-/

noncomputable def tent (B : ℝ × ℝ) (t : ℝ) : ℝ :=
  max 0 (min (t - B.1) (B.2 - t))

/-!
Nonnegativity follows directly from the outer maximum, which includes zero.
-/

theorem tent_above (B : ℝ × ℝ) (t : ℝ) : 0 ≤ tent B t :=
  le_max_left _ _

/-!
**Height criterion.** For $`h>0`, one has $`h\le T_B(t)` exactly when $`b\le t-h` and $`t+h\le d`.

**Proof.** A positive lower bound cannot be supplied by the zero branch of the maximum. It must therefore hold for the minimum, meaning that both $`h\le t-b` and $`h\le d-t` hold. Rearranging gives the stated pair of inequalities. Each step is reversible. Notice the weak inequality at the right endpoint. Tent height is an endpoint-distance calculation, distinct from the earlier half-open membership test.
-/

theorem tent_height {B : ℝ × ℝ} {t h : ℝ} (hh : 0 < h) :
    h ≤ tent B t ↔ B.1 ≤ t - h ∧ t + h ≤ B.2 := by
  unfold tent
  rw [le_max_iff, or_iff_right (not_le.mpr hh), le_min_iff]
  constructor
  · rintro ⟨ha, hb⟩
    constructor <;> linarith
  · rintro ⟨ha, hb⟩
    constructor <;> linarith

/-!
**Matched tent estimate.** For $`\delta\ge0` and $`\delta`-close bars,

$$`T_B(t)\le T_C(t)+\delta.`

**Proof.** The birth comparison gives $`t-b\le t-b'+\delta`. The death comparison gives $`d-t\le d'-t+\delta`. The smaller of the two left branches is bounded by each shifted right branch, so it is at most their minimum. Adding a common scalar commutes with taking the minimum. The zero branch also lies below the desired bound because both $`T_C(t)` and $`\delta` are nonnegative. Take the maximum of the two left branches.
-/

theorem tent_bound {B C : ℝ × ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (h : closeBar B C δ) (t : ℝ) :
    tent B t ≤ tent C t + δ := by
  unfold tent
  apply max_le
  · exact add_nonneg (le_max_left _ _) hd
  · apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
    rw [min_add]
    apply le_min
    · linarith [min_le_left (t - B.1) (B.2 - t), h.2.1]
    · linarith [min_le_right (t - B.1) (B.2 - t), h.2.2.1]


variable {J : Type*} [Fintype J] [Nonempty J]

/-!
## Selecting a landscape layer without sorting

Choose a nonempty finite type $`J` of size $`k` that embeds into the bar index set $`I`. An injection $`f:J\hookrightarrow I` selects $`k` distinct bar positions. At time $`t`, its floor is the smallest tent height among those positions. Define the $`k`th persistence landscape as the greatest such floor over all injections,

$$`\lambda_{B,k}(t)=\max_{f:J\hookrightarrow I}\min_{j\in J} T_{B_{f(j)}}(t).`

This is a max-min definition of the order statistic. It makes the effect of ties transparent because positions are distinct even when heights coincide. We assume the family of injections is finite and nonempty. Layers beyond the number of available bars are outside this representation. The code uses the nonempty finite infimum and supremum operations on linear orders.
-/

noncomputable def floorHeight (B : I → ℝ × ℝ) (f : J ↪ I) (t : ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun j => tent (B (f j)) t)

noncomputable def landscape (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B : I → ℝ × ℝ) (t : ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun f : J ↪ I => floorHeight B f t)

/-!
**Transfer through a floor.** Suppose $`T_{B_i}(t)\le T_{C_i}(u)+\eta` at each matched index. The floor of any selection at $`t` is at most the floor of the same selection at $`u` in the other family, plus $`\eta`.

**Proof.** Subtract $`\eta` from the first floor. For each $`j\in J` the first floor is at most the height at $`f(j)`. The given comparison therefore bounds the shifted floor by the second height at that same position. It is below every selected height, hence below their infimum. Add $`\eta` back.
-/

theorem floor_transfer (B C : I → ℝ × ℝ) (f : J ↪ I)
    {t u δ : ℝ} (h : ∀ i, tent (B i) t ≤ tent (C i) u + δ) :
    floorHeight B f t ≤ floorHeight C f u + δ := by
  rw [← sub_le_iff_le_add]
  apply le_inf'
  intro j hj
  rw [sub_le_iff_le_add]
  exact (inf'_le (fun k => tent (B (f k)) t) hj).trans (h (f j))

/-!
**Transfer through the landscape.** Under the same hypotheses,

$$`\lambda_{B,k}(t)\le\lambda_{C,k}(u)+\eta.`

**Proof.** Fix a selection in the first family and apply the floor estimate. The corresponding floor in the second family is at most the supremum over all its selections. This yields one common upper bound on every first floor. Take their supremum. No maximizer had to be aligned across the two families.
-/

theorem landscape_transfer (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B C : I → ℝ × ℝ)
    {t u δ : ℝ} (h : ∀ i, tent (B i) t ≤ tent (C i) u + δ) :
    landscape J B t ≤ landscape J C u + δ := by
  apply sup'_le
  intro f hf
  exact (floor_transfer B C f h).trans
    (add_le_add (le_sup' (fun g => floorHeight C g u) hf) le_rfl)

/-!
## Simultaneous control at every layer

**Stability theorem.** If all matched bars are $`\delta`-close with $`\delta\ge0`, then for every admissible layer and every time,

$$`|\lambda_{B,k}(t)-\lambda_{C,k}(t)|\le\delta.`

**Proof.** Apply landscape transfer with $`u=t` and the matched tent estimate. Exchange the families using symmetry of endpoint closeness and apply the same transfer. Together the two upper bounds are exactly the two inequalities defining the absolute-value estimate. The argument is uniform in the layer size because the floor and maximum steps both preserve the same additive budget.
-/

theorem landscape_stable (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B C : I → ℝ × ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i, closeBar (B i) (C i) δ) (t : ℝ) :
    |landscape J B t - landscape J C t| ≤ δ := by
  rw [abs_le]
  constructor
  · linarith [landscape_transfer J C B
      (fun i => tent_bound hd (close_reverse (h i)) t)]
  · linarith [landscape_transfer J B C (fun i => tent_bound hd (h i) t)]

/-!
**Time displacement.** For one bar and two times,

$$`T_B(t)\le T_B(u)+|t-u|.`

**Proof.** The rising branch changes by $`t-u` and the falling branch by its negative. Each change is at most $`|t-u|`. Take the minimum as in the matched tent proof. The zero branch is harmless because the shifted right side is nonnegative. This gives a direct estimate without differentiating at the corners.
-/

theorem tent_time (B : ℝ × ℝ) (t u : ℝ) :
    tent B t ≤ tent B u + |t - u| := by
  unfold tent
  apply max_le
  · exact add_nonneg (le_max_left _ _) (abs_nonneg _)
  · apply le_trans _ (add_le_add (le_max_right _ _) le_rfl)
    rw [min_add]
    apply le_min
    · linarith [min_le_left (t - B.1) (B.2 - t), le_abs_self (t - u)]
    · linarith [min_le_right (t - B.1) (B.2 - t), neg_le_abs (t - u)]

/-!
**Sampling theorem.** If the matched endpoint error is at most $`\delta`, the error comparing the first landscape at $`t` to the second at a stored grid time $`u` is bounded by

$$`|\lambda_{B,k}(t)-\lambda_{C,k}(u)|\le\delta+|t-u|.`

**Proof.** Apply the matched landscape theorem at $`t`. Within the second family apply transfer to the time-displacement estimate in both time directions. Since $`|u-t|=|t-u|`, these bounds control both signs of the temporal change. Add the appropriate directional inequalities and combine the two signs into the displayed absolute-value bound.
-/

theorem sample_bound (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B C : I → ℝ × ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ i, closeBar (B i) (C i) δ) (t u : ℝ) :
    |landscape J B t - landscape J C u| ≤ δ + |t - u| := by
  have h1 := landscape_stable J B C hd h t
  have h2 := landscape_transfer J C C (fun i => tent_time (C i) t u)
  have h3 := landscape_transfer J C C (fun i => tent_time (C i) u t)
  rw [abs_sub_comm u t] at h3
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

/-!
## Reading a numerical comparison

**Solved problem.** A comparison pipeline has a certified endpoint tolerance and reports only a grid of landscape values. What two quantities must it retain to interpret a difference at a query time?

**Solution.** Retain the tolerance of the actual matching and the displacement from the requested time to the stored time used. Their sum is the bound justified by the sampling theorem. If one quantity is missing, a bound on the other does not evaluate the full certificate. The theorem works for any selected grid node. It requires no claim that a nearest node was found.

Bubenik's *Statistical Topological Data Analysis using Persistence Landscapes* develops the statistical motivation for these summaries. The present argument bounds a deterministic error for a supplied matching. To turn it into an uncertainty statement about a sampled population one would need a probability model for the sample and a separate guarantee that a matching with the proposed tolerance exists. This distinction also separates the two substantial results of this development. The component interleaving starts from a relation between data sets, while the landscape bound starts from matched endpoints.

# 9. Comparing observations without fixing representatives

## Transporting a pair of annotated sites

A correspondence may record several plausible matches for each site. The selection theorem chooses just one. Suppose the analyst has annotated two particular pairs $`(x,y)` and $`(x',y')` in the correspondence. Can connectivity of the original sites tell us about those specific annotated partners even when the computer chose different representatives?

**Endpoint lemma.** Suppose both diagonals vanish and the correspondence has distortion bounded by $`\delta`. For $`r\ge0` a path at scale $`r` from $`x` to $`x'` gives a path at scale $`r+\delta` from $`y` to $`y'`.

**Proof.** Select a forward map whose graph is contained in the relation. The distortion estimate applied to two selected pairs gives its expansion bound. Mapping the path gives a chain from $`f(x)` to $`f(x')`. Compare the annotated and selected matches at each endpoint. The first coordinates coincide, so the cost of the connecting edge is bounded by $`0+\delta`. Both short edges fit at scale $`r+\delta`. Concatenate all three paths. Only the source diagonal and the forward coverage condition were needed.
-/

theorem annotated_path {d : X → X → ℝ} {e : Y → Y → ℝ}
    {R : X → Y → Prop} {δ r : ℝ} (hr : 0 ≤ r)
    (h : distortion d e R δ) (hd : ∀ x, d x x = 0)
    (left : ∀ x, ∃ y, R x y) {x x' : X} {y y' : Y}
    (ha : R x y) (hb : R x' y') (hp : linked d r x x') :
    linked e (r + δ) y y' := by
  choose f hf using left
  have hmap : expands d e f δ := fun a b => (h _ _ _ _ (hf a) (hf b)).1
  have hi := (h _ _ _ _ ha (hf x)).1
  have ho := (h _ _ _ _ (hf x') hb).1
  rw [hd] at hi ho
  exact join_paths (direct (hi.trans (add_le_add hr le_rfl)))
    (join_paths (path_stability hmap hp) (direct (ho.trans (add_le_add hr le_rfl))))

/-!
**Reverse direction.** The transposed relation has the same distortion bound. Swapping the coordinates exchanges the two inequalities. We can therefore apply the endpoint lemma with the two data sets interchanged.
-/

theorem transpose_distortion {d : X → X → ℝ} {e : Y → Y → ℝ}
    {R : X → Y → Prop} {δ : ℝ} (h : distortion d e R δ) :
    distortion e d (fun y x => R x y) δ := by
  intro y x y' x' ha hb
  exact (h x y x' y' ha hb).symm

/-!
## A bound on the merger scale

Assume the annotated sites in each data set have a first scale of connectivity. We record attainment separately from minimality by requiring that the pair is connected at the given scale and that every nonnegative scale connecting the pair is at least as large. This definition can be used with an independently certified output of a clustering program.
-/

def firstLink (d : X → X → ℝ) (x x' : X) (r : ℝ) : Prop :=
  0 ≤ r ∧ linked d r x x' ∧ ∀ t, 0 ≤ t → linked d t x x' → r ≤ t

/-!
**Stability of first links.** With nonnegative distortion bound $`\delta`, the first scales of two corresponding pairs differ by at most $`\delta`.

**Proof.** Transport a witnessing path at the first scale of the source. Minimality on the target bounds its first scale by the source scale plus the distortion. Transpose the relation and repeat. Combine the two inequalities in an absolute value. The hypotheses supply the first scales, so this statement requires no assumption that a general infimum over paths is attained.
-/

theorem first_link_stable {d : X → X → ℝ} {e : Y → Y → ℝ}
    {R : X → Y → Prop} {δ r s : ℝ} (hδ : 0 ≤ δ)
    (h : distortion d e R δ) (hd : ∀ x, d x x = 0) (he : ∀ y, e y y = 0)
    (left : ∀ x, ∃ y, R x y) (right : ∀ y, ∃ x, R x y)
    {x x' : X} {y y' : Y} (ha : R x y) (hb : R x' y')
    (hx : firstLink d x x' r) (hy : firstLink e y y' s) : |r - s| ≤ δ := by
  have hf := hy.2.2 _ (add_nonneg hx.1 hδ)
    (annotated_path hx.1 h hd left ha hb hx.2.1)
  have hg := hx.2.2 _ (add_nonneg hy.1 hδ)
    (annotated_path hy.1 (transpose_distortion h) he right ha hb hy.2.1)
  rw [abs_le]
  constructor <;> linarith

/-!
**Solved exercise.** Suppose three sites come with certified first scales for all three pairs. Prove the strong triangle inequality for those scales.

**Solution.** Concatenate the witness paths at the maximum of the first two scales by the bottleneck lemma. That maximum is nonnegative. The first scale for the third pair is at most the scale of the concatenated path, by minimality. The argument uses the graph construction alone, without a triangle inequality for the observations.
-/

theorem first_link_triangle {d : X → X → ℝ} {x y z : X} {r s u : ℝ}
    (hxy : firstLink d x y r) (hyz : firstLink d y z s)
    (hxz : firstLink d x z u) : u ≤ max r s :=
  hxz.2.2 _ (hxy.1.trans (le_max_left _ _)) (bottleneck hxy.2.1 hyz.2.1)

/-!
**A concrete merger certificate.** The sites zero and two on the real line were linked at scale one using the middle site. To claim that one is the first scale we must specify which sites are present. Use the three vertices with labels zero, one and two. For scales strictly less than one, every allowed comparison has identical endpoints. Taking the identity coloring in the cut lemma would then force zero and two to coincide. At scale one the two unit steps certify connectivity. The proof below uses a dissimilarity table that assigns one to neighboring labels, two to the endpoints and zero on the diagonal.
-/

def threeSites (a b : Fin 3) : ℕ :=
  if a = b then 0 else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 2 else 1

theorem three_site_merger :
    firstLink (fun a b => (threeSites a b : ℝ)) 0 2 1 := by
  refine ⟨zero_le_one, ?_, ?_⟩
  · exact join_paths (y := (1 : Fin 3))
      (direct (by norm_num [threeSites])) (direct (by norm_num [threeSites]))
  · intro t _ ht
    by_contra! h
    have hc : ∀ a b, (threeSites a b : ℝ) ≤ t → id a = id b := by
      intro a b hab
      change a = b
      by_contra hne
      simp only [threeSites, ite_eq_right hne] at hab
      split at hab <;> norm_num at hab <;> linarith
    have he : (0 : Fin 3) = 2 := cut_certificate id hc ht
    exact (by decide : (0 : Fin 3) ≠ 2) he

/-!
-/

/-!
## Attainment on a finite data set

The first-link theorem asks for a minimum. On a finite set this minimum can be computed by examining zero and the finitely many entries in the dissimilarity table. To justify that reduction one must first rule out a hidden change of connectivity between entries.

**Critical scale lemma.** If a nonnegative scale $`r` admits a path, some scale $`s` between zero and $`r` admits the same connection and is either zero or a table entry.

**Proof.** Induct on the path. For the stationary path take zero. For the final edge, the induction hypothesis provides a scale $`s` at which the prefix works. If the last comparison is already bounded by $`s`, append its edge at that scale. Otherwise use its actual value. This larger value is nonnegative, is at most $`r`, and permits both the prefix and the final edge. The two possible orientations of the comparison are handled separately.
-/

theorem critical_scale {d : X → X → ℝ} {x y : X} {r : ℝ}
    (hr : 0 ≤ r) (h : linked d r x y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧ linked d s x y ∧
      (s = 0 ∨ ∃ a b, d a b = s) := by
  induction h with
  | refl => exact ⟨0, le_rfl, hr, stay _ _ _, Or.inl rfl⟩
  | @tail b c _ hedge ih =>
    obtain ⟨s, hs, hsr, hp, hcrit⟩ := ih
    rcases hedge with hbc | hcb
    · rcases le_total (d b c) s with hle | hle
      · exact ⟨s, hs, hsr, join_paths hp (direct hle), hcrit⟩
      · exact ⟨d b c, hs.trans hle, hbc, join_paths (later hle hp)
          (direct le_rfl), Or.inr ⟨b,c,rfl⟩⟩
    · rcases le_total (d c b) s with hle | hle
      · exact ⟨s, hs, hsr, join_paths hp (reverse (direct hle)), hcrit⟩
      · exact ⟨d c b, hs.trans hle, hcb, join_paths (later hle hp)
          (reverse (direct le_rfl)), Or.inr ⟨c,b,rfl⟩⟩

/-!
**Existence theorem.** Every pair in a finite real dissimilarity table has a first nonnegative link scale. Neither symmetry nor positivity of the table is required for the undirected edge convention used here.

**Proof.** Filter the finite candidate set to retain nonnegative scales connecting the two vertices. The direct edge at the maximum of zero and the corresponding table entry supplies a path. The critical scale lemma therefore gives a member of the filtered set. Choose a least member. For any competing nonnegative connection, the same lemma provides a candidate no larger than that competitor. Minimality among candidates proves minimality among all scales.
-/

theorem finite_first_link [Fintype X] (d : X → X → ℝ) (x y : X) :
    ∃ r, firstLink d x y r := by
  classical
  let C := insert (0 : ℝ) (univ.image (fun p : X × X => d p.1 p.2))
  let A := C.filter (fun r => 0 ≤ r ∧ linked d r x y)
  have lower : ∀ r, 0 ≤ r → linked d r x y → ∃ s ∈ A, s ≤ r := by
    intro r hr hp
    obtain ⟨s, hs, hsr, hpath, hc⟩ := critical_scale hr hp
    refine ⟨s, mem_filter.mpr ⟨?_, hs, hpath⟩, hsr⟩
    rcases hc with hzero | ⟨a,b,hab⟩
    · exact mem_insert.mpr (Or.inl hzero)
    · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨(a,b), mem_univ _, hab⟩))
  obtain ⟨s, hs, _⟩ := lower (max 0 (d x y)) (le_max_left _ _) (direct (le_max_right _ _))
  obtain ⟨r, hr, hmin⟩ := exists_min_image A id ⟨s, hs⟩
  obtain ⟨hr₀, hp⟩ := (mem_filter.mp hr).2
  refine ⟨r, hr₀, hp, ?_⟩
  intro t ht hpt
  obtain ⟨u, hu, hut⟩ := lower t ht hpt
  exact le_trans (hmin u hu) hut

/-!
**Uniqueness.** Two first scales are equal because each is bounded above by every feasible scale, in particular the other first scale.
-/

theorem first_link_unique {d : X → X → ℝ} {x y : X} {r s : ℝ}
    (hr : firstLink d x y r) (hs : firstLink d x y s) : r = s :=
  le_antisymm (hr.2.2 s hs.1 hs.2.1) (hs.2.2 r hr.1 hr.2.1)

/-!
## Order statistics and boundary values

The maximum over injections in Chapter 8 lets one read a landscape level as an existence statement. This interpretation makes it possible to audit a reported height by presenting actual indices of supporting bars.

**Layer criterion.** For $`h>0` the landscape at time $`t` reaches height $`h` exactly when there is a selection of distinct positions whose births are at most $`t-h` and whose deaths are at least $`t+h`.

**Proof.** A lower bound for a maximum over a nonempty finite family holds precisely when some member meets that bound. The selected member is a minimum over positions, so all of them must meet the bound. Apply the tent-height criterion to each position. Every implication is reversible, including at exact equality with the death endpoint.
-/

theorem landscape_witness (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B : I → ℝ × ℝ)
    {t h : ℝ} (hh : 0 < h) :
    h ≤ landscape J B t ↔ ∃ f : J ↪ I, ∀ j,
      (B (f j)).1 ≤ t - h ∧ t + h ≤ (B (f j)).2 := by
  simp only [landscape, le_sup'_iff, floorHeight, le_inf'_iff,
    mem_univ, true_and, forall_const, tent_height hh]

/-!
**Solved exercise.** Can a diagonal placeholder support a positive landscape height? Its tent vanishes identically. For a placeholder $`(m,m)`, either $`t\le m` and the rising branch is nonpositive, or $`m\le t` and the falling branch is nonpositive. In both cases the outer maximum is zero. Thus the placeholder fails every positive-height test.
-/

theorem diagonal_tent (m t : ℝ) : tent (m,m) t = 0 := by
  apply le_antisymm _ (tent_above _ _)
  apply max_le le_rfl
  rcases le_total t m with h | h
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr h)

/-!
**Time regularity.** Every admissible landscape layer is one-Lipschitz. Transfer the tent time bound through the landscape in both time directions, use symmetry of absolute differences and combine. In particular, the continuity assertion for individual tent functions does not require differentiability at an endpoint or at the peak.
-/

theorem landscape_lipschitz (J : Type*) [Fintype J] [Nonempty J]
    [Fintype (J ↪ I)] [Nonempty (J ↪ I)] (B : I → ℝ × ℝ) (t u : ℝ) :
    |landscape J B t - landscape J B u| ≤ |t - u| := by
  have h := landscape_transfer J B B (fun i => tent_time (B i) t u)
  have k := landscape_transfer J B B (fun i => tent_time (B i) u t)
  rw [abs_sub_comm u t] at k
  rw [abs_le]
  constructor <;> linarith

/-!

## Research seminar and further reading

For the passage to persistence modules read [The structure and stability of persistence modules](https://arxiv.org/abs/1207.3674). Record where the authors impose finiteness assumptions. Which of their statements would require more structure than an inclusion of sublevel sets?
-/

end TopologicalData
