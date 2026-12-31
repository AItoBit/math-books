import Std

namespace MathBooks.GraphTheoryEdition

/-!
# Graph Theory · An Undergraduate Lean 4 Edition

AItoBit Mathematics Series, December 2026. This original study edition
introduces walks, finite search and coloring through executable definitions
and checked proofs. It is an opening volume in development. It does not yet
cover the full undergraduate graph theory curriculum.

Topic reference: Duc-Tam Nguyen, *Math 3.0, Volume D3: Graph Theory*,
version 0.1.89 (2026), CC BY-NC-SA 4.0. This edition uses newly written
exposition, implementations and proofs and is distributed under
CC BY-NC-SA 4.0. License details are at
https://creativecommons.org/licenses/by-nc-sa/4.0/ .
-/

/-!
## 1. Walks and separation

A network can be described by a type of vertices and a relation indicating
which directed moves are allowed. A walk is a sequence of such moves.
Its length counts edges, so a walk of length zero stays at its starting
vertex. Repeated vertices are allowed.

For example, in the directed network a → b → c, the walk from a to c
has length two. If every allowed move from a marked vertex ends at a marked
vertex, a walk starting in the marked region can never leave it.
-/

inductive Walk {V : Type} (edge : V → V → Prop) : Nat → V → V → Prop
  | nil (x : V) : Walk edge 0 x x
  | cons {n : Nat} {x y z : V} : edge x y → Walk edge n y z → Walk edge (n + 1) x z

/-!
**G1.1. Concatenation.** Given a walk from x to y and a walk from y
to z, concatenate them. Induct on the first walk. The empty walk leaves
the second unchanged. A nonempty walk contributes its first edge and
recursively concatenates its remaining edges.
-/
theorem walk_append {V : Type} {edge : V → V → Prop}
    {n : Nat} {x y : V} (p : Walk edge n x y) :
    ∀ {m : Nat} {z : V}, Walk edge m y z → Walk edge (n + m) x z := by
  induction p with
  | nil x =>
    intro m z q
    simpa using q
  | @cons n x y z e p ih =>
    intro m w q
    have h := Walk.cons e (ih q)
    simpa [Nat.succ_add, Nat.add_assoc] using h

/-!
**G1.2. Closure along walks.** Assume a set S is closed under each
edge. Induction on the walk proves that membership in S propagates from
the start to the end. In the nonempty case the first edge supplies the
membership needed by the induction hypothesis.
-/
theorem walk_closed {V : Type} {edge : V → V → Prop}
    (S : V → Prop) (closed : ∀ {x y}, S x → edge x y → S y)
    {n : Nat} {x y : V} (p : Walk edge n x y) : S x → S y := by
  induction p with
  | nil x => exact fun hx => hx
  | cons e p ih => exact fun hx => ih (closed hx e)

/-!
**G1.3. Separation certificate.** If x belongs to a closed set S and
y does not, there is no walk from x to y. A hypothetical walk would
transport membership to y by G1.2, contradicting the certificate.

Exercise. Let the vertices be natural numbers and let an edge connect
numbers of equal parity. Show that no walk goes from an even number to
an odd one. Use the predicate that a vertex is even.
-/
theorem no_walk_across {V : Type} {edge : V → V → Prop}
    (S : V → Prop) (closed : ∀ {x y}, S x → edge x y → S y)
    {x y : V} (hx : S x) (hy : ¬ S y) :
    ¬ ∃ n, Walk edge n x y := by
  intro ⟨n, p⟩
  exact hy (walk_closed S closed p hx)

/-!
The exercise uses S x := x % 2 = 0. Equality of parities transports
membership across an edge. At the endpoint, oddness contradicts
membership. The next chapter turns an explicit vertex list into a
bounded search procedure.
-/

/-!
**G1.4. Reversing a walk.** In an undirected graph each edge can be
traversed in either direction. Reverse the tail first, then append the
reverse of the first edge. The length remains unchanged.
-/
theorem walk_reverse {V : Type} {edge : V → V → Prop}
    (sym : ∀ {x y}, edge x y → edge y x)
    {n : Nat} {x y : V} (p : Walk edge n x y) : Walk edge n y x := by
  induction p with
  | nil x => exact Walk.nil x
  | @cons n x y z e p ih =>
    exact walk_append ih (Walk.cons (sym e) (Walk.nil x))

def Reach {V : Type} (edge : V → V → Prop) (x y : V) : Prop :=
  ∃ n, Walk edge n x y

theorem reach_refl {V : Type} {edge : V → V → Prop} (x : V) :
    Reach edge x x := ⟨0, Walk.nil x⟩

theorem reach_trans {V : Type} {edge : V → V → Prop} {x y z : V}
    (p : Reach edge x y) (q : Reach edge y z) : Reach edge x z := by
  obtain ⟨n, pn⟩ := p
  obtain ⟨m, qm⟩ := q
  exact ⟨n + m, walk_append pn qm⟩

theorem reach_symm {V : Type} {edge : V → V → Prop}
    (sym : ∀ {x y}, edge x y → edge y x) {x y : V}
    (p : Reach edge x y) : Reach edge y x := by
  obtain ⟨n, pn⟩ := p
  exact ⟨n, walk_reverse sym pn⟩

/-!
These three results make reachability an equivalence relation for an
undirected graph. Its equivalence classes are the connected components.
A directed graph may fail symmetry, as the single edge 0 → 1 shows.

**G1.5. Edge-preserving maps.** If a function takes each edge of one
graph to an edge of another, it takes each walk to a walk of equal
length. Induct on the walk and apply the edge hypothesis at each step.
-/
theorem walk_map {V W : Type} {e : V → V → Prop} {f : W → W → Prop}
    (g : V → W) (pres : ∀ {x y}, e x y → f (g x) (g y))
    {n : Nat} {x y : V} (p : Walk e n x y) : Walk f n (g x) (g y) := by
  induction p with
  | nil x => exact Walk.nil _
  | cons h p ih => exact Walk.cons (pres h) ih

theorem parity_separates (x y : Nat) (hx : x % 2 = 0) (hy : y % 2 = 1) :
    ¬ ∃ n, Walk (fun a b : Nat => a % 2 = b % 2) n x y := by
  apply no_walk_across (fun a : Nat => a % 2 = 0) (x := x) (y := y)
  · intro a b ha hab
    omega
  · exact hx
  · omega

/-!
## 2. Bounded reachability

A search can try every outgoing edge when the vertex list is finite.
The fuel n limits the number of moves. The equality test handles a
zero-length walk at any stage. A successful recursive branch records
a first edge and searches with one fewer unit of fuel.

The search is deliberately simple. It can revisit vertices and may
repeat work. Its correctness does not imply a linear running time.
Completeness requires the supplied list to contain every vertex.
-/
def search {V : Type} [BEq V] (vertices : List V)
    (edge : V → V → Bool) : Nat → V → V → Bool
  | 0, x, y => x == y
  | n + 1, x, y => (x == y) || vertices.any (fun z => edge x z && search vertices edge n z y)

/-!
**G2.1. Reflexivity.** Searching from a vertex to itself succeeds for
any fuel because the equality test succeeds immediately.
-/
theorem search_self {V : Type} [BEq V] [LawfulBEq V]
    (vs : List V) (e : V → V → Bool) (n : Nat) (x : V) :
    search vs e n x x = true := by
  cases n <;> simp [search]

/-!
**G2.2. Soundness.** A successful search provides a walk. At zero
fuel equality supplies the empty walk. At positive fuel either equality
holds or an outgoing edge and a successful recursive search supply a
nonempty walk.
-/
theorem search_sound {V : Type} [BEq V] [LawfulBEq V]
    (vs : List V) (e : V → V → Bool) (n : Nat) (x y : V)
    (h : search vs e n x y = true) :
    ∃ k, Walk (fun a b => e a b = true) k x y := by
  induction n generalizing x with
  | zero =>
    have : x = y := by simpa [search] using h
    subst y
    exact ⟨0, Walk.nil _⟩
  | succ n ih =>
    simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with he | ⟨z, hz, he, hs⟩
    · have : x = y := by simpa using he
      subst y
      exact ⟨0, Walk.nil _⟩
    · obtain ⟨k, p⟩ := ih z hs
      exact ⟨k + 1, Walk.cons he p⟩

/-!
**G2.3. Completeness at exact length.** A walk of length n can be
found with n units of fuel when the vertex list is exhaustive. Induct
on the walk and select its next vertex from the list.
-/
theorem search_complete {V : Type} [BEq V] [LawfulBEq V]
    (vs : List V) (all : ∀ x : V, x ∈ vs) (e : V → V → Bool)
    {n : Nat} {x y : V} (p : Walk (fun a b => e a b = true) n x y) :
    search vs e n x y = true := by
  induction p with
  | nil x => simp [search]
  | @cons n x y z he p ih =>
    simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨y, all y, he, ih⟩

/-!
**G2.4. Completeness with extra fuel.** A walk of length k is found
with any fuel n at least k. The empty walk succeeds immediately.
For a nonempty walk, n must be positive, and the remaining fuel
is sufficient for the tail.
-/
theorem search_complete_bounded {V : Type} [BEq V] [LawfulBEq V]
    (vs : List V) (all : ∀ x : V, x ∈ vs) (e : V → V → Bool)
    {k : Nat} {x y : V} (p : Walk (fun a b => e a b = true) k x y) :
    ∀ n, k ≤ n → search vs e n x y = true := by
  induction p with
  | nil x =>
    intro n _
    exact search_self vs e n x
  | @cons k x y z he p ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨y, all y, he, ih n (by omega)⟩

/-!
Exercise. Search for vertex 3 from vertex 0 on the directed path
0 → 1 → 2 → 3. What happens with fuel 2 and with fuel 3?

The first search fails because three moves are required. The second
succeeds by selecting the successive neighbors. The following checks
compute both results.
-/
def pathEdge (a b : Nat) : Bool := b == a + 1

#guard search [0, 1, 2, 3] pathEdge 2 0 3 == false
#guard search [0, 1, 2, 3] pathEdge 3 0 3 == true

/-!
## 3. Two colors and odd cycles

Assign each vertex a bit. Require the bits on the ends of every
edge to sum to one. Each move then changes the bit. After an even
number of moves the bit is unchanged, and after an odd number it
is reversed. This gives a certificate that a triangle cannot be
colored with two colors.
-/
theorem color_walk {V : Type} {edge : V → V → Prop}
    (color : V → Nat) (bit : ∀ x, color x < 2)
    (proper : ∀ {x y}, edge x y → color x + color y = 1)
    {n : Nat} {x y : V} (p : Walk edge n x y) :
    (color x + n) % 2 = color y := by
  induction p with
  | nil x => have := bit x; omega
  | @cons n x y z e p ih =>
    have h := proper e
    have hx := bit x
    have hy := bit y
    omega

/-!
**G3.1. Closed walks.** A closed walk starts and ends at the same
vertex. the parity identity forces its length to be even. In
particular, an odd closed walk rules out a valid two-coloring.
-/
theorem no_odd_closed_walk {V : Type} {edge : V → V → Prop}
    (color : V → Nat) (bit : ∀ x, color x < 2)
    (proper : ∀ {x y}, edge x y → color x + color y = 1)
    {n : Nat} {x : V} (p : Walk edge n x x) : n % 2 = 0 := by
  have h := color_walk color bit proper p
  have hx := bit x
  omega

/-!
**G3.2. Triangle obstruction.** For three successive edges closing
a triangle, the three equations on the colors add to an even number
on the left and three on the right. Equivalently, the first two
equations force the first and third colors to agree, contradicting
the final edge equation.

Exercise. Explain why the same argument gives no contradiction
for a four-cycle. Alternating 0, 1, 0, 1 supplies a coloring.
-/
theorem triangle_not_two_colorable {V : Type} {edge : V → V → Prop}
    {a b c : V} (ab : edge a b) (bc : edge b c) (ca : edge c a)
    (color : V → Nat)
    (proper : ∀ {x y}, edge x y → color x + color y = 1) : False := by
  have h₁ := proper ab
  have h₂ := proper bc
  have h₃ := proper ca
  omega

/-!
## 4. Counting edge ends

Represent an edge by an ordered pair of endpoints. For an undirected
graph the order is only a way to store the pair. Count both endpoints
of each edge. A loop therefore contributes two to the degree of its
vertex. Repeated pairs represent repeated edges.

In a triangle with edges (0,1), (1,2), (2,0), each vertex has degree
two. The sum of the degrees is six, twice the number of edges.

The proof below sums the contribution of each edge over a complete,
duplicate-free list of vertices. Completeness ensures each endpoint
is counted. The absence of duplicates ensures it is counted once.
-/
def sumAt {V : Type} (f : V → Nat) : List V → Nat
  | [] => 0
  | x :: xs => f x + sumAt f xs

/-!
**G4.1. Additivity.** A sum of pointwise sums is the sum of the two
separate sums. Induction on the list reduces the statement to
associativity and commutativity of addition.
-/
theorem sumAt_add {V : Type} (f g : V → Nat) (xs : List V) :
    sumAt (fun x => f x + g x) xs = sumAt f xs + sumAt g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sumAt, ih]; omega

def indicator {V : Type} [DecidableEq V] (v x : V) : Nat :=
  if x = v then 1 else 0

/-!
**G4.2. A single marked vertex.** The indicator of v sums to one
over a duplicate-free list containing v and to zero otherwise.
In the induction step, if the head is v, no copy can occur in the
tail. Otherwise only the tail can contribute.
-/
theorem sum_indicator {V : Type} [DecidableEq V] (v : V) (vs : List V)
    (unique : vs.Nodup) :
    sumAt (indicator v) vs = if v ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp [sumAt]
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp unique
    by_cases h : x = v
    · subst x
      simp [sumAt, indicator, ih hxs, hx]
    · have h' : v ≠ x := Ne.symm h
      simp [sumAt, indicator, h, h', ih hxs, List.mem_cons]

def degree {V : Type} [DecidableEq V] (v : V) (edges : List (V × V)) : Nat :=
  sumAt (fun e => indicator v e.1 + indicator v e.2) edges

/-!
**G4.3. The handshaking identity.** Sum the degrees over all vertices.
For the empty edge list the sum is zero. Adding an edge increases
the sum by two, since each endpoint contributes one by G4.2.
This remains true for a loop because its two incidences are counted
separately.

Exercise. Show that the number of vertices of odd degree is even.
Hint. Split each degree into twice its quotient by two plus its
remainder. The handshaking identity makes the sum of the remainders even.
-/
theorem total_degree {V : Type} [DecidableEq V] (vs : List V)
    (unique : vs.Nodup) (all : ∀ v : V, v ∈ vs) (edges : List (V × V)) :
    sumAt (fun v => degree v edges) vs = 2 * edges.length := by
  induction edges with
  | nil =>
    change sumAt (fun _ : V => 0) vs = 0
    clear unique all
    induction vs with
    | nil => rfl
    | cons x xs ih => simp [sumAt, ih]
  | cons e es ih =>
    have inc : sumAt (fun v => indicator v e.1 + indicator v e.2) vs = 2 := by
      have flip : ∀ a b : V, indicator a b = indicator b a := by
        intro a b
        simp [indicator, eq_comm]
      rw [sumAt_add]
      have h₁ : sumAt (fun v => indicator v e.1) vs = 1 := by
        have hf : (fun v => indicator v e.1) = indicator e.1 :=
          funext (fun v => flip v e.1)
        rw [hf]
        simpa [all e.1] using sum_indicator e.1 vs unique
      have h₂ : sumAt (fun v => indicator v e.2) vs = 1 := by
        have hf : (fun v => indicator v e.2) = indicator e.2 :=
          funext (fun v => flip v e.2)
        rw [hf]
        simpa [all e.2] using sum_indicator e.2 vs unique
      rw [h₁, h₂]
    change sumAt (fun v => (indicator v e.1 + indicator v e.2) + degree v es) vs = _
    rw [sumAt_add, inc, ih]
    simp
    omega

def oddCount {V : Type} (f : V → Nat) (vs : List V) : Nat :=
  sumAt (fun v => if f v % 2 = 1 then 1 else 0) vs

/-!
**G4.4. Parity of the odd count.** The remainder of a sum modulo two
is the remainder of the sum of its individual remainders. Induct on
the vertex list, using that each remainder is zero or one.
-/
theorem sum_parity {V : Type} (f : V → Nat) (vs : List V) :
    sumAt f vs % 2 = oddCount f vs % 2 := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + sumAt f xs) % 2 =
      ((if f x % 2 = 1 then 1 else 0) + oddCount f xs) % 2
    split <;> omega

/-!
**G4.5. Even number of odd-degree vertices.** G4.3 makes the total
degree even. G4.4 transfers that parity to the number of odd degrees.
-/
theorem odd_degrees_even {V : Type} [DecidableEq V] (vs : List V)
    (unique : vs.Nodup) (all : ∀ v : V, v ∈ vs) (edges : List (V × V)) :
    oddCount (fun v => degree v edges) vs % 2 = 0 := by
  have hp := sum_parity (fun v => degree v edges) vs
  have hd := total_degree vs unique all edges
  omega

/-!
The following computation checks the triangle example. Each listed
vertex has degree two and the total is six.
-/
def triangleEdges : List (Nat × Nat) := [(0, 1), (1, 2), (2, 0)]

#guard degree 0 triangleEdges == 2
#guard sumAt (fun v => degree v triangleEdges) [0, 1, 2] == 6

end MathBooks.GraphTheoryEdition
