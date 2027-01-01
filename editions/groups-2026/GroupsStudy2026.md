---
title: 'Groups: a study edition in Lean 4'
author: 'AItoBit Mathematics Series'
lang: en-US
---


# Groups: a study edition in Lean 4

This English study edition follows the subject of Duc-Tam Nguyen,
Math 3.0, Volume A3, Groups (2026), licensed CC BY-NC-SA 4.0.
The exposition and exercises below are newly written. This edition
is distributed under CC BY-NC-SA 4.0. It is a selective study draft.
The original volume contains additional results and exercises.

The source is both a Lean file and a literate manuscript for Verso.
Read the prose before each declaration, then inspect the proof.
All statements in this file are checked against the pinned Mathlib.


## 1. Symmetries and cancellation

Consider a square. Let r be rotation by a quarter turn and s a reflection across a diagonal. Performing s after r has a different effect from performing r after s. This is why a proof must keep track of the order of factors. To solve ax = b, first multiply on the left by the inverse of a. Associativity then exposes the adjacent inverse pair.

A group records reversible operations. If a sequence of operations
starts with a and then applies b, the product convention used here
writes the action of b on the left. Associativity permits regrouping
without changing order. Cancellation follows by multiplying by the
inverse. In the first exercise, recover the unknown x from ax = b.


~~~lean
theorem solveLeft {G : Type*} [Group G] (a b x : G) :
    a * x = b ↔ x = a⁻¹ * b := by
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    rw [h]
    simp
~~~


The right-hand version uses a different order. The proof makes
no commutativity assumption.


~~~lean
theorem solveRight {G : Type*} [Group G] (a b x : G) :
    x * a = b ↔ x = b * a⁻¹ := by
  constructor
  · intro h
    rw [← h]
    simp
  · intro h
    rw [h]
    simp
~~~


Exercise. Show that reversing a two-step operation reverses
the order of the inverses. The solution uses the group inverse law.


~~~lean
theorem exerciseInverse {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  exact mul_inv_rev a b
~~~


## 2. Subgroups and counting

For example, the even residues modulo six form a subgroup of the additive cyclic group. Its two cosets are the even and odd residues. Translating by a representative gives a bijection from the subgroup to each coset. In general the index counts cosets and Lagrange's identity counts their elements. Divisibility is a necessary condition on subgroup order, and does not generally guarantee existence.

A subgroup is closed under the group operations and contains the
identity. Left cosets partition the group. In a finite group every
coset has the same size as the subgroup, giving Lagrange's theorem.
The following identity also works with Nat.card in infinite groups,
where Nat.card of an infinite type is zero. Use it as a counting
statement when finiteness is known.


~~~lean
theorem lagrange {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H * H.index = Nat.card G := by
  exact H.card_mul_index
~~~


Exercise. Deduce divisibility from the counting identity.


~~~lean
theorem exerciseLagrange {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H ∣ Nat.card G := by
  exact H.card_subgroup_dvd_card
~~~


A subgroup containing a generating set contains its closure.
This is often the easiest way to prove a containment.


~~~lean
theorem generatedContained {G : Type*} [Group G]
    (H : Subgroup G) (s : Set G) (hs : s ⊆ H) :
    Subgroup.closure s ≤ H := by
  exact (Subgroup.closure_le H).2 hs
~~~


## 3. Kernels and quotients

The parity map from integers to the two-element additive group identifies integers with the same parity. Its kernel is the set of even integers. For a general homomorphism, two elements have the same image precisely when their difference in the multiplicative notation belongs to the kernel. Normality makes multiplication of quotient classes independent of representatives.

A homomorphism sends products to products. Its kernel contains
exactly the elements sent to the identity. Quotienting by a normal
subgroup identifies two elements when their relative displacement
lies in that subgroup. The order of factors matters for a general
group.


~~~lean
theorem kernelProduct {G H : Type*} [Group G] [Group H]
    (f : G →* H) {x y : G} (hx : x ∈ f.ker) (hy : y ∈ f.ker) :
    x * y ∈ f.ker := by
  exact f.ker.mul_mem hx hy
~~~


Exercise. A homomorphism is injective precisely when its kernel
is trivial. The proof uses the standard kernel criterion.


~~~lean
theorem exerciseKernel {G H : Type*} [Group G] [Group H]
    (f : G →* H) : f.ker = ⊥ ↔ Function.Injective f := by
  exact f.ker_eq_bot_iff
~~~


For a normal subgroup, equality of quotient classes can be
checked by multiplying the inverse of the first representative
by the second.


~~~lean
theorem quotientClasses {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] (x y : G) :
    (x : G ⧸ N) = (y : G ⧸ N) ↔ x⁻¹ * y ∈ N := by
  exact QuotientGroup.eq
~~~


## 4. Actions and stabilizers

The rotations of a square act on its vertices. Every vertex can be reached from every other vertex, while only the identity rotation fixes a particular vertex. For the full symmetry group of the square, the stabilizer of a vertex has two elements. Counting the four possible images and the two choices in each fiber gives eight symmetries.

An action assigns a permutation of a set to each group element.
The orbit collects the points reachable from a given point.
The stabilizer records the elements that fix it. The product
of their sizes equals the group order in the finite case.


~~~lean
theorem orbitWitness {G X : Type*} [Group G] [MulAction G X]
    (x y : X) : y ∈ MulAction.orbit G x ↔ ∃ g : G, g • x = y := by
  exact MulAction.mem_orbit_iff
~~~


Exercise. Apply the orbit-stabilizer formula with explicit
finite enumeration instances.


~~~lean
theorem exerciseOrbit {G X : Type*} [Group G] [MulAction G X]
    [Fintype G] (x : X) [Fintype (MulAction.orbit G x)]
    [Fintype (MulAction.stabilizer G x)] :
    Fintype.card (MulAction.orbit G x) *
      Fintype.card (MulAction.stabilizer G x) = Fintype.card G := by
  exact MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x
~~~


## 5. Prime-power subgroups

A subgroup of order four in a group of order twelve is allowed by Lagrange's theorem. Sylow's existence theorem guarantees one because four is the largest power of two dividing twelve. In contrast, a subgroup of order eight is ruled out by divisibility. Distinguish the existence of a subgroup of a prime-power order from uniqueness of that subgroup.

For a prime p, a subgroup of order p to the n is a useful local
piece of a finite group. Sylow theory guarantees subgroups of
every prime-power order dividing the group order. The primality
hypothesis is essential.


~~~lean
theorem primePowerSubgroup {G : Type*} [Group G] [Finite G]
    (p n : ℕ) [Fact p.Prime] (h : p ^ n ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = p ^ n := by
  exact Sylow.exists_subgroup_card_pow_prime p h
~~~


Exercise. Embed a given p-subgroup in a Sylow subgroup.


~~~lean
theorem exerciseSylow {G : Type*} [Group G] (p : ℕ)
    (H : Subgroup G) (h : IsPGroup p H) :
    ∃ P : Sylow p G, H ≤ (P : Subgroup G) := by
  exact h.exists_le_sylow
~~~


## 6. Permutations and signs

A permutation can be written as a product of swaps. Although such a factorization need not be unique, the parity of the number of swaps is invariant. For three distinct points, a cycle of length three is a product of two swaps and is therefore even. The alternating group is the kernel of the sign homomorphism.

A permutation is a bijection from a set to itself. For a finite
set, the sign distinguishes even and odd permutations. A swap of
two distinct points has sign negative one. The sign of a product
is the product of the signs.


~~~lean
theorem signProduct {X : Type*} [Fintype X] [DecidableEq X]
    (f g : Equiv.Perm X) :
    Equiv.Perm.sign (f * g) = Equiv.Perm.sign f * Equiv.Perm.sign g := by
  exact Equiv.Perm.sign_mul f g
~~~


Exercise. Compute the sign of a swap of distinct points.


~~~lean
theorem exerciseSwap {X : Type*} [Fintype X] [DecidableEq X]
    {x y : X} (h : x ≠ y) : Equiv.Perm.sign (Equiv.swap x y) = -1 := by
  exact Equiv.Perm.sign_swap h
~~~


## 7. Direct products

The direct product of two groups describes two independent operations. The two coordinate subgroups commute with each other, even when either factor is noncommutative. In a semidirect product, conjugation by one factor may act nontrivially on the other. The symmetries of a square illustrate the difference: a reflection reverses a rotation.

The product group multiplies coordinates independently. Projection
onto a coordinate respects multiplication. A useful test for an
identity in a product is to prove its two coordinate identities.
A semidirect product allows one factor to act on the other, so its
multiplication needs additional data.


~~~lean
theorem productInverse {G H : Type*} [Group G] [Group H]
    (x y : G × H) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  exact mul_inv_rev x y
~~~


Exercise. Check the first projection on a product.


~~~lean
theorem exerciseProjection {G H : Type*} [Group G] [Group H]
    (x y : G × H) : (x * y).1 = x.1 * y.1 := by
  rfl
~~~


## 8. Abelian groups and powers

In a commutative group the expansion of a product power can be proved by induction. Without commutativity one cannot freely move a factor past another factor. It is enough for the two particular elements to commute, even if the whole group does not. This distinction is useful when studying commuting permutations.

In an abelian group, powers of a product can be separated.
This fails in general without a commutation hypothesis. The
commutative type class supplies the hypothesis throughout this
section. Natural powers include the zeroth power.


~~~lean
theorem abelianPower {G : Type*} [CommGroup G] (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n := by
  exact mul_pow x y n
~~~


Exercise. The inverse of a product can now be written in
either order.


~~~lean
theorem exerciseAbelianInverse {G : Type*} [CommGroup G] (x y : G) :
    (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
  exact mul_inv x y
~~~


## 9. Normal subgroups and series

A descending series records successive restrictions on a group. The derived series starts with the group and then takes the subgroup generated by commutators. A commutative group has trivial commutator subgroup. The antitonicity statement below allows one to compare any two stages, including equal stages.

A normal subgroup is stable under conjugation. A series is a
descending sequence of subgroups, often chosen so that successive
quotients have a prescribed property. The derived series uses
commutators and measures failure of commutativity. Its first term
is the whole group.


~~~lean
theorem derivedStart (G : Type*) [Group G] :
    Subgroup.derivedSeries G 0 = ⊤ := by
  exact Subgroup.derivedSeries_zero G
~~~


Exercise. Later terms of the derived series lie in earlier
terms. The order of the indices controls the inclusion.


~~~lean
theorem exerciseDerived {G : Type*} [Group G] {m n : ℕ} (h : m ≤ n) :
    Subgroup.derivedSeries G n ≤ Subgroup.derivedSeries G m := by
  exact Subgroup.derivedSeries_antitone G h
~~~


## 10. Solvable groups

The symmetric group on three letters is solvable: its commutator subgroup is the alternating group on three letters, which is cyclic. A homomorphic image of a solvable group is solvable because commutators map to commutators. Surjectivity ensures that every element of the target is accounted for by the image.

A group is solvable when its derived series eventually reaches
the trivial subgroup. Every abelian group is solvable because
all commutators are the identity. The next result gives the
commutative case without choosing a bound by hand.


~~~lean
theorem abelianSolvable {G : Type*} [CommGroup G] : Group.IsSolvable G := by
  exact Group.isSolvable_of_comm (fun x y => mul_comm x y)
~~~


Exercise. Solvability descends along a surjective
homomorphism. The direction of surjectivity is important.


~~~lean
theorem exerciseSolvableQuotient {G H : Type*} [Group G] [Group H]
    [Group.IsSolvable G] (f : G →* H) (hf : Function.Surjective f) :
    Group.IsSolvable H := by
  exact Group.isSolvable_of_surjective hf
~~~


## 11. Free groups

Think of words in letters and formal inverses. Adjacent inverse letters cancel. Assigning group elements to letters evaluates words by multiplying their images. The universal property says this evaluation extends uniquely to a homomorphism. The computations below test the extension on generators and on a product target.

The free group on a type X has a distinguished generator for
each element of X. A function from X into any group extends to
a homomorphism. Evaluating that homomorphism at a generator
recovers the original function.


~~~lean
theorem freeEvaluation {X G : Type*} [Group G] (f : X → G) (x : X) :
    FreeGroup.lift f (FreeGroup.of x) = f x := by
  simp
~~~


Exercise. Lifting a generator map into a product and then
projecting its value recovers the first coordinate on generators.


~~~lean
theorem exerciseFreeProjection {X G H : Type*} [Group G] [Group H]
    (f : X → G × H) (x : X) :
    (FreeGroup.lift f (FreeGroup.of x)).1 = (f x).1 := by
  simp
~~~


## 12. Small groups and verification

For a group of order fifteen, the possible subgroup orders divide fifteen, so an order-six subgroup is impossible. A subgroup of index one contains every group element. These tests are useful early checks in a classification argument, but they do not prove that groups of a given order are isomorphic.

Lagrange's theorem constrains the possible subgroup orders of a
small finite group. It does not by itself classify groups of a
given order. For example, a subgroup whose order does not divide
the ambient order cannot occur. Here the divisibility test is
stated as a contradiction.


~~~lean
theorem forbiddenOrder {G : Type*} [Group G] (H : Subgroup G)
    (n : ℕ) (hn : Nat.card H = n) (h : ¬ n ∣ Nat.card G) : False := by
  apply h
  rw [← hn]
  exact H.card_subgroup_dvd_card
~~~


Exercise. A subgroup of index one is the whole group.


~~~lean
theorem exerciseIndexOne {G : Type*} [Group G] (H : Subgroup G)
    (h : H.index = 1) : H = ⊤ := by
  exact Subgroup.index_eq_one.mp h
~~~


## 13. Further worked problems

These problems make the algebraic manipulations explicit. Each
solution is a separate declaration so that it can be checked or
replaced by your own proof while studying.

Problem. Show that multiplication on the left preserves equality
in both directions. Multiply an equality by the inverse on the left
to recover the original elements.


~~~lean
theorem exerciseLeftCancellation {G : Type*} [Group G] (a x y : G) :
    a * x = a * y ↔ x = y := by
  constructor
  · intro h
    exact mul_left_cancel h
  · intro h
    rw [h]
~~~


Problem. Reverse a conjugation. Associativity exposes two
inverse pairs after conjugating by the inverse element.


~~~lean
theorem exerciseUndoConjugation {G : Type*} [Group G] (a x : G) :
    a⁻¹ * (a * x * a⁻¹) * a = x := by
  group
~~~


Problem. Conjugation preserves products. Insert an inverse pair
between the two factors.


~~~lean
theorem exerciseConjugateProduct {G : Type*} [Group G] (a x y : G) :
    a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) := by
  group
~~~


Problem. The product of two elements of a subgroup lies in it,
and so does the inverse of that product.


~~~lean
theorem exerciseSubgroupInverse {G : Type*} [Group G]
    (H : Subgroup G) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    (x * y)⁻¹ ∈ H := by
  exact H.inv_mem (H.mul_mem hx hy)
~~~


Problem. A homomorphism preserves the conjugation expression.
Apply the multiplication and inverse laws to each factor.


~~~lean
theorem exerciseMapConjugate {G H : Type*} [Group G] [Group H]
    (f : G →* H) (a x : G) :
    f (a * x * a⁻¹) = f a * f x * (f a)⁻¹ := by
  simp
~~~


Problem. Two representatives have equal images under a
homomorphism exactly when their quotient is in its kernel.


~~~lean
theorem exerciseEqualImages {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x y : G) :
    f x = f y ↔ x⁻¹ * y ∈ f.ker := by
  change f x = f y ↔ f (x⁻¹ * y) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
~~~


Problem. Acting by a group element and then by its inverse
returns the starting point.


~~~lean
theorem exerciseActionInverse {G X : Type*} [Group G] [MulAction G X]
    (g : G) (x : X) : g⁻¹ • (g • x) = x := by
  rw [← mul_smul, inv_mul_cancel, one_smul]
~~~


Problem. A homomorphism into a product can be checked
coordinate by coordinate.


~~~lean
theorem exerciseProductMap {G H K : Type*} [Group G] [Group H] [Group K]
    (f : G →* H) (g : G →* K) (x : G) :
    (f.prod g) x = (f x, g x) := by
  rfl
~~~


Problem. The commutator of two commuting elements is the
identity. The hypothesis only concerns these two elements.


~~~lean
theorem exerciseCommutator {G : Type*} [Group G] (x y : G)
    (h : x * y = y * x) : x * y * x⁻¹ * y⁻¹ = 1 := by
  rw [h]
  group
~~~


Problem. A power of a generator maps to the corresponding
power of its image. This is useful for cyclic groups.


~~~lean
theorem exerciseMapPower {G H : Type*} [Group G] [Group H]
    (f : G →* H) (x : G) (n : ℕ) : f (x ^ n) = (f x) ^ n := by
  exact map_pow f x n
~~~


Problem. A homomorphism with trivial image is constant at
the identity.


~~~lean
theorem exerciseTrivialImage {G H : Type*} [Group G] [Group H]
    (f : G →* H) (h : f.range = ⊥) (x : G) : f x = 1 := by
  have hx : f x ∈ f.range := ⟨x, rfl⟩
  rw [h] at hx
  exact Subgroup.mem_bot.mp hx
~~~

