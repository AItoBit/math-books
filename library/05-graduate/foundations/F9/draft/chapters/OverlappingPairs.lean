import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {A : P → Prop} {t : NameTree P}

/-!
### 16.48  Inheriting an unavoidable value

A certificate for a family can be used after removing
blocks. The entries of the list and the prefix stay
fixed, so the removal deletes coverage requirements
without changing any of the remaining ones.

**Lemma 16.48.** If every block of x belongs to y, a
certificate for y is a certificate for x with the same
probes. Consequently, if a family contains all the
pairs of z with an injective sequence of companions,
every first-hit range for a list containing z includes z.

**Proof.** Retain the indices and their avoidance
condition. Apply the old coverage condition to each
unhit block in the smaller family. For the consequence,
an omission would give a certificate at the empty
prefix by Section 16.38, using the list itself as
both enumerations. Restrict it to the companion
pairs and apply Section 16.41. □
-/

theorem restrict_avoidance {r : Nat → ZFSet.{0}}
    {k : Nat} {x y z : ZFSet.{0}}
    (sub : ∀ b ∈ x, b ∈ y) (certificate : CanAvoid r k y z) :
    CanAvoid r k x z := by
  obtain ⟨m,j,avoid,cover⟩ := certificate
  exact ⟨m,j,avoid,fun b hb hz miss => cover b (sub b hb) hz miss⟩

theorem infinite_companions_are_unavoidable
    {r c : Nat → ZFSet.{0}} {x z u : ZFSet.{0}}
    (inj : Function.Injective c)
    (blocks : ∀ b ∈ companionPairs z c, b ∈ x)
    (listed : z ∈ Set.range r) (spec : FirstRange r x u) : z ∈ u := by
  by_contra absent
  have cert := (omission_certificate (k := 0) rfl
    (fun _ _ => rfl) listed spec absent).2
  exact companion_pairs_no_certificate r z inj (restrict_avoidance blocks cert)

/-!
### 16.49  The family of all distinct pairs

Let c be an injective sequence of values. For each
pair of different indices, include the two-element
set of the corresponding values. The order of the
indices has no effect on that block.

**Theorem 16.49.** If every entry of c occurs on r,
the range of first hits on this family consists of
exactly the entries of c.

**Proof.** Each first hit belongs to one pair and hence
is an entry of c. Conversely fix c(i). For its companions
use c(i+1+n) as n varies. This sequence is injective.
Each pair of c(i) with a companion belongs to the family
because the companion index is strictly greater than i.
Apply Section 16.48. This argument permits extra entries
on r, since they cannot hit any of the blocks. □
-/

noncomputable def distinctIndexPairs (c : Nat → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun ij : {p : Nat × Nat // p.1 ≠ p.2} =>
    ({c ij.val.1,c ij.val.2} : ZFSet.{0}))

theorem distinct_pairs_first_range
    {r c : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (inj : Function.Injective c) (listed : ∀ n, c n ∈ Set.range r)
    (spec : FirstRange r (distinctIndexPairs c) u) :
    ∀ z, z ∈ u ↔ z ∈ Set.range c := by
  intro z
  constructor
  · intro h
    obtain ⟨b,hb,i,first,entry⟩ := (spec z).mp h
    obtain ⟨ij,rfl⟩ := ZFSet.mem_range.mp hb
    have mem : z ∈ ({c ij.val.1,c ij.val.2} : ZFSet.{0}) := entry ▸ first.1
    rcases ZFSet.mem_pair.mp mem with left | right
    · exact ⟨ij.val.1,left.symm⟩
    · exact ⟨ij.val.2,right.symm⟩
  · rintro ⟨i,rfl⟩
    let tail (n : Nat) := c (i+1+n)
    have tailInj : Function.Injective tail := by
      intro m n e
      change c (i+1+m) = c (i+1+n) at e
      have eq := inj e
      omega
    apply infinite_companions_are_unavoidable tailInj _ (listed i) spec
    intro b hb
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hb
    let ij : {p : Nat × Nat // p.1 ≠ p.2} :=
      ⟨(i,i+1+n),by change i ≠ i+1+n; omega⟩
    exact ZFSet.mem_range.mpr ⟨ij,rfl⟩

/-!
### 16.50  Exercise. Stable search with infinitely many branching blocks

**Problem.** Suppose t evaluates to the family in
Section 16.49 and the original list includes every
value of c. Under the closure and truth assumptions
of Section 16.43, show stability for every prefix,
including the empty prefix.
Prove also that infinitely many blocks contain two
different members. Explain why this does not conflict
with Section 16.26w.

**Difficulty.** ★★★★★

**Conceptual hint.** Change the order of the list while
retaining its range. Which set does Section 16.49 recover?

**Strategy.** For the infinite family of blocks, keep
one index at zero and vary its partner through the
positive indices.

**Solution.** The range of evaluated names is unchanged
by a same-range continuation, so both search values
have the same members by Section 16.49. The argument
works for every prefix length. For each n the block with indices zero and
n+1 contains two distinct elements by injectivity.
Equality of two such blocks puts c(m+1) in the pair
of c(0) with c(n+1). The first alternative contradicts
injectivity and the second yields m=n. Thus these
blocks have infinite range. The blocks intersect at
c(0), so the separation hypothesis of Section 16.26w
is absent. □
-/

theorem stable_distinct_pairs {L : Nat → NameTree P}
    {c : Nat → ZFSet.{0}} (inj : Function.Injective c)
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (family : value A t = distinctIndexPairs c)
    (listed : ∀ n, c n ∈ Set.range (value A ∘ L)) :
    (∀ k, stableAt A L t k) ∧ {b | b ∈ value A t ∧ branchesAt b}.Infinite ∧
      ¬ SeparateBlocks (value A t) := by
  constructor
  · intro _ J same _
    have alt : FirstRange (value A ∘ J) (distinctIndexPairs c)
        (value A (selectTree J t)) := by
      rw [← family]
      exact select_value (by rw [same]; exact truth)
        (by rw [same]; exact closed) (by rw [same]; exact ht)
    have original : FirstRange (value A ∘ L) (distinctIndexPairs c)
        (value A (selectTree L t)) := by
      rw [← family]
      exact select_value truth closed ht
    have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
      simp only [Set.range_comp, same]
    have listedJ (n : Nat) : c n ∈ Set.range (value A ∘ J) := by
      rw [ranges]
      exact listed n
    apply ZFSet.ext
    intro z
    exact (distinct_pairs_first_range inj listedJ alt z).trans
      (distinct_pairs_first_range inj listed original z).symm
  · let block (n : Nat) := ({c 0,c (n+1)} : ZFSet.{0})
    have fst (n : Nat) : c 0 ∈ block n := ZFSet.mem_pair.mpr (Or.inl rfl)
    have snd (n : Nat) : c (n+1) ∈ block n := ZFSet.mem_pair.mpr (Or.inr rfl)
    have distinct (n : Nat) : c 0 ≠ c (n+1) := by
      intro eq
      exact Nat.succ_ne_zero n (inj eq).symm
    have blockInj : Function.Injective block := by
      intro m n eq
      have mem : c (m+1) ∈ block n := eq ▸ snd m
      rcases ZFSet.mem_pair.mp mem with left | right
      · exact False.elim (distinct m left.symm)
      · exact Nat.succ.inj (inj right)
    have admitted (n : Nat) : block n ∈ value A t := by
      rw [family]
      let ij : {p : Nat × Nat // p.1 ≠ p.2} :=
        ⟨(0,n+1),by change 0 ≠ n+1; omega⟩
      exact ZFSet.mem_range.mpr ⟨ij,rfl⟩
    constructor
    · apply (Set.infinite_range_of_injective blockInj).mono
      rintro b ⟨n,rfl⟩
      exact ⟨admitted n,⟨c 0,fst n,c (n+1),snd n,distinct n⟩⟩
    · intro separated
      have eq := separated (block 0) (admitted 0) (block 1) (admitted 1)
        (c 0) (fst 0) (fst 1)
      exact (by decide : (0 : Nat) ≠ 1) (blockInj eq)

end MathBooks.Forcing
