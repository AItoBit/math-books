import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

/-!
### 16.265  A family of two-element blocks

**Definition.** Given a table indexed by a natural
number and a Boolean, group its two entries at each
natural number as a set. Collect all these sets into
one family. An injective table makes every block have
two distinct entries and separates different blocks.

**Membership test and proof.** An element of the
block at index n is either the false entry or the
true entry. In the corresponding Boolean index type,
these are the only two cases. Both entries belong
to the block by the definition of a pair.
-/

def binarySearchBlock (f : Nat × Bool → ZFSet.{0}) (n : Nat) : ZFSet.{0} :=
  {f (n, false), f (n, true)}

noncomputable def binarySearchFamily (f : Nat × Bool → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (binarySearchBlock f)

theorem mem_binary_search_block (f : Nat × Bool → ZFSet.{0}) (n : Nat) (z : ZFSet.{0}) :
    z ∈ binarySearchBlock f n ↔ ∃ b : Bool, f (n, b) = z := by
  change z ∈ insert (f (n, false)) ({f (n, true)} : ZFSet.{0}) ↔ _
  rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro (eq | eq)
    · exact ⟨false, eq.symm⟩
    · exact ⟨true, eq.symm⟩
  · rintro ⟨b, eq⟩
    cases b
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm

theorem binary_search_blocks_separate {f : Nat × Bool → ZFSet.{0}} (hf : Function.Injective f) :
    SeparateBlocks (binarySearchFamily f) ∧ ∀ n : Nat, f (n, false) ≠ f (n, true) := by
  refine ⟨?_, ?_⟩
  · intro s hs t ht z hz hw
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hs
    obtain ⟨m, rfl⟩ := ZFSet.mem_range.mp ht
    obtain ⟨b, left⟩ := (mem_binary_search_block f n z).mp hz
    obtain ⟨c, right⟩ := (mem_binary_search_block f m z).mp hw
    exact congrArg (binarySearchBlock f) (congrArg Prod.fst (hf (left.trans right.symm)))
  · intro n eq
    exact Bool.false_ne_true (congrArg Prod.snd (hf eq))

/-!
### 16.266  Prescribe which member of each block appears first

**Definition.** Fix a sequence E that covers all
table entries. At positions 3n and 3n + 1 put the
preferred and the other entry of block n, respectively.
At 3n + 2 retain E(n) if it is outside the entire
table. When E(n) is a table entry, use the preferred
entry of block zero as a fallback. Both original
entries of any block are already scheduled at their
designated positions.

**Proof of range equality.** The inserted entries
belong to the original range by the coverage
hypothesis, including the fallback. In the other
direction, an original entry outside the table
appears at its third position. Any original table
entry appears at one of its block's two consecutive
positions, according to its Boolean label.
-/

noncomputable def branchOrderedReading (E : Nat → ZFSet.{0})
    (f : Nat × Bool → ZFSet.{0}) (r : Branch) (k : Nat) : ZFSet.{0} := by
  classical
  exact if k % 3 = 0 then f (k / 3, r (k / 3))
    else if k % 3 = 1 then f (k / 3, !(r (k / 3)))
    else if E (k / 3) ∈ Set.range f then f (0, r 0) else E (k / 3)

theorem branch_ordered_preferred (E : Nat → ZFSet.{0}) (f : Nat × Bool → ZFSet.{0})
    (r : Branch) (n : Nat) :
    branchOrderedReading E f r (3 * n) = f (n, r n) := by
  have residue : (3 * n) % 3 = 0 := by omega
  have quotient : (3 * n) / 3 = n := by omega
  simp only [branchOrderedReading, residue, quotient, ite_true]

theorem branch_ordered_other (E : Nat → ZFSet.{0}) (f : Nat × Bool → ZFSet.{0})
    (r : Branch) (n : Nat) :
    branchOrderedReading E f r (3 * n + 1) = f (n, !(r n)) := by
  have residue : (3 * n + 1) % 3 = 1 := by omega
  have quotient : (3 * n + 1) / 3 = n := by omega
  simp only [branchOrderedReading, residue, quotient, Nat.one_ne_zero, ite_false, ite_true]

theorem branch_ordered_range (E : Nat → ZFSet.{0}) (f : Nat × Bool → ZFSet.{0})
    (r : Branch) (covers : ∀ i, f i ∈ Set.range E) :
    Set.range (branchOrderedReading E f r) = Set.range E := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    unfold branchOrderedReading
    split
    · exact covers _
    · split
      · exact covers _
      · split
        · exact covers _
        · exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩
    by_cases inTable : E k ∈ Set.range f
    · obtain ⟨⟨n, b⟩, eq⟩ := inTable
      cases reading : r n <;> cases b
      · refine ⟨3 * n, (branch_ordered_preferred E f r n).trans ?_⟩
        rwa [reading]
      · refine ⟨3 * n + 1, (branch_ordered_other E f r n).trans ?_⟩
        rw [reading]
        exact eq
      · refine ⟨3 * n + 1, (branch_ordered_other E f r n).trans ?_⟩
        rw [reading]
        exact eq
      · refine ⟨3 * n, (branch_ordered_preferred E f r n).trans ?_⟩
        rwa [reading]
    · refine ⟨3 * k + 2, ?_⟩
      have residue : (3 * k + 2) % 3 = 2 := by omega
      have quotient : (3 * k + 2) / 3 = k := by omega
      have notZero : (2 : Nat) ≠ 0 := by decide
      have notOne : (2 : Nat) ≠ 1 := by decide
      simp only [branchOrderedReading, residue, quotient, notZero, notOne, inTable, ite_false]

/-!
### 16.267  Calculate the first hit in each block

**Proposition.** The first hit in block n is at
position 3n under the injectivity hypothesis.

**Proof.** The preferred entry there is in the block.
An earlier position with remainder zero or one shows
an entry from the block indexed by its quotient.
Injectivity and the membership test force that quotient
to be n, which is impossible before position 3n.
At remainder two an entry outside the table misses
all blocks. A fallback is in block zero alone. If
that block is n, there are no positions before 3n.
This calculation also covers n equal to zero.
-/

theorem branch_ordered_first (E : Nat → ZFSet.{0}) {f : Nat × Bool → ZFSet.{0}}
    (hf : Function.Injective f) (r : Branch) (n : Nat) :
    FirstIn (branchOrderedReading E f r) (binarySearchBlock f n) (3 * n) := by
  refine ⟨?_, ?_⟩
  · rw [branch_ordered_preferred]
    exact (mem_binary_search_block f _ _).mpr ⟨r n, rfl⟩
  · intro j early hit
    obtain ⟨b, eq⟩ := (mem_binary_search_block f _ _).mp hit
    have earlierBlock : j / 3 < n := by omega
    unfold branchOrderedReading at eq
    split at eq
    · have h := congrArg Prod.fst (hf eq)
      change n = j / 3 at h
      omega
    · split at eq
      · have h := congrArg Prod.fst (hf eq)
        change n = j / 3 at h
        omega
      · split at eq
        · have zero := congrArg Prod.fst (hf eq)
          change n = 0 at zero
          omega
        · rename_i outside
          exact outside ⟨(n,b), eq⟩

/-!
### 16.268  Different preferred members give different first ranges

**Definition.** Collect the preferred entries indexed
by the natural numbers into one set.

**Proposition.** This is the first range in the reordered
sequence, and the set determines the branch.

**Proof.** For membership in the collected set, use the
corresponding block and its known first index. Conversely
a first hit gives a block of the family. The uniqueness
of the first index identifies it with the scheduled
index of that block. To recover the branch from the
output set, test its known preferred member at n in an
equal output set. The membership witness supplies
another pair index. Injectivity matches both the
natural number and the bit. Do this at every n.
-/

noncomputable def branchSelectedRange (f : Nat × Bool → ZFSet.{0}) (r : Branch) : ZFSet.{0} :=
  ZFSet.range (fun n => f (n, r n))

theorem branch_selected_first_range (E : Nat → ZFSet.{0}) {f : Nat × Bool → ZFSet.{0}}
    (hf : Function.Injective f) (r : Branch) :
    FirstRange (branchOrderedReading E f r) (binarySearchFamily f) (branchSelectedRange f r) := by
  intro z
  change z ∈ ZFSet.range (fun n => f (n, r n)) ↔ _
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨n, eq⟩
    exact ⟨binarySearchBlock f n, ZFSet.mem_range_self n, 3 * n,
      branch_ordered_first E hf r n, (branch_ordered_preferred E f r n).trans eq⟩
  · rintro ⟨b, hb, j, hit, eq⟩
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hb
    have atScheduled := first_in_unique hit (branch_ordered_first E hf r n)
    exact ⟨n, (branch_ordered_preferred E f r n).symm.trans (atScheduled ▸ eq)⟩

theorem branch_selected_range_injective {f : Nat × Bool → ZFSet.{0}}
    (hf : Function.Injective f) : Function.Injective (branchSelectedRange f) := by
  intro r s eq
  funext n
  have inside : f (n, r n) ∈ branchSelectedRange f r := ZFSet.mem_range_self n
  rw [eq] at inside
  obtain ⟨m, matchEntry⟩ := ZFSet.mem_range.mp inside
  obtain ⟨coord, bit⟩ := Prod.mk.inj (hf matchEntry)
  simpa only [coord] using bit.symm

/-!
### 16.269  A countable domain can miss an external first range

**Theorem.** Suppose a countable enumerated domain
contains an injective table of binary blocks and the
set of its blocks. There is a reordering of the domain
with a first range for that family outside the domain.
The reserved sequence of this reordering also fails
the first-range admission condition.

**Proof.** The possible selected ranges form an
injective family indexed by the binary branches. If
every selected range belonged to the countable
domain, mapping branches to those ranges with their
membership proofs would make the branch type
countable, contradicting Section 12.19. Choose a
branch whose range lies outside. The reordering keeps
exactly the same original values. Its first range
for the family is the excluded set. Extensional
uniqueness of the first range rules out any admitted
alternative. The reserved profile retains the
same first ranges by Section 16.225.
-/

theorem some_reordering_fails_first_range_admission (E : Nat → ZFSet.{0})
    {f : Nat × Bool → ZFSet.{0}} (hf : Function.Injective f)
    (covers : ∀ i, f i ∈ Set.range E) (family : binarySearchFamily f ∈ Set.range E) :
    ∃ r : Branch, Set.range (branchOrderedReading E f r) = Set.range E ∧
      ¬ FirstRangesInside (branchOrderedReading E f r) ∧
      ¬ FirstRangesInside (reservedValues (branchOrderedReading E f r)) := by
  have missing : ∃ r : Branch, branchSelectedRange f r ∉ Set.range E := by
    by_contra! all
    let chooseRange (r : Branch) : Set.range E := ⟨branchSelectedRange f r, all r⟩
    let : Countable (Set.range E) := (Set.countable_range E).to_subtype
    exact branches_not_countable (Function.Injective.countable (f := chooseRange)
      (fun r s h => branch_selected_range_injective hf (congrArg Subtype.val h)))
  obtain ⟨r, outside⟩ := missing
  have same := branch_ordered_range E f r covers
  have fails : ¬ FirstRangesInside (branchOrderedReading E f r) := by
    intro admits
    obtain ⟨u, inRoster, read⟩ := admits (binarySearchFamily f) (same.symm ▸ family)
    have exactValue := first_range_value_unique (branch_selected_first_range E hf r) read
    exact outside (exactValue.symm ▸ (same ▸ inRoster))
  exact ⟨r, same, fails, fun admitted => fails (reserved_first_ranges_inside_iff _ |>.mp admitted)⟩

/-!
### 16.270  A transitive seed containing the adjacent ordinal pairs

**Construction.** Pair the finite ordinals numbered
2n and 2n + 1 and collect these pairs into one set.
Add that set, its individual pairs and the ordinal
reading seed of Section 16.232 to the new seed.

**Proof.** Equality of table values gives equality
of the finite ordinal indices. Taking parity recovers
the bit, and taking the quotient by two recovers
the natural number. The new seed is countable
because the collection of pair objects is a range
indexed by the natural numbers. It is nonempty
because it contains the set of all pairs. Each
member of that set is an individual pair, each
member of an individual pair is a finite ordinal,
and the ordinal reading seed is already transitive.
Thus adjoining these objects preserves transitivity.
-/

def adjacentOrdinalEntry (i : Nat × Bool) : ZFSet.{0} :=
  finiteOrd (2 * i.1 + i.2.toNat)

theorem adjacent_ordinal_entry_injective : Function.Injective adjacentOrdinalEntry := by
  rintro ⟨n,b⟩ ⟨m,c⟩ h
  have indices := finiteOrd_injective h
  have bnd : b.toNat ≤ 1 := by cases b <;> decide
  have cnd : c.toNat ≤ 1 := by cases c <;> decide
  change 2 * n + b.toNat = 2 * m + c.toNat at indices
  have nm : n = m := by omega
  have bit : b.toNat = c.toNat := by omega
  have bc : b = c := by cases b <;> cases c <;> simp_all
  exact Prod.ext nm bc

noncomputable def ordinalPairSeed : Domain :=
  insert (binarySearchFamily adjacentOrdinalEntry)
    (Set.range (binarySearchBlock adjacentOrdinalEntry) ∪ ordinalReadingSeed)

theorem ordinal_pair_seed_data :
    ordinalPairSeed.Countable ∧ ordinalPairSeed.Nonempty ∧ TransitiveDomain ordinalPairSeed := by
  have ordinals : ordinalReadingSeed.Countable := (Set.countable_range finiteOrd).insert _
  refine ⟨((Set.countable_range (binarySearchBlock adjacentOrdinalEntry)).union ordinals).insert _,
    ⟨binarySearchFamily adjacentOrdinalEntry, Set.mem_insert _ _⟩, ?_⟩
  intro x hx z hz
  rcases Set.mem_insert_iff.mp hx with eq | inside
  · rw [eq] at hz
    exact Set.mem_insert_of_mem _ (Or.inl (ZFSet.mem_range.mp hz))
  · rcases inside with block | ordinal
    · obtain ⟨n, rfl⟩ := block
      obtain ⟨b, rfl⟩ := (mem_binary_search_block adjacentOrdinalEntry n z).mp hz
      exact Set.mem_insert_of_mem _
        (Or.inr (Set.mem_insert_of_mem _ ⟨2 * n + b.toNat, rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (ordinal_reading_seed_transitive _ ordinal _ hz))

/-!
### 16.271  Exercise. Reorder a reading of the displayed theory

**Problem.** Give an enumeration of a countable
transitive reading of the displayed fixed sentences
and both schemes whose reserved sequence fails
first-range admission. Keep the collector of the
finite ordinals in the reading.

**Difficulty.** ★★★★★

**Conceptual hint.** The seed theorem controls which
sets survive in the reading. The previous obstruction
changes the ordering of its values.

**Strategy.** Apply Section 16.231 to the seed of
Section 16.270. Enumerate the resulting domain and
verify the two admission hypotheses of Section 16.269
using the preserved seed.

**Solution.** The ambient reading of Section 16.32
allows the seed theorem to preserve the adjacent
pairs, their family and the ordinal reading seed
in a countable transitive domain. Enumerate that
domain. Its range contains every adjacent ordinal
entry and the set of all paired blocks. The previous
obstruction yields a reordering with the same range.
The underlying domain therefore has the same truth,
transitivity and collector. The reserved sequence
fails admission at the family of pairs. In particular
the source theory alone cannot guarantee first-range
admission for every choice of enumeration.
-/

theorem displayed_theory_bad_reserved_reading :
    ∃ E : Nat → ZFSet.{0}, TransitiveDomain (Set.range E) ∧
      Realizes (Set.range E) (FixedPart ∪ SchemaPart) ∧
      collectedOmega ∈ Set.range E ∧
      ¬ FirstRangesInside (reservedValues E) := by
  obtain ⟨small, nonempty, transitive⟩ := ordinal_pair_seed_data
  obtain ⟨M, mSmall, mTrans, reads, includes⟩ :=
    source_hull_keeps_transitive_reading_seed (M := Set.univ)
      (fun _ _ _ _ => trivial) ambient_reading small nonempty transitive (fun _ _ => trivial)
  obtain ⟨E, enumeration⟩ := mSmall.exists_eq_range (nonempty.mono includes)
  have covers (i : Nat × Bool) : adjacentOrdinalEntry i ∈ Set.range E :=
    enumeration ▸ includes (Set.mem_insert_of_mem _
      (Or.inr (Set.mem_insert_of_mem _ ⟨2 * i.1 + i.2.toNat, rfl⟩)))
  have family : binarySearchFamily adjacentOrdinalEntry ∈ Set.range E :=
    enumeration ▸ includes (Set.mem_insert _ _)
  have collector : collectedOmega ∈ Set.range E :=
    enumeration ▸ includes (Set.mem_insert_of_mem _ (Or.inr (Set.mem_insert _ _)))
  obtain ⟨r, same, _, bad⟩ :=
    some_reordering_fails_first_range_admission E adjacent_ordinal_entry_injective covers family
  exact ⟨branchOrderedReading E adjacentOrdinalEntry r,
    same.symm ▸ (enumeration ▸ mTrans), same.symm ▸ (enumeration ▸ reads),
    same.symm ▸ collector, bad⟩

/-!
### 16.272  A failed first range prevents literal closure at that profile

**Corollary.** For the sequence of Section 16.271,
there is no roster that has its reserved evaluation
profile and satisfies the fixed closure clauses.

**Proof.** Such a roster would be closed under
children and the literal search construction.
Section 16.219 then gives first-range admission
for its evaluation sequence. Replacing that sequence
by the required reserved profile contradicts the
failure established in the exercise.

This obstruction fixes the profile. A different
enumeration of the same domain may have different
first ranges.
-/

theorem displayed_theory_profile_obstruction :
    ∃ E : Nat → ZFSet.{0}, TransitiveDomain (Set.range E) ∧
      Realizes (Set.range E) (FixedPart ∪ SchemaPart) ∧
      collectedOmega ∈ Set.range E ∧
      ¬ ∃ L : Nat → NameTree Nat, value (fun _ : Nat => True) ∘ L = reservedValues E ∧
        FixedClosure L := by
  obtain ⟨E, tr, reads, collector, fails⟩ := displayed_theory_bad_reserved_reading
  refine ⟨E, tr, reads, collector, ?_⟩
  rintro ⟨L, seq, closure⟩
  obtain ⟨closed, _, _, _, _, search⟩ := closure
  exact fails (seq ▸ search_closed_admits_first_ranges closed search)

end MathBooks.Forcing
