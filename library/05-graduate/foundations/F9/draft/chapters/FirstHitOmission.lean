import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

universe v

variable {X : Type v} {P : Type} [Preorder P] {A : P → Prop}
variable {t : NameTree P} {x y : ZFSet.{0}}

/-!
### 16.35  What a prefix has already selected

Fix a list of names, an acceptance predicate and a name
for a family of sets. We will compare the results of
searching with different lists that keep the same names
and agree below an index k. A block is *hit by the
prefix* if an entry below k has a value in it.

A value is *selected by the prefix* if it is the first
hit of some block at an index below k. This records
an origin for that value. Several blocks can give the
same value, so recording one origin is enough.

**Lemma 16.35.** A value selected by the prefix belongs
to the range of first hits for every continuation.
Conversely, if a block is hit by the prefix, its first
hit in any continuation occurs below k. If that first
hit contributes z, then the original prefix selected z.

**Proof.** Agreement below k includes both the hitting
entry and every earlier miss. Thus the same index
still contributes the same value through the same
block. For the converse, a prefix entry in the block
would contradict the earlier misses of a first hit at
or above k. Its first hit therefore lies below k.
Transfer the hit and its earlier misses back to the
original prefix. □
-/

def HitBefore (r : Nat → ZFSet.{0}) (k : Nat) (b : ZFSet.{0}) :=
  ∃ i < k, r i ∈ b

def SelectedBefore (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) :=
  ∃ b ∈ x, ∃ i < k, FirstIn r b i ∧ r i = z

theorem selected_before_agrees {r s : Nat → ZFSet.{0}} {k : Nat}
    (agree : ∀ i < k, r i = s i) :
    SelectedBefore r k x y ↔ SelectedBefore s k x y := by
  have move {R S : Nat → ZFSet.{0}} (same : ∀ i < k, R i = S i) :
      SelectedBefore R k x y → SelectedBefore S k x y := by
    rintro ⟨b,hb,i,hi,first,eq⟩
    refine ⟨b,hb,i,hi,⟨?_,?_⟩,(same i hi).symm.trans eq⟩
    · rw [← same i hi]
      exact first.1
    · intro j hj
      rw [← same j (Nat.lt_trans hj hi)]
      exact first.2 j hj
  exact ⟨move agree, move (fun i hi => (agree i hi).symm)⟩

theorem first_before {r : Nat → ZFSet.{0}} {k i : Nat}
    (hit : HitBefore r k x) (first : FirstIn r x i) : i < k := by
  obtain ⟨j,hj,mem⟩ := hit
  by_contra late
  exact first.2 j (by omega) mem

/-!
### 16.36  Insert finitely many probes

To avoid selecting a given value, try more entries just
after the fixed prefix. A probe is an index in the
original list. Insert the first m probes in order and
then replay the entire original list. Replaying all of
it retains every name. Inserting only old names keeps
the range from growing.

**Lemma 16.36.** The amended sequence agrees with the
original below k, has the same range and reads probe j
at position k+j for j below m. At position k+m+i it
reads the original entry i.

**Proof.** Divide at k and at k+m. In the first region
read the original entry. In the middle subtract k and
read that probe. In the last subtract k+m. Each case
uses an entry from the original list. Conversely entry
i of the old list is now at k+m+i. These two inclusions
give equality of ranges. □
-/

def insertProbes (L : Nat → X) (k m : Nat) (j : Nat → Nat)
    (i : Nat) : X :=
  if i < k then L i
  else if i < k + m then L (j (i-k)) else L (i-(k+m))

theorem insert_probes_spec (L : Nat → X) (k m : Nat) (j : Nat → Nat) :
    Set.range (insertProbes L k m j) = Set.range L ∧
      (∀ i < k, insertProbes L k m j i = L i) ∧
      (∀ i < m, insertProbes L k m j (k+i) = L (j i)) := by
  refine ⟨?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨i,rfl⟩
      unfold insertProbes
      split
      · exact ⟨i,rfl⟩
      · split
        · exact ⟨j (i-k),rfl⟩
        · exact ⟨i-(k+m),rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨k+m+i,?_⟩
      simp [insertProbes, show ¬k+m+i < k by omega,
        show ¬k+m+i < k+m by omega]
  · intro i hi
    simp [insertProbes, hi]
  · intro i hi
    simp [insertProbes, show ¬k+i < k by omega, show k+i < k+m by omega]

/-!
### 16.37  A finite way to exclude a value

Let r be the sequence of values of L. A finite list
of probes is an *avoidance certificate* for z if every
probe reads a value different from z and the probes
hit each block containing z that the prefix missed.
There may be infinitely many such blocks. A single
probe can hit many of them. The requirement concerns
the size of the list of probes.

**Proposition 16.37.** If the prefix has not selected z
and there is an avoidance certificate, inserting its
probes yields a list whose range of first hits omits z.

**Proof.** Suppose a first hit contributes z to the
new range. If it lies below k, agreement transfers
its contribution to the old prefix. A hit in the
probe segment is impossible because no probe reads z.
So the hit is at or beyond k+m. Its block was missed
by the prefix, since a prior hit there contradicts
firstness. The certificate hits this block somewhere
in the probe segment, again contradicting firstness. □

The proof uses the origin of the hypothetical first
hit, so it applies to overlapping blocks.
-/

def CanAvoid (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) : Prop :=
  ∃ (m : Nat) (j : Nat → Nat), (∀ i < m, r (j i) ≠ z) ∧
    ∀ b ∈ x, z ∈ b → ¬ HitBefore r k b → ∃ i < m, r (j i) ∈ b

theorem probes_omit (read : X → ZFSet.{0}) (L : Nat → X)
    {k m : Nat} {j : Nat → Nat} {z u : ZFSet.{0}}
    (old : ¬ SelectedBefore (read ∘ L) k x z)
    (avoid : ∀ i < m, read (L (j i)) ≠ z)
    (cover : ∀ b ∈ x, z ∈ b → ¬ HitBefore (read ∘ L) k b →
      ∃ i < m, read (L (j i)) ∈ b)
    (spec : FirstRange (read ∘ insertProbes L k m j) x u) : z ∉ u := by
  obtain ⟨_,initial,probe⟩ := insert_probes_spec L k m j
  have agree (i : Nat) (hi : i < k) :
      (read ∘ L) i = (read ∘ insertProbes L k m j) i :=
    congrArg read (initial i hi).symm
  intro hz
  obtain ⟨b,hb,i,first,eq⟩ := (spec z).mp hz
  by_cases early : i < k
  · exact old ((selected_before_agrees agree).mpr ⟨b,hb,i,early,first,eq⟩)
  have miss : ¬ HitBefore (read ∘ L) k b := by
    rintro ⟨l,hl,hit⟩
    exact first.2 l (by omega) (agree l hl ▸ hit)
  by_cases mid : i < k+m
  · have h : i-k < m := by omega
    have e : k+(i-k) = i := by omega
    have val := congrArg read (probe (i-k) h)
    rw [e] at val
    exact avoid (i-k) h (val.symm.trans eq)
  obtain ⟨l,hl,hit⟩ := cover b hb (eq ▸ first.1) miss
  apply first.2 (k+l) (by omega)
  change read (insertProbes L k m j (k+l)) ∈ b
  rw [probe l hl]
  exact hit

/-!
### 16.38  Recover the probes from an omission

**Proposition 16.38.** Assume z occurs in the original
list of values. Suppose a second list of the same
range agrees below k and its range of first hits omits
z. Then the original prefix never selected z, and
an avoidance certificate exists.

**Proof.** A prefix selection of z would survive by
Section 16.35. Since the ranges agree, the second list
also contains a first occurrence of z, say at n.
Record the first n entries of the second list using
indices from the original list. Section 9.30 gives
such a record. None of these probes reads z.

If an unhit block containing z had no hit before n,
then n would be its first hit. It would contribute z,
contrary to omission. Therefore there is a hit at an
index below n, which is one of the recorded probes.
This gives simultaneous coverage of every relevant
block. One length n works for all of them. □
-/

theorem omission_certificate {r s : Nat → ZFSet.{0}}
    {k : Nat} {z u : ZFSet.{0}} (same : Set.range s = Set.range r)
    (pre : ∀ i < k, r i = s i) (listed : z ∈ Set.range r)
    (spec : FirstRange s x u) (omitValue : z ∉ u) :
    ¬ SelectedBefore r k x z ∧ CanAvoid r k x z := by
  have occurs : z ∈ Set.range s := same.symm ▸ listed
  obtain ⟨i,hi⟩ := occurs
  have single : s i ∈ ({z} : ZFSet.{0}) := ZFSet.mem_singleton.mpr hi
  obtain ⟨n,first⟩ := first_in_exists single
  have seen (t : Nat) : s t ∈ Set.range r := by
    rw [← same]
    exact ⟨t,rfl⟩
  obtain ⟨xs,agree⟩ := cover_prefix r 0 n s seen
  constructor
  · intro hs
    obtain ⟨b,hb,t,_,ht,e⟩ := (selected_before_agrees pre).mp hs
    exact omitValue ((spec z).mpr ⟨b,hb,t,ht,e⟩)
  · refine ⟨n,pad 0 xs,?_,?_⟩
    · intro t ht eq
      exact first.2 t ht (ZFSet.mem_singleton.mpr ((agree t ht).trans eq))
    · intro b hb hz _
      by_contra none
      have atN := ZFSet.mem_singleton.mp first.1
      have misses (t : Nat) (ht : t < n) : s t ∉ b := by
        intro hit
        exact none ⟨t,ht,agree t ht ▸ hit⟩
      exact omitValue ((spec z).mpr ⟨b,hb,n,⟨atN.symm ▸ hz,misses⟩,atN⟩)

/-!
### 16.39  An omission criterion for the search name

**Theorem 16.39.** Let the list be closed under children,
let t be listed, and suppose uniform truth holds for
the acceptance predicate A. Take z in the range of the
list of values. Some enumeration of the same names
with the same prefix has a search value omitting z
if and only if the prefix has not selected z and an
avoidance certificate exists for the blocks of the
value of t. The criterion applies to overlapping blocks.

**Proof.** The truth and closure hypotheses transfer
by equality of ranges of names. Section 10.100 thus
interprets either search value as the range of first
hits of its sequence of values. A new search value
omitting z gives a certificate by Section 16.38. For
the other direction insert the certificate's probes
between the prefix and a replay of the original names.
By Section 16.36 this changes neither the range nor
the prefix. Apply Section 16.37 to the value of the
new search. □

The code changes the sequence of names and proves a
statement about its value under a fixed A. This avoids
silently replacing an enumeration of names by one of
sets or changing which filter reads the names.
-/

theorem search_omit_iff {L : Nat → NameTree P} {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (listed : z ∈ Set.range (value A ∘ L)) :
    (∃ J, Set.range J = Set.range L ∧ (∀ i < k, J i = L i) ∧
       z ∉ value A (selectTree J t)) ↔
      ¬ SelectedBefore (value A ∘ L) k (value A t) z ∧
       CanAvoid (value A ∘ L) k (value A t) z := by
  have read {J : Nat → NameTree P} (same : Set.range J = Set.range L) :
      FirstRange (value A ∘ J) (value A t) (value A (selectTree J t)) :=
    select_value (by rw [same]; exact truth) (by rw [same]; exact closed)
      (by rw [same]; exact ht)
  constructor
  · rintro ⟨J,same,pre,omitValue⟩
    have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
      simp only [Set.range_comp, same]
    exact omission_certificate ranges
      (fun i hi => congrArg (value A) (pre i hi).symm) listed
      (read same) omitValue
  · rintro ⟨old,m,j,avoid,cover⟩
    obtain ⟨same,pre,_⟩ := insert_probes_spec L k m j
    exact ⟨_,same,pre,probes_omit (value A) L old avoid cover (read same)⟩

/-!
### 16.40  Exercise. When every continuation includes a value

**Problem.** Suppose a value z occurs in the original
list. Under the assumptions of Section 16.39, characterize
when every continuation contributes z. Then prove that
if the family contains the singleton of z, every
continuation contributes z, including at prefix length
zero.

**Difficulty.** ★★★★

**Conceptual hint.** Universal membership is the denial
of an omission. A certificate cannot cover a missed
singleton using values different from its member.

**Strategy.** Negate the equivalence in Section 16.39.
For the singleton, split according to whether the
prefix has already hit it.

**Solution.** There is universal membership exactly when
the prefix has already selected z or no avoidance
certificate exists. This follows by classical logic from
Section 16.39. If the prefix hits the singleton at i,
choose its first hit at j. The earlier misses imply
j is at most i. The sole member read at j is z, so
the prefix selected it. If the prefix misses the
singleton, the certificate would have to contain some
probe reading a member of that singleton. That member
is z, contradicting the avoidance test. □
-/

theorem search_unavoidable_iff {L : Nat → NameTree P}
    {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (listed : z ∈ Set.range (value A ∘ L)) :
    (∀ J, Set.range J = Set.range L → (∀ i < k, J i = L i) →
      z ∈ value A (selectTree J t)) ↔
        SelectedBefore (value A ∘ L) k (value A t) z ∨
          ¬ CanAvoid (value A ∘ L) k (value A t) z := by
  have criterion := search_omit_iff (k := k) truth closed ht listed
  constructor
  · intro all
    by_cases h : SelectedBefore (value A ∘ L) k (value A t) z
    · exact Or.inl h
    · refine Or.inr fun cert => ?_
      obtain ⟨J,same,pre,missing⟩ := criterion.mpr ⟨h,cert⟩
      exact missing (all J same pre)
  · intro unavoidable J same pre
    by_contra missing
    obtain ⟨old,cert⟩ := criterion.mp ⟨J,same,pre,missing⟩
    exact unavoidable.elim old (fun no => no cert)

theorem singleton_unavoidable {r : Nat → ZFSet.{0}} {k : Nat}
    (hb : ({y} : ZFSet.{0}) ∈ x) :
    SelectedBefore r k x y ∨ ¬ CanAvoid r k x y := by
  by_cases hit : HitBefore r k ({y} : ZFSet.{0})
  · obtain ⟨i,hi,mem⟩ := hit
    obtain ⟨n,first⟩ := first_in_exists mem
    exact Or.inl ⟨_,hb,n,first_before ⟨i,hi,mem⟩ first,first,
      ZFSet.mem_singleton.mp first.1⟩
  · refine Or.inr ?_
    rintro ⟨m,j,avoid,cover⟩
    obtain ⟨i,hi,mem⟩ := cover _ hb (ZFSet.mem_singleton.mpr rfl) hit
    exact avoid i hi (ZFSet.mem_singleton.mp mem)

/-!
### 16.41  Infinitely many blocks with a common member

A singleton block prevents omission in Section 16.40.
An infinite family can prevent omission even if every
block contains two distinct elements. Take a fixed value
z and an injective sequence c of companions with
c(n) different from z. Include the pair of z and c(n)
for every n. Call this the family of pairs.

**Proposition 16.41.** At prefix length zero, the family
of pairs has no avoidance certificate for z, for any
sequence of values r.

**Proof.** Each pair contains z and no block has a hit
in the empty prefix. A certificate would have to hit
every pair using entries different from z. In the
pair indexed by n the only remaining entry is c(n).
Thus the finite range of the probes would contain
every companion. Injectivity gives an infinite range
of companions, contradicting containment in that
finite range. □

The reason in this example is the number of alternative
entries required simultaneously. No individual pair
forces the use of z.
-/

noncomputable def companionPairs (z : ZFSet.{0}) (c : Nat → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun n => ({z, c n} : ZFSet.{0}))

theorem companion_pairs_branch {z : ZFSet.{0}} {c : Nat → ZFSet.{0}}
    (distinct : ∀ n, z ≠ c n) :
    ∀ b ∈ companionPairs z c, branchesAt b := by
  intro b hb
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hb
  exact ⟨z,ZFSet.mem_pair.mpr (Or.inl rfl),
    c n,ZFSet.mem_pair.mpr (Or.inr rfl),distinct n⟩

theorem companion_pairs_no_certificate
    (r : Nat → ZFSet.{0}) (z : ZFSet.{0}) {c : Nat → ZFSet.{0}}
    (distinct : Function.Injective c) :
    ¬ CanAvoid r 0 (companionPairs z c) z := by
  rintro ⟨m,j,avoid,cover⟩
  have inside : Set.range c ⊆ (fun i => r (j i)) '' Set.Iio m := by
    rintro _ ⟨n,rfl⟩
    have block : ({z, c n} : ZFSet.{0}) ∈ companionPairs z c :=
      ZFSet.mem_range.mpr ⟨n,rfl⟩
    have hz : z ∈ ({z, c n} : ZFSet.{0}) :=
      ZFSet.mem_pair.mpr (Or.inl rfl)
    have miss : ¬ HitBefore r 0 ({z, c n} : ZFSet.{0}) := by
      rintro ⟨i,hi,_⟩
      exact Nat.not_lt_zero i hi
    obtain ⟨i,hi,hit⟩ := cover _ block hz miss
    rcases ZFSet.mem_pair.mp hit with eq | eq
    · exact False.elim (avoid i hi eq)
    · exact ⟨i,hi,eq⟩
  exact (Set.infinite_range_of_injective distinct)
    (((Set.finite_Iio m).image (fun i => r (j i))).subset inside)

/-!
### 16.42  Exercise. Zero is selected without a singleton block

**Problem.** Form one block from zero and each positive
finite ordinal. Prove that every block has two distinct
elements. For every list containing zero, prove that
every range of first hits for this family contains zero.

**Difficulty.** ★★★★★

**Conceptual hint.** Before the first occurrence of
zero the list can visit only finitely many distinct
positive ordinals.

**Strategy.** Use the successor indices of the finite
ordinals as companions. Apply Section 16.38 to the
list compared with itself if zero is omitted.

**Solution.** The finite-ordinal map is injective by
Section 10.46. Its value at zero is the empty set and
none of the successor indices is zero. Thus the
companions are distinct from zero and from one another.
Section 16.41 shows that every block has two distinct
members. If the range omitted zero, compare the list
with itself at prefix length zero. Section 16.38
would give a finite avoidance certificate. This
contradicts the second assertion of Section 16.41. □

The test exhibits an unavoidable member even in the
absence of any block containing just that member.
-/

theorem zero_first_hit_of_companions
    {r : Nat → ZFSet.{0}} {u : ZFSet.{0}}
    (listed : (∅ : ZFSet.{0}) ∈ Set.range r)
    (spec : FirstRange r (companionPairs ∅ (fun n => finiteOrd (n+1))) u) :
    (∀ b ∈ companionPairs ∅ (fun n => finiteOrd (n+1)), branchesAt b) ∧
      (∅ : ZFSet.{0}) ∈ u := by
  have inj : Function.Injective (fun n => finiteOrd (n+1)) := by
    intro m n e
    exact Nat.succ.inj (finiteOrd_injective e)
  constructor
  · apply companion_pairs_branch
    intro n e
    have eq : finiteOrd 0 = finiteOrd (n+1) := e
    exact Nat.succ_ne_zero n (finiteOrd_injective eq).symm
  · by_contra absent
    have cert := (omission_certificate (k := 0) rfl
      (fun _ _ => rfl) listed spec absent).2
    exact companion_pairs_no_certificate r ∅ inj cert

end MathBooks.Forcing
