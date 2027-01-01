import MathBooks.Forcing

set_option warningAsError true
set_option doc.verso.suggestions false

namespace MathBooks.Forcing

variable {P : Type} [Preorder P] {A : P → Prop} {t : NameTree P}

/-!
### 16.43  Which values can appear?

For an already fixed prefix, call z an *unhit member*
if z belongs to a block that no entry of the prefix
meets. Membership in another block that has already
been hit does not affect this test.

**Theorem 16.43.** Assume the range of names is closed
under children, admits t and satisfies uniform truth.
Then z can occur in the value of the search after a
same-range continuation of the prefix if and only if
the prefix already selects z or z is an unhit member.

**Proof.** If the new search selects z, let b and i
be its witnessing block and first index. At an index
inside the prefix, firstness and the entry value
transfer back by Section 16.35. Otherwise b has no hit
inside the prefix, since such a hit would precede i.
Thus b witnesses that z is an unhit member.

Conversely, an existing prefix selection contributes
to the original search. For an unhit member, apply
Section 16.26t to its block. Inserting a name for z
at the end of the prefix makes z the first hit of
that block. The transitivity used in Section 16.26t
supplies a name for z from the list. □
-/

def UnhitMember (r : Nat → ZFSet.{0}) (k : Nat)
    (x z : ZFSet.{0}) : Prop :=
  ∃ b ∈ x, z ∈ b ∧ ¬ HitBefore r k b

theorem search_possible_iff {L : Nat → NameTree P}
    {k : Nat} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    (∃ J, Set.range J = Set.range L ∧ (∀ i < k, J i = L i) ∧
       z ∈ value A (selectTree J t)) ↔
      SelectedBefore (value A ∘ L) k (value A t) z ∨
        UnhitMember (value A ∘ L) k (value A t) z := by
  constructor
  · rintro ⟨J,same,pre,mem⟩
    have spec : FirstRange (value A ∘ J) (value A t)
        (value A (selectTree J t)) :=
      select_value (by rw [same]; exact truth)
        (by rw [same]; exact closed) (by rw [same]; exact ht)
    obtain ⟨b,hb,i,first,entry⟩ := (spec z).mp mem
    by_cases early : i < k
    · have eq (j : Nat) (hj : j < k) :
          (value A ∘ L) j = (value A ∘ J) j :=
        congrArg (value A) (pre j hj).symm
      exact Or.inl ((selected_before_agrees eq).mpr
        ⟨b,hb,i,early,first,entry⟩)
    · refine Or.inr ⟨b,hb,entry ▸ first.1,?_⟩
      rintro ⟨j,hj,hit⟩
      apply first.2 j (by omega)
      change value A (J j) ∈ b
      rw [pre j hj]
      exact hit
  · rintro (selected | ⟨b,hb,hz,miss⟩)
    · obtain ⟨b,hb,i,_,hi,entry⟩ := selected
      exact ⟨L,rfl,fun _ _ => rfl,
        (select_value truth closed ht z).mpr ⟨b,hb,i,hi,entry⟩⟩
    · exact reveal_member truth closed ht hb hz
        (fun i hi hit => miss ⟨i,hi,hit⟩)

/-!
### 16.44  The two tests for a changing value

A difference between two search values supplies a
member of one that is absent from the other. Thus
instability is witnessed by a single value even when
both search values are infinite.

**Theorem 16.44.** Keep the assumptions of Section 16.43.
The search is stable at k exactly when every unhit member
that the prefix has not selected lacks a finite avoidance
certificate.

**Proof.** A possible value always belongs to the range
of values of the original list. Indeed, any first hit in
a continuation gives its index there, and the two lists
have the same range of names. Under stability, reveal an
unhit member by Section 16.43. If it is not selected by
the prefix but has a certificate, Section 16.39 supplies
a continuation omitting it. The two values of the
search then disagree.

For the converse, take any value appearing in any
continuation. By Section 16.43 it is either already
selected or an unhit member. In the latter case the
hypothesis gives the absence of a certificate unless it
was already selected. Section 16.40 therefore puts that
value in every continuation. Apply this to both directions
of the membership comparison with the original search. □
-/

theorem search_member_is_listed {L J : Nat → NameTree P} {z : ZFSet.{0}}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (eq : Set.range J = Set.range L)
    (hz : z ∈ value A (selectTree J t)) :
    z ∈ Set.range (value A ∘ L) := by
  have spec : FirstRange (value A ∘ J) (value A t)
      (value A (selectTree J t)) :=
    select_value (by rw [eq]; exact truth)
      (by rw [eq]; exact closed) (by rw [eq]; exact ht)
  obtain ⟨_,_,i,_,entry⟩ := (spec z).mp hz
  have ranges : Set.range (value A ∘ J) = Set.range (value A ∘ L) := by
    simp only [Set.range_comp, eq]
  rw [← ranges]
  exact ⟨i,entry⟩

theorem stable_iff_no_avoidable_unhit {L : Nat → NameTree P} {k : Nat}
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L) :
    stableAt A L t k ↔
      ∀ z, UnhitMember (value A ∘ L) k (value A t) z →
        ¬ SelectedBefore (value A ∘ L) k (value A t) z →
        ¬ CanAvoid (value A ∘ L) k (value A t) z := by
  constructor
  · intro stable z unhit notSelected avoid
    obtain ⟨J,hJ,pJ,yes⟩ := (search_possible_iff truth closed ht).mpr
      (Or.inr unhit)
    obtain ⟨K,hK,pK,no⟩ :=
      (search_omit_iff truth closed ht (search_member_is_listed truth closed ht hJ yes)).mpr
        ⟨notSelected,avoid⟩
    rw [stable J hJ pJ] at yes
    rw [stable K hK pK] at no
    exact no yes
  · intro condition
    have every {J : Nat → NameTree P} {z : ZFSet.{0}}
        (eq : Set.range J = Set.range L) (pre : ∀ i < k, J i = L i)
        (hz : z ∈ value A (selectTree J t)) :
        ∀ K, Set.range K = Set.range L → (∀ i < k, K i = L i) →
          z ∈ value A (selectTree K t) := by
      apply (search_unavoidable_iff truth closed ht (search_member_is_listed truth closed ht eq hz)).mpr
      rcases (search_possible_iff truth closed ht).mp
          ⟨J,eq,pre,hz⟩ with selected | unhit
      · exact Or.inl selected
      · by_cases s : SelectedBefore (value A ∘ L) k (value A t) z
        · exact Or.inl s
        · exact Or.inr (condition z unhit s)
    intro J same pre
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => every same pre hz L rfl (fun _ _ => rfl),
      fun hz => every rfl (fun _ _ => rfl) hz J same pre⟩

/-!
### 16.45  Finite companion families

The infinite example required infinitely many probes.
Here c is a family indexed by the first n natural numbers.
Form the set of pairs of z with the entries of c.
Repeated companions produce the same block.

**Proposition 16.45.** At the empty prefix a finite family
of companion pairs admits an avoidance certificate for z
exactly when every companion differs from z and occurs
on the value list.

**Proof.** A probe for the block indexed by i must read
its companion c(i), since z is forbidden. This proves both
requirements for each i. Conversely, for each companion
choose an index where it occurs. Use these n indices as
the probes, keeping repetitions if there are any.
Each probe avoids z and each block is met by the probe
for one of its indices. If n is zero there are no blocks
and the certificate has length zero. □
-/

noncomputable def finiteCompanionPairs {n : Nat}
    (z : ZFSet.{0}) (c : Fin n → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun i => ({z, c i} : ZFSet.{0}))

theorem finite_companions_avoid_iff {n : Nat} {z : ZFSet.{0}}
    {r : Nat → ZFSet.{0}} {c : Fin n → ZFSet.{0}} :
    CanAvoid r 0 (finiteCompanionPairs z c) z ↔
      ∀ i, c i ≠ z ∧ c i ∈ Set.range r := by
  constructor
  · rintro ⟨m,j,avoid,cover⟩ i
    have block : ({z, c i} : ZFSet.{0}) ∈ finiteCompanionPairs z c :=
      ZFSet.mem_range.mpr ⟨i,rfl⟩
    have hz : z ∈ ({z, c i} : ZFSet.{0}) :=
      ZFSet.mem_pair.mpr (Or.inl rfl)
    have miss : ¬ HitBefore r 0 ({z, c i} : ZFSet.{0}) := by
      rintro ⟨l,hl,_⟩
      exact Nat.not_lt_zero l hl
    obtain ⟨l,hl,hit⟩ := cover _ block hz miss
    rcases ZFSet.mem_pair.mp hit with shared | companion
    · exact False.elim (avoid l hl shared)
    · exact ⟨fun eq => avoid l hl (companion.trans eq),⟨j l,companion⟩⟩
  · intro all
    let index (i : Fin n) : Nat := Classical.choose (all i).2
    have access (i : Fin n) : r (index i) = c i :=
      Classical.choose_spec (all i).2
    let j (i : Nat) : Nat := if hi : i < n then index ⟨i,hi⟩ else 0
    have read (i : Nat) (hi : i < n) : r (j i) = c ⟨i,hi⟩ := by
      rw [show j i = index ⟨i,hi⟩ by simp [j,hi]]
      exact access ⟨i,hi⟩
    refine ⟨n,j,?_,?_⟩
    · intro i hi
      rw [read i hi]
      exact (all ⟨i,hi⟩).1
    · intro b hb _ _
      obtain ⟨i,e⟩ := ZFSet.mem_range.mp hb
      have mem : r (j i) ∈ ({z,c i} : ZFSet.{0}) :=
        ZFSet.mem_pair.mpr (Or.inr (read i i.isLt))
      exact ⟨i,i.isLt,e ▸ mem⟩

/-!
### 16.46  Exercise. Changing the shared value with a finite family

**Problem.** Suppose the name t evaluates to a family of
finitely many companion pairs and at least one pair is
present. Suppose each companion differs from z and is
listed among the values. Under the closure and truth
assumptions of Section 16.43, show that the search can
both include and omit z when the prefix is empty.

**Difficulty.** ★★★★

**Conceptual hint.** At prefix length zero, every block
is unhit and no value has been selected.

**Strategy.** Get an appearance witness from a single
block and obtain an omission certificate from the
whole finite family.

**Solution.** Take any companion index. Its pair belongs
to the family and contains z, so Section 16.43 provides
a continuation whose search includes z. The range lemma
in Section 16.44 puts z in the range of the original list. The companions give a certificate by
Section 16.45. As the prefix is empty it cannot select z.
Section 16.39 gives a second continuation omitting z.
Thus the search cannot be stable at the empty prefix. □
-/

theorem finite_companions_unstable {L : Nat → NameTree P}
    {n : Nat} {z : ZFSet.{0}} {c : Fin n → ZFSet.{0}} (seed : Fin n)
    (truth : UniformTruth (Set.range L) A)
    (closed : ClosedNames (Set.range L)) (ht : t ∈ Set.range L)
    (family : value A t = finiteCompanionPairs z c)
    (companions : ∀ i, c i ≠ z ∧ c i ∈ Set.range (value A ∘ L)) :
    (∃ J, Set.range J = Set.range L ∧ z ∈ value A (selectTree J t)) ∧
    (∃ K, Set.range K = Set.range L ∧ z ∉ value A (selectTree K t)) ∧
    ¬ stableAt A L t 0 := by
  have block : ({z,c seed} : ZFSet.{0}) ∈ value A t := by
    rw [family]
    exact ZFSet.mem_range.mpr ⟨seed,rfl⟩
  have seen : UnhitMember (value A ∘ L) 0 (value A t) z := by
    refine ⟨_,block,ZFSet.mem_pair.mpr (Or.inl rfl),?_⟩
    rintro ⟨i,hi,_⟩
    exact Nat.not_lt_zero i hi
  obtain ⟨J,hJ,pJ,yes⟩ := (search_possible_iff truth closed ht).mpr (Or.inr seen)
  have listed := search_member_is_listed truth closed ht hJ yes
  have notSelected : ¬ SelectedBefore (value A ∘ L) 0 (value A t) z := by
    rintro ⟨_,_,i,hi,_⟩
    exact Nat.not_lt_zero i hi
  have avoid : CanAvoid (value A ∘ L) 0 (value A t) z := by
    rw [family]
    exact finite_companions_avoid_iff.mpr companions
  obtain ⟨K,hK,pK,no⟩ := (search_omit_iff truth closed ht listed).mpr
    ⟨notSelected,avoid⟩
  refine ⟨⟨J,hJ,yes⟩,⟨K,hK,no⟩,?_⟩
  intro stable
  rw [stable J hJ pJ] at yes
  rw [stable K hK pK] at no
  exact no yes

/-!
### 16.47  Exercise. One missing companion

**Problem.** Consider any list of values containing z.
If a companion c in the finite family never occurs on
this list, show that z belongs to the range of first hits
for that family. The list is arbitrary here. It need not
come from a child-closed family of names.

**Difficulty.** ★★★

**Conceptual hint.** The block containing the missing
companion is still hit at an occurrence of z.

**Strategy.** Use the first index hitting that one
block and check the two possible outcomes at the hit.

**Solution.** Choose the block given by the index of the
missing companion. An occurrence of z hits the block.
Take the earliest hit using Section 10.94. Its value
cannot be the missing companion, since the hit itself
would witness an index for it. It must therefore be z,
which is in the range of first hits by definition. □
-/

theorem missing_companion_first_hit {n : Nat} {z u : ZFSet.{0}}
    {r : Nat → ZFSet.{0}} {c : Fin n → ZFSet.{0}} (seed : Fin n)
    (missing : c seed ∉ Set.range r) (listed : z ∈ Set.range r)
    (spec : FirstRange r (finiteCompanionPairs z c) u) : z ∈ u := by
  obtain ⟨i,entry⟩ := listed
  have hit : r i ∈ ({z,c seed} : ZFSet.{0}) :=
    ZFSet.mem_pair.mpr (Or.inl entry)
  obtain ⟨j,first⟩ := first_in_exists hit
  have chosen : r j = z := by
    rcases ZFSet.mem_pair.mp first.1 with shared | other
    · exact shared
    · exact False.elim (missing ⟨j,other⟩)
  have block : ({z,c seed} : ZFSet.{0}) ∈ finiteCompanionPairs z c :=
    ZFSet.mem_range.mpr ⟨seed,rfl⟩
  exact (spec z).mpr ⟨_,block,j,first,chosen⟩

end MathBooks.Forcing
